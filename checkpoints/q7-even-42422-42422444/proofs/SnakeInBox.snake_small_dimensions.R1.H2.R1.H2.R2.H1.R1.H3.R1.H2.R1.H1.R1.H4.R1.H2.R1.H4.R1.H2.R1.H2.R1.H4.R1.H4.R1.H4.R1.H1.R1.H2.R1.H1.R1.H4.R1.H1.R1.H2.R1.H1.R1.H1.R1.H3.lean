import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31571 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053941275965161483) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 8043600170231632674868) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575395639430) (lf 972868788104249352) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 129207851638955)) (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782921) (lf 8265096208204882935862) (lf 2751782921) (lf 2751782921)) (node (lf 7583965261) (lf 1044957169273520148) (lf 7583965261) (lf 7583965261)) (lf 974951)) (node (node (lf 7748434236364146507923) (lf 8855247889082935050268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 123159932829786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 936839987327189028) (lf 135804116066455) (lf 135804116066455)) (lf 3260721)) (node (node (lf 119307280490633) (lf 8265096200508301541416) (lf 119307280490633) (lf 119307280490633)) (node (lf 1405189058061467672) (lf 981902374564741206) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 15101206689) (lf 972888582937722942) (lf 15101206689) (lf 15101206689)) (lf 3424633))) (node (node (node (lf 1335443) (lf 13691347020) (lf 1335443) (lf 1335443)) (node (lf 725166411895472272) (lf 8855355988668131672116) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410282221763) (lf 7674755336560062316552) (lf 120410282221763) (lf 120410282221763)) (lf 13429734147099646853164)) (node (node (lf 81605370723245044590002182) (lf 7896026202248525037592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 117660227125306) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 7453340372176197894166) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 99516071190661) (lf 126454307012636) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (node (lf 123159866671256) (lf 127557308121124) (lf 123159866671256) (lf 123159866671256)) (lf 3424585)) (node (node (lf 120407194837147) (lf 100067101294636) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8855473103149164445786) (lf 1564735) (lf 1564735)) (node (lf 6778806341) (lf 8781587035567761784900) (lf 6778806341) (lf 6778806341)) (lf 117656804573195))) (node (node (node (lf 10000375941) (lf 15704580202) (lf 10000375941) (lf 10000375941)) (node (lf 29140078370853) (lf 8634058110177997701172) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167947789) (lf 972868788372684812) (lf 5167947789) (lf 5167947789)) (lf 1080995317913796782)) (node (node (lf 1187857) (lf 7822338305145354944536) (lf 1187857) (lf 1187857)) (node (lf 8633913990596238000266) (lf 8634040099078023069754) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734814781461) (lf 972868789312208922) (lf 46734814781461) (lf 46734814781461)) (lf 3326223)) (node (node (lf 84023517546408279848181766) (lf 8634085118581622439964) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387137825643986964) (lf 8855419052257054507084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 7674755353052736733222) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 18143888187405) (lf 123156845821996) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1080990362460094566) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 999917878491463760) (lf 128108608643239) (lf 128108608643239)) (lf 83572212826136))) (node (node (node (lf 92919001325701) (lf 1053958868151468043) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005338443943) (lf 116560447045686) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731143) (lf 5903633724897170210836) (lf 7449731143) (lf 7449731143)) (lf 974931)) (node (node (lf 14027071633) (lf 8855464059666025971736) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 13691191372) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672326) (lf 118757993512992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211553)) (node (node (lf 1677910037) (lf 8043600163634562908200) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 981901275053113428) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008928926708908190) (lf 7231979457584931782704) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457387)) (node (node (lf 4228128799) (lf 8412679162496524402732) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 8191029983444245594120) (lf 125907840311429) (lf 125907840311429)) (lf 128108608659625) (lf 810742500255236140)))) (node (node (node (node (lf 1106053) (lf 954863185889493046) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 8043618184630142189620) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294601) (lf 972874285662470152) (lf 4765294601) (lf 4765294601)) (lf 129207784521898)) (node (node (lf 112709673787525) (lf 702645112806801432) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670217) (lf 8265105215404137693238) (lf 3288670217) (lf 3288670217)) (node (lf 123709085573325) (lf 7010456384819777716246) (lf 123709085573325) (lf 123709085573325)) (lf 7986667575)) (node (node (lf 46732801155093) (lf 8855256896282189807644) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076770979996205891734) (lf 855780690384781348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178809)) (node (node (lf 972865490711134356) (lf 1026913082071089192) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414164371814629418) (lf 1026938370838528086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 1044949475510583358) (lf 7181492323) (lf 7181492323)) (lf 3187075))) (node (node (node (lf 1089541) (lf 14362402902) (lf 1089541) (lf 1089541)) (node (lf 1008894837687255184) (lf 8486457135990288580660) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129206509461699) (lf 127557845450760) (lf 129206509461699) (lf 129206509461699)) (lf 7584211047)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839151123) (lf 1044939577221431318) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 117108525670533) (lf 918820093944234012) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 16107110512) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 127558247759908) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375445)) (node (node (lf 120407194820755) (lf 8264961094718503436332) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 1080983765390327898) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474425541) (lf 1044957172494745668) (lf 128108474425541) (lf 128108474425541)) (lf 702645114081869848))) (node (node (node (lf 73735) (lf 16107266160) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 8634085131775761973300) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724033677) (lf 1044928581433901068) (lf 114912724033677) (lf 114912724033677)) (lf 1974385)) (node (node (lf 3288473609) (lf 8855355973274968883224) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 8634085135074296856634) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681532436) (lf 972881983451938842) (lf 186922681532436) (lf 186922681532436)) (lf 3277079)) (node (node (lf 100615985504407) (lf 1026906485001322524) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482900) (lf 1026932873280389196) (lf 1482900) (lf 1482900)) (node (lf 6510338135) (lf 972874287944171562) (lf 6510338135) (lf 6510338135)) (lf 3375457)) (node (node (lf 88521223397525) (lf 131952938975276) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 6493884492663606050824) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 8781650092559614853200) (lf 135805324288167) (lf 135805324288167)) (lf 10469212171))) (node (node (node (lf 756683911430455428) (lf 1026943869403299936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966989007) (lf 972865490374623252) (lf 14966989007) (lf 14966989007)) (lf 2023651)) (node (node (lf 1543675923) (lf 1080947481506611224) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (node (lf 122610110882003) (lf 7674701306558673305632) (lf 122610110882003) (lf 122610110882003)) (lf 3195173)) (node (node (lf 18143619751945) (lf 116559507521576) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 8634103163766457532500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 999917876343980080) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 4228112407) (lf 8634058105779951190060) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 7305631303900850290696) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108541542568) (lf 11543863340)))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884619280) (lf 117659824472116) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 180324605132808) (lf 7674701293364533772296) (lf 180324605132808) (lf 180324605132808)) (lf 876621)) (node (node (lf 95118293049477) (lf 8633850929201975492632) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104984289417) (lf 8265123229802647207990) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178579089) (lf 8191075027137100775446) (lf 132505178579089) (lf 132505178579089)) (lf 135805122822326)) (node (node (lf 99516071190675) (lf 8412553052910864777244) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 128657893703776) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441764505) (lf 936853181466918948) (lf 119311441764505) (lf 119311441764505)) (lf 3440955)) (node (node (lf 1269787) (lf 7527082324569524437036) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1080981566367072342) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 1071975471321563198) (lf 15369789603) (lf 15369789603)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 8043744285419708792884) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 6272586616372495335436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192090855)) (node (node (lf 1695883) (lf 117657945423896) (lf 1695883) (lf 1695883)) (node (lf 129205167038635) (lf 7896125300132025040954) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 972885281718435862) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 8855392004271011168284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 954875279242330188) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 1044931881713664038) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 8043492070650799079562) (lf 102266124582956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844192414) (lf 1053965466160939104) (lf 105015844192414) (lf 105015844192414)) (node (lf 15571132612) (lf 999917877820375110) (lf 15571132612) (lf 15571132612)) (lf 10201653272))) (node (node (node (lf 1122439) (lf 1138808) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 1026919679140855860) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 7453340366678639755276) (lf 112713499443340) (lf 112713499443340)) (lf 16175194321)) (node (node (lf 9731940489) (lf 8634031073187070640152) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 116561923440716) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 972885281986871322) (lf 119311307415701) (lf 119311307415701)) (lf 3277083)) (node (node (lf 118209782145171) (lf 1080949680529866780) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 1053954471044661324) (lf 3691307031) (lf 3691307031)) (node (lf 123710025195735) (lf 7674701312056231444522) (lf 123710025195735) (lf 123710025195735)) (lf 3514795)) (node (node (lf 720662262378037388) (lf 8043699245025388494892) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 5903633718300100444168) (lf 5704884293) (lf 5704884293)) (lf 135805189808295) (lf 1008892084880637959))) (node (node (node (lf 221195) (lf 123154362990688) (lf 221195) (lf 221195)) (node (lf 8486322024707362447494) (lf 12214796342) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040714443) (lf 8191120062033862934548) (lf 16040714443) (lf 16040714443)) (lf 1859763)) (node (node (lf 10403094675) (lf 6715389547731715719196) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 14228062292) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 8781505950983259668512) (lf 122610110881943) (lf 122610110881943)) (lf 3211559)) (node (node (lf 88520954929301) (lf 125355600674856) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691323417) (lf 8855473099850629562452) (lf 3691323417) (lf 3691323417)) (node (lf 123710025179345) (lf 7453367415764194721854) (lf 123710025179345) (lf 123710025179345)) (lf 3359091)) (node (node (lf 10805829783) (lf 8855464070661142249516) (lf 10805829783) (lf 10805829783)) (node (lf 5839052867) (lf 747672307484622856) (lf 5839052867) (lf 5839052867)) (lf 7449960547) (lf 819754097556504628)))) (node (node (node (node (lf 1597575) (lf 102263910498362) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 126455917625396) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291179273090748661770) (lf 972885280778911752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 925741)) (node (node (lf 6346382602072256233604) (lf 8043591147639215128600) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127554691580040) (lf 1053942376416755766) (lf 127554691580040) (lf 127554691580040)) (node (lf 1080987069898670224) (lf 972868789043773462) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 210014640652350)) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328720) (lf 128658162139236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1008925627905638552) (lf 127556636950564) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 8486313016404165951532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 1008926171352268890) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772442819) (lf 972886384317087812) (lf 15772442819) (lf 15772442819)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 15301640203) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 963869284357554228) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8781343810401557757964) (lf 1679437) (lf 1679437)) (lf 132507192058031)) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 8486457139288823463994) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569923) (lf 1044957169407737878) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 7822230220957885309060) (lf 8855419025868775440412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 963882478497087564) (lf 1482805) (lf 1482805)) (node (lf 122060489244826) (lf 972881984257245222) (lf 122060489244826) (lf 122060489244826)) (lf 3424599)) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1053967665184194660) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 8781650087062056714310) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 981868290710913048))) (node (node (node (lf 1122313) (lf 112159515148364) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 1053941276905127988) (lf 96218610196643) (lf 96218610196643)) (node (lf 6376005711) (lf 8191264172823892541452) (lf 6376005711) (lf 6376005711)) (lf 132506789224625)) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 11611226252) (lf 125358016593996) (lf 11611226252) (lf 11611226252)) (node (lf 117112082825364) (lf 8191291202118238208026) (lf 117112082825364) (lf 117112082825364)) (lf 3473693)) (node (node (lf 7896026202252887867526) (lf 8855211866882985787432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 8855401042256591503444) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099727) (lf 999917875941326890) (lf 122610245099727) (lf 122610245099727)) (lf 3424615)) (node (node (lf 87971467526284) (lf 918828890037256236) (lf 87971467526284) (lf 87971467526284)) (node (lf 125907840311491) (lf 7231799291609604079624) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 1080949681536499740))) (node (node (node (lf 1269899) (lf 128652189565034) (lf 1269899) (lf 1269899)) (node (lf 2751782949) (lf 8633995060882726027318) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 972891878654083092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 991351)) (node (node (lf 12013723795) (lf 8043555121041219354652) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 1071975469308297248) (lf 118211661586583) (lf 118211661586583)) (lf 3195179)) (node (node (lf 119307817394327) (lf 11275272232) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120606761) (lf 1080980466855444564) (lf 8120606761) (lf 8120606761)) (node (lf 15101321377) (lf 8781532989073698357310) (lf 15101321377) (lf 15101321377)) (lf 3506547)) (node (node (lf 12819095707) (lf 1053936878858616876) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 127552475922440) (lf 127008023044291) (lf 127008023044291)) (lf 13355938164155175485482) (lf 954862086109429812))))) (node (node (node (node (node (lf 286725) (lf 1080962875676033076) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 8264961099116549947444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442438) (lf 1044926382142177288) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 130857656139978)) (node (node (lf 80999653353768227677749252) (lf 8043483061248158040088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 8634031089679745056822) (lf 3288670245) (lf 3288670245)) (node (lf 7584096337) (lf 8781650059574266019860) (lf 7584096337) (lf 7584096337)) (lf 974935)) (node (node (lf 1220629) (lf 810733702887145500) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 125358956118106) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 127554489204772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391797)) (node (node (lf 119307817394313) (lf 8412670153098246389800) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 8634085150467459645526) (lf 1531963) (lf 1531963)) (node (lf 1013431976446263456) (lf 1044946176975650878) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3449251))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 1008894837821505688) (lf 7896161325630509187124) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129206375243971) (lf 972891877848776712) (lf 129206375243971) (lf 129206375243971)) (lf 1957999)) (node (node (lf 1187979) (lf 8043600154838469885976) (lf 1187979) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 119859250413626) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 7674701301061115166742) (lf 5704933443) (lf 5704933443)) (lf 3293443)) (node (node (lf 117108257235077) (lf 128653330300956) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 15436021862) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 122060286967844) (lf 1794139) (lf 1794139)) (lf 3457353)) (node (node (lf 102814874558611) (lf 7527091331768779194412) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148511) (lf 1035947769116541018) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778806309) (lf 999917877686157380) (lf 6778806309) (lf 6778806309)) (lf 125353386082315))) (node (node (node (lf 13221601413) (lf 15704612970) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 8855419039062914973748) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (lf 1080995317913600174)) (node (node (lf 1140957193) (lf 8265060162915189489688) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 8634058113476532584506) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 186922681647172) (lf 972870988335497242) (lf 186922681647172) (lf 186922681647172)) (lf 3227925)) (node (node (lf 87421443301523) (lf 8855446047466539712540) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482930) (lf 981896877006602316) (lf 1482930) (lf 1482930)) (node (lf 53332690034775) (lf 8191291208715307974694) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 1279039888305635348) (lf 125355869110316) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 1080992561483350122) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 127557846040656) (lf 135805726957799) (lf 135805726957799)) (lf 810733703893778460))) (node (node (node (lf 92919001391241) (lf 1080980467862077524) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 7010456383720266088468) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 14027202705) (lf 1026904285978066968) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 127554086535200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244321)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 8412724220483030745172) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008928926440472734) (lf 972881984928333872) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506539)) (node (node (lf 2080595991) (lf 8855401020266358947884) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 972862191034384392) (lf 125908377182341) (lf 125908377182341)) (lf 132506789404841) (lf 819749699509993516)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 53328528777233) (lf 8264979113515059462196) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436399625) (lf 1044931879700398088) (lf 5436399625) (lf 5436399625)) (lf 1071985919098699946)) (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 8412679167994082541622) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595533) (lf 8191048005539336503318) (lf 132505178595533) (lf 132505178595533)) (lf 16577781975)) (node (node (lf 46732801187861) (lf 819740902141902876) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 14630715482) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061472918) (lf 118759067353124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309881)) (node (node (lf 972861642219094152) (lf 8855491090059883266088) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814629402) (lf 8855473100950141190230) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 8781587032269226901566) (lf 15504023779) (lf 15504023779)) (lf 3219847))) (node (node (node (lf 872488965) (lf 14362435670) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 8634031088580233429044) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1071975467697684488) (lf 129207314800843) (lf 129207314800843)) (lf 7449960551)) (node (node (lf 1695889) (lf 837753101628162072) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 8781505945485701529622) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 117110136348821) (lf 8043735265026314502172) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 7896161338824648720460) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 7453250308979743342630) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391829)) (node (node (lf 120409073901723) (lf 8633895976193365557292) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 8855464099248444571744) (lf 105015911309471) (lf 105015911309471)) (node (lf 127558718603460) (lf 1071984267817238596) (lf 127558718603460) (lf 127558718603460)) (lf 810731504870522904))) (node (node (node (lf 188423) (lf 983047) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 1008905280631341108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362968260804) (lf 972874285930905612) (lf 114362968260804) (lf 114362968260804)) (lf 16175194345)) (node (node (lf 3288604689) (lf 918817894920978456) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 8855464078357723643962) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 8191210137324945391642) (lf 119311307530437) (lf 119311307530437)) (lf 3293463)) (node (node (lf 118208171548823) (lf 8855473069064303984668) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 8634112166567665778764) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 1044931881982099498) (lf 6510338127) (lf 6510338127)) (lf 3408225)) (node (node (lf 88521223397517) (lf 11543707692) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 127558248759390) (lf 128108608413863) (lf 128108608413863)) (lf 10470121500))) (node (node (node (lf 756688309476966532) (lf 1053965467167572064) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040730831) (lf 891794094777729044) (lf 16040730831) (lf 16040730831)) (lf 2023635)) (node (node (lf 1812111379) (lf 92369446043676) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748119) (lf 972881983854592032) (lf 119311441748119) (lf 119311441748119)) (lf 3227941)) (node (node (lf 2214797333) (lf 117659019165736) (lf 2214797333) (lf 2214797333)) (node (lf 3691421737) (lf 8855464092651374805076) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818512) (lf 127557845778480) (lf 193520556818512) (lf 193520556818512)) (lf 3309935)) (node (node (lf 6375596055) (lf 981879284820557868) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 7674566185375712411656) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131957033582760) (lf 1026915282369413164)))) (node (node (node (node (lf 1138823) (lf 981886982677020730) (lf 1138823) (lf 1138823)) (node (lf 88521357631641) (lf 119858847760436) (lf 88521357631641) (lf 88521357631641)) (node (lf 180325276221448) (lf 972881982243979272) (lf 180325276221448) (lf 180325276221448)) (lf 876589)) (node (node (lf 112710479093893) (lf 774702706844860440) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768366002312) (lf 8634058111277509328950) (lf 96768366002312) (lf 96768366002312)) (node (lf 1080987069898670284) (lf 6494001593950499291158) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 25233924214)) (node (node (lf 117108257235091) (lf 8855274910680699322396) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030800529) (lf 131956428636256) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709622509721) (lf 118760006991908) (lf 123709622509721) (lf 123709622509721)) (lf 3473723)) (node (node (lf 50031738724379) (lf 7822230229749414133804) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8412724223781565628506) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 1044957172092092478) (lf 15772475619) (lf 15772475619)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 15033524320) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 8265105214304626065460) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 7010456379322219577356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192090831)) (node (node (lf 1302663) (lf 119856968712216) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 8855355991966666555450) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698602707) (lf 7674737329858134196246) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 954848890963263516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824099) (lf 8043744298613848326220) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 7231979452087373643814) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 8043618172539944263818) (lf 7527109346167288709164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844126878) (lf 1080987063925211232) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 127557845958726) (lf 1892455) (lf 1892455)) (lf 10201686040))) (node (node (node (lf 1237127) (lf 1026932874555457612) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 8855473082258443518004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968211596) (lf 7674701295563557027852) (lf 114362968211596) (lf 114362968211596)) (lf 16175194289)) (node (node (lf 10805715085) (lf 8855392002071987912728) (lf 10805715085) (lf 10805715085)) (node (lf 96768634470540) (lf 117661435084876) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551708356) (lf 972886381498515482) (lf 118761551708356) (lf 118761551708356)) (lf 3375389)) (node (node (lf 118209782210711) (lf 94569274638376) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 1080976068808933452) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 972881984525680682) (lf 123710025195679) (lf 123710025195679)) (lf 3391845)) (node (node (lf 87971467575444) (lf 8412634126500250615852) (lf 87971467575444) (lf 87971467575444)) (node (lf 6778626117) (lf 6124994647185017716744) (lf 6778626117) (lf 6778626117)) (lf 9076870068535266394310) (lf 1008892087498440732))) (node (node (node (lf 352267) (lf 125353654681700) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 7822338321638029361206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1044939577087213588) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415303) (lf 972886381901168672) (lf 135804250415303) (lf 135804250415303)) (lf 3227943)) (node (node (lf 84122774184073) (lf 126455112319016) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623145) (lf 1035944470581657684) (lf 8120623145) (lf 8120623145)) (node (lf 15101321433) (lf 7674728344649111994430) (lf 15101321433) (lf 15101321433)) (lf 3391859)) (node (node (lf 12819112095) (lf 1026915281094344748) (lf 12819112095) (lf 12819112095)) (node (lf 6912925767) (lf 765686706262540296) (lf 6912925767) (lf 6912925767)) (lf 61030076801099) (lf 12080701492)))) (node (node (node (node (lf 1204363) (lf 13690830855) (lf 1204363) (lf 1204363)) (node (lf 123705863938201) (lf 128654940913716) (lf 123705863938201) (lf 123705863938201)) (node (lf 113813212455107) (lf 1044942874816839688) (lf 113813212455107) (lf 113813212455107)) (lf 827469)) (node (node (lf 7526974222789667537028) (lf 8855247886883911794712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044931881915957384) (lf 1080963974181027894) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898653840) (lf 1044926383081701398) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 210014640521278)) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080961229026295952) (lf 131956697071716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1008925627905638552) (lf 1071965570347876388) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 8633886968994110799916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 8855464095949909688410) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772442787) (lf 1044943978355015748) (lf 15772442787) (lf 15772442787)) (lf 85770966892555))) (node (node (node (lf 9463472261) (lf 15301959780) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 8265123228703135580212) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 7010483400919983849484) (lf 44535388921925) (lf 44535388921925)) (lf 131407411994831)) (node (node (lf 1695903) (lf 128653061865496) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 8634031091878768312378) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 7010483408616565243930) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 1237015) (lf 981870488727535644) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 8265123241897275113548) (lf 3557187621) (lf 3557187621)) (node (lf 122060489179290) (lf 1044939578295173158) (lf 122060489179290) (lf 122060489179290)) (lf 3490135)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1080989262948466788) (lf 13356277955) (lf 13356277955)) (node (lf 13208364209366475784230) (lf 8191291228506517274698) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 981868290979348504))) (node (node (node (lf 2751668233) (lf 1008922873824018516) (lf 2751668233) (lf 2751668233)) (node (lf 100616656707747) (lf 1080962874669400116) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449747535) (lf 8191291194421656813580) (lf 7449747535) (lf 7449747535)) (lf 16174948529)) (node (node (lf 11879456905) (lf 8265123213309972791320) (lf 11879456905) (lf 11879456905)) (node (lf 11812577420) (lf 126457528238156) (lf 11812577420) (lf 11812577420)) (node (lf 118761551593620) (lf 999917874867585050) (lf 118761551593620) (lf 118761551593620)) (lf 3490077)) (node (node (lf 7896026205551489900678) (lf 774711502937882664) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322647) (lf 963886876543598676) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099679) (lf 127557845729322) (lf 122610245099679) (lf 122610245099679)) (lf 3457383)) (node (node (lf 1302559) (lf 8855392013067104190508) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 7305586267904576503816) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 11275395112))) (node (node (node (lf 1400971) (lf 131950724448368) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 8855355989767643299894) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 8191291198819703324692) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 14161207443) (lf 774704905868115996) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 1044957170078826528) (lf 135804653068487) (lf 135804653068487)) (lf 3244331)) (node (node (lf 119307280507017) (lf 8633995053186144632872) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120606745) (lf 8412697199984778100822) (lf 8120606745) (lf 8120606745)) (node (lf 15101272273) (lf 7674737351848366751806) (lf 15101272273) (lf 15101272273)) (lf 3252619)) (node (node (lf 14966579355) (lf 1080958476622889004) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 6494001586253917896712) (lf 127008023109831) (lf 127008023109831)) (lf 131407411962059) (lf 981883684142137396))))) (node (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 6494019600652427411464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857656139946)) (node (node (lf 81000834017446539126980612) (lf 8633778871607937433624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 8855392018564662329398) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223377) (lf 1071984264596013076) (lf 6510223377) (lf 6510223377)) (lf 974903)) (node (node (lf 29139004497941) (lf 100066027552796) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 126458467762266) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 118758664650788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424565)) (node (node (lf 720660063086346376) (lf 954855488033030184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576115739) (lf 1008923972329013334) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 972891881472655422) (lf 1859683) (lf 1859683)) (lf 3473785))) (node (node (node (lf 1597603) (lf 14227767307) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505680) (lf 8043735278220454035508) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314784459) (lf 1044949471886704648) (lf 129207314784459) (lf 129207314784459)) (lf 62129856929895)) (node (node (lf 1187975) (lf 8412535036313332006936) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 123157785346106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 972881983183503382) (lf 5704933395) (lf 5704933395)) (lf 3318163)) (node (node (lf 117110136316053) (lf 131951865233436) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 131957099724906) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 15571025956) (lf 52232909840411) (lf 52232909840411)) (lf 3490121)) (node (node (lf 120407060603027) (lf 7822239236948668891180) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 8855491117547673960538) (lf 4228341815) (lf 4228341815)) (node (lf 6778560549) (lf 127557845942340) (lf 6778560549) (lf 6778560549)) (lf 128651921014795))) (node (node (node (lf 13221666949) (lf 16107233392) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 8412724202890844700724) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 972870987395973132) (lf 114912724082829) (lf 114912724082829)) (lf 1080995317645164718)) (node (node (lf 2214731789) (lf 8412634115505134338072) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 8412724206189379584058) (lf 1417261) (lf 1417261)) (node (lf 186922681647124) (lf 8191120065332397817882) (lf 186922681647124) (lf 186922681647124)) (lf 3162391)) (node (node (lf 100615582834835) (lf 8486529180390187106332) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148162708) (lf 1008918474770874444) (lf 12148162708) (lf 12148162708)) (node (lf 6510338139) (lf 999917875672891430) (lf 6510338139) (lf 6510338139)) (lf 3539291)) (node (node (lf 1279039888305635340) (lf 126455380754476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 630578717038575624) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1071975472529522768) (lf 131407277777095) (lf 131407277777095)) (lf 810733704162213916))) (node (node (node (lf 6198790635083801870468) (lf 1080981567373705302) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448523) (lf 972862191839690772) (lf 14027448523) (lf 14027448523)) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 8855491081263790243864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 7231979448788838760480) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277089)) (node (node (lf 2214797335) (lf 8486340035802906968104) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 8634085149367948017748) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1004422578034032798) (lf 8781505959779352690736) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539307)) (node (node (lf 4228112411) (lf 963864886311043116) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 7010483398720960593928) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132506789388457) (lf 11543085063)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 112162266251316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436383241) (lf 7231979435594699227144) (lf 5436383241) (lf 5436383241)) (lf 925803)) (node (node (lf 112710479126669) (lf 8633832914803465977880) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289447) (lf 8634040096878999814198) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353741) (lf 7010483406417541988374) (lf 132506252353741) (lf 132506252353741)) (lf 16577781943)) (node (node (lf 83418980732527781374738436) (lf 102265050841116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390276241) (lf 125359358771296) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 127555160375332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359035)) (node (node (lf 972865490711134344) (lf 1053934679835361320) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414162721943142426) (lf 1035945570093285462) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 999917877283504190) (lf 15772459235) (lf 15772459235)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 14630838362) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 8855392017465150701620) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1044957168468213768) (lf 129207314768067) (lf 129207314768067)) (lf 7449927727)) (node (node (lf 1302667) (lf 112160387203096) (lf 1302667) (lf 1302667)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 7305793441184017317910) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 117110136283269) (lf 8412670146501176623132) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 8486457149184428113996) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 7010555472807673069606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 120409073868947) (lf 8855256905078282829868) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 1026943868396666976) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15571132642) (lf 972891882009526342) (lf 15571132642) (lf 15571132642)) (lf 819738704393715736))) (node (node (node (lf 319495) (lf 1106040) (lf 319495) (lf 319495)) (node (lf 88255274414894044227608580) (lf 8634103146174271488052) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 936861435992506508) (lf 1044931879968833548) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192074449)) (node (node (lf 5436088337) (lf 8043735262827291246616) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 1053944575440011322) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1044939577489866778) (lf 119311307530389) (lf 119311307530389)) (lf 3195163)) (node (node (lf 118209782161559) (lf 8855491083462813499420) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309031) (lf 8855473095452583051340) (lf 4228309031) (lf 4228309031)) (node (lf 6376087639) (lf 7231979454286396899370) (lf 6376087639) (lf 6376087639)) (lf 3440993)) (node (node (lf 86322065875085) (lf 7822338316140471222316) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 5903624711100845686792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 130857454731374) (lf 127008828350631) (lf 127008828350631)) (lf 954848891969896476))) (node (node (node (lf 1138699) (lf 1053965465221333003) (lf 1138699) (lf 1138699)) (node (lf 8486285992611741450374) (lf 128655075131446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198023) (lf 999880487445233684) (lf 13893198023) (lf 13893198023)) (lf 2023603)) (node (node (lf 1812127763) (lf 8412471988117571960860) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 8191210140623480274976) (lf 122610110881991) (lf 122610110881991)) (lf 3309861)) (node (node (lf 1677893641) (lf 119858042454056) (lf 1677893641) (lf 1677893641)) (node (lf 3691421721) (lf 1026937271326900308) (lf 3691421721) (lf 3691421721)) (node (lf 193520556818464) (lf 1071975470382039088) (lf 193520556818464) (lf 193520556818464)) (lf 3342703)) (node (node (lf 6375858207) (lf 1008900882584829996) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839556) (lf 972865489569316872) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131957033566376) (lf 1053936880133685292)))) (node (node (node (node (lf 1204359) (lf 1008908580441292858) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 123157382692916) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 8191210127429340741640) (lf 1663051) (lf 1663051)) (lf 925797)) (node (node (lf 112711552835717) (lf 98966247473176) (lf 112711552835717) (lf 112711552835717)) (node (lf 127555161366694) (lf 8855419040162426601526) (lf 127555161366694) (lf 127555161366694)) (node (lf 1008921229322190992) (lf 7010510428015306260502) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7449862207)) (node (node (lf 99516339626131) (lf 837755300651417628) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 15033368672) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622493337) (lf 127556100014116) (lf 123709622493337) (lf 123709622493337)) (lf 3506491)) (node (node (lf 50031738740763) (lf 7896017206044386557996) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 8634085152666482901082) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 8781650082664010203198) (lf 15504007363) (lf 15504007363)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 15301640199) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 8412679166894570913844) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 972862191302819852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192090799)) (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 7896161328929044070458) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430134467) (lf 999917874599149590) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 8634040082585348653084) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 8634040108973627719756) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 7305766428382346068006) (lf 120410684874907) (lf 120410684874907)) (lf 3359063)) (node (node (lf 8043618171440365453450) (lf 8855274919476792344620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015575691422) (lf 1035953266674679908) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 1071975471858434118) (lf 61029808136231) (lf 61029808136231)) (lf 954846692946640920))) (node (node (node (lf 1368199) (lf 1053954472319729740) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1035926878395613236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 972881982512414732) (lf 1695823) (lf 1695823)) (lf 16175145169)) (node (node (lf 11879456909) (lf 954846691940007960) (lf 11879456909) (lf 11879456909)) (node (lf 11812577450) (lf 119860458373196) (lf 11812577450) (lf 11812577450)) (node (lf 118761551708308) (lf 972888580521803802) (lf 118761551708308) (lf 118761551708308)) (lf 3391773)) (node (node (lf 6715326495144419672198) (lf 7527046293573482151976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 8043744303011894837332) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 1044939578563608618) (lf 123710025162959) (lf 123710025162959)) (lf 3457381)) (node (node (lf 87971467575436) (lf 8633995055385167888428) (lf 87971467575436) (lf 87971467575436)) (node (lf 6778691653) (lf 6493929528659879837704) (lf 6778691653) (lf 6778691653)) (lf 9076870068535266394278) (lf 1053928081825431563))) (node (node (node (lf 614411) (lf 1080990363466727526) (lf 614411) (lf 614411)) (node (lf 1384489) (lf 7896125297933001785398) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 8191237155624174780436) (lf 16040714439) (lf 16040714439)) (lf 135255098540210)) (node (node (lf 14161191059) (lf 7527046286976412385308) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 999917875270238240) (lf 119311441649815) (lf 119311441649815)) (lf 3260711)) (node (node (lf 119307280507029) (lf 128654135607336) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120623129) (lf 8855491114249139077204) (lf 8120623129) (lf 8120623129)) (node (lf 123710025179297) (lf 972885284402790462) (lf 123710025179297) (lf 123710025179297)) (lf 3424627)) (node (node (lf 14966595743) (lf 1035922480349102124) (lf 14966595743) (lf 14966595743)) (node (lf 118211393151171) (lf 792708304429416456) (lf 118211393151171) (lf 118211393151171)) (lf 61030076604459) (lf 12080021515)))) (node (node (node (node (lf 1335435) (lf 13691314252) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 131953475846196) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 972886380290555912) (lf 120410416455883) (lf 120410416455883)) (lf 827437)) (node (node (lf 7527046280383705464964) (lf 810731503863889944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127555161366664) (lf 112162668904506) (lf 127555161366664) (lf 127555161366664)) (node (lf 1728595) (lf 7453250300183650320406) (lf 1728595) (lf 1728595)) (lf 1974497)) (node (node (lf 99516339658901) (lf 119857237147676) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961228892078224) (lf 15301804132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311374647448) (lf 936859778536783908) (lf 119311374647448) (lf 119311374647448)) (lf 3375433)) (node (node (lf 87421711769747) (lf 8855247897879028072492) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 1026940569861783642) (lf 102816283967642) (lf 102816283967642)) (node (lf 8634112179769926238370) (lf 972891881875308612) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 98965106622475))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 10000343173) (lf 10000343173)) (node (lf 1017911383730471075) (lf 8412697181293080428596) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 44535388921869) (lf 118756651335692) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994799)) (node (node (lf 1695919) (lf 131951596797976) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 8855392020763685584954) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043744303020015894674) (lf 972865490777276442) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 47832447000599) (lf 8412724189696705167388) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 8412697194487219961932) (lf 3557187605) (lf 3557187605)) (node (lf 120410617757850) (lf 8781505954281794551846) (lf 120410617757850) (lf 120410617757850)) (lf 3359067)) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8855491124144743727206) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 127557845991498) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1008889888743620632))) (node (node (node (lf 79790579942186610048679940) (lf 1026937269984591883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 102266795671606) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302214727) (lf 999917873928060940) (lf 5302214727) (lf 5302214727)) (lf 1085498367650955440)) (node (node (lf 14026940553) (lf 8855446045267516456984) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 128656551526476) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 127557845598234) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 98967321215016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 8265123246295321624660) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 1044957170749915178) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391851)) (node (node (lf 2214846491) (lf 954857687056285740) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 7674521149379438624776) (lf 125908377247941) (lf 125908377247941)) (lf 9076870067985174806694) (lf 11275427880))) (node (node (node (lf 1663115) (lf 6198808653873847435288) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 7896161326730020814902) (lf 3288670247) (lf 3288670247)) (node (lf 6510223439) (lf 999917874464931860) (lf 6510223439) (lf 6510223439)) (lf 8121147479)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 792724797103849508) (lf 122609976533143) (lf 122609976533143)) (lf 3260715)) (node (node (lf 88520954912905) (lf 8855355982071061905448) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120508441) (lf 8634058128869695373398) (lf 8120508441) (lf 8120508441)) (node (lf 123709622460577) (lf 972886383914434622) (lf 123709622460577) (lf 123709622460577)) (lf 3375481)) (node (node (lf 12819095703) (lf 100067638165556) (lf 12819095703) (lf 12819095703)) (node (lf 963883583311200390) (lf 7010510420318724866056) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407411962027) (lf 1008905281637974068))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12214951990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 7822257255745224917044) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436399685) (lf 7010555456314998652936) (lf 5436399685) (lf 5436399685)) (lf 130857655943338)) (node (node (lf 95117487743109) (lf 8855139800492854706200) (lf 95117487743109) (lf 95117487743109)) (node (lf 2751766537) (lf 8043744286519220420662) (lf 2751766537) (lf 2751766537)) (node (lf 7583965201) (lf 5903651740395191353366) (lf 7583965201) (lf 7583965201)) (lf 7986798679)) (node (node (lf 46731190542357) (lf 8264961085922410414108) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 128657491050586) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571222) (lf 127554757672996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522869)) (node (node (lf 7969714099905612644488) (lf 1008898683561574440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 8855464093750886432854) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 8191291221909447508030) (lf 6913040483) (lf 6913040483)) (lf 3506553))) (node (node (node (lf 7158066364012550996100) (lf 14228217940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 8412670159695316156468) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410416439491) (lf 999917873659625480) (lf 120410416439491) (lf 120410416439491)) (lf 7584211051)) (node (node (lf 1302673) (lf 819738703118647320) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 125356808634426) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107619411) (lf 8191210135125922136086) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 99516339626117) (lf 10469965852) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 15704457322) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 130856380121124) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293515)) (node (node (lf 120409073885339) (lf 8043600165833586163756) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 1053962167626055770) (lf 4228341807) (lf 4228341807)) (node (lf 1603336999258325028) (lf 1071975471724216388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 702645113813434392))) (node (node (node (lf 882786900221427845) (lf 16107044875) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 8191120057635816423436) (lf 112713566560397) (lf 112713566560397)) (lf 1076488969238724782)) (node (node (lf 2214731785) (lf 8633995044390051610648) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 8486511182484352008250) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 7231979445490303877146) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 118207768879251) (lf 8855464061865049227292) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148162708) (lf 8855464088253328293964) (lf 12148162708) (lf 12148162708)) (node (lf 53332690001999) (lf 127557845696550) (lf 53332690001999) (lf 53332690001999)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 128654404042796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 6272523563778688778248) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 1044957173300052048) (lf 131407277777063) (lf 131407277777063)) (lf 819740903416971292))) (node (node (node (lf 684626317392527492) (lf 1053962166686400523) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 7010483405318030360596) (lf 14027448519) (lf 14027448519)) (lf 1666396739890462770)) (node (node (lf 1204243) (lf 1053925883742339096) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248573974) (lf 7305766425083811184672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178789)) (node (node (lf 1677910025) (lf 112161460944936) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220062870) (lf 8486529211176512684116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 972885283463266352) (lf 1843297) (lf 1843297)) (lf 3342701)) (node (node (lf 6375596059) (lf 8412697176895033917484) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 7231844327605877866504) (lf 954875284410613892) (lf 954875284410613892)) (lf 131957033582820) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 12482723851) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 116560312827956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 180325276237892) (lf 7305766411889671651336) (lf 180325276237892) (lf 180325276237892)) (lf 876645)) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 963870383869182006) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085556881) (lf 972865490508840982) (lf 123709085556881) (lf 123709085556881)) (lf 16577650871)) (node (node (lf 86321931657363) (lf 8264979100320919928860) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 126458870415456) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 882809985133166628) (lf 123709622509781) (lf 123709622509781)) (lf 3391803)) (node (node (lf 972865490711117960) (lf 98967589650476) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276715) (lf 1053959968602800214) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 127557845893182) (lf 15369789635) (lf 15369789635)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 954862085102796852) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 7010429357724455305228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422)) (node (node (lf 1433739) (lf 116558433779736) (lf 1433739) (lf 1433739)) (node (lf 129204227498147) (lf 12483231802) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 7674728322658879438870) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 6641530511650192507012) (lf 8634031075386093895708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 8855392030659290234956) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 972874287675736102) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473749)) (node (node (lf 6862900449933387776138) (lf 819749698234925100) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844192430) (lf 8855473106447699329120) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369781444) (lf 1044949476047454278) (lf 15369781444) (lf 15369781444)) (lf 837753102903230488))) (node (node (node (lf 581639) (lf 983051) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 114362968260748) (lf 7231979437793722482700) (lf 114362968260748) (lf 114362968260748)) (lf 132507192074417)) (node (node (lf 5436219409) (lf 8265096191712208519192) (lf 5436219409) (lf 5436219409)) (node (lf 3020201997) (lf 1080966173204283450) (lf 3020201997) (lf 3020201997)) (node (lf 117112149942421) (lf 8781505947684724785178) (lf 117112149942421) (lf 117112149942421)) (lf 3244315)) (node (node (lf 100615985488019) (lf 1053928082765594652) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309015) (lf 8855491109851092566092) (lf 4228309015) (lf 4228309015)) (node (lf 6376054815) (lf 7453340383171314171946) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 88521223348365) (lf 7896125292435443646508) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 972858892499451912) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 981870490002604060))) (node (node (node (lf 106507) (lf 1080987064931844192) (lf 106507) (lf 106507)) (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966972619) (lf 127553281228820) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 10134659219) (lf 8855193845887406506012) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 1044939577892519968) (lf 135804653084887) (lf 135804653084887)) (lf 3162407)) (node (node (lf 2214797321) (lf 123156577386536) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 8634112170965712289876) (lf 8120623157) (lf 8120623157)) (node (lf 193520556703776) (lf 7305793463174249873470) (lf 193520556703776) (lf 193520556703776)) (lf 3482023)) (node (node (lf 10805829787) (lf 8634103141776224976940) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 8191075019440519381000) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 94567329103916)))) (node (node (node (node (lf 1335431) (lf 1053944576715079738) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 125356405981236) (lf 123705863954585) (lf 123705863954585)) (node (lf 58829979623499) (lf 8781505937789120135176) (lf 58829979623499) (lf 58829979623499)) (lf 925773)) (node (node (lf 112711552966797) (lf 7896017195049270280216) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044931881915957384) (lf 1035927977907241014) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080978823360118928) (lf 7453232285785140805654) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 210014640652382)) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328744) (lf 126459138850916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123159866687700) (lf 1071961172301299748) (lf 123159866687700) (lf 123159866687700)) (lf 3522875)) (node (node (lf 85231410240267290920763402) (lf 8412526040109193527340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 8855446081551400173658) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 1071984267414585406) (lf 15504007331) (lf 15504007331)) (lf 3473791))) (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 8486466143189543338036) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 8191048000041778364428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192058063)) (node (node (lf 1695879) (lf 125354526933016) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 8412670162993851039802) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134419) (lf 127557845565462) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 8855401011470265925660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 8855401037858544992332) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122060489244874) (lf 7453340380972290916390) (lf 122060489244874) (lf 122060489244874)) (lf 3408215)) (node (node (lf 8043618172539877081226) (lf 837764096744439852) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 860289795624386718) (lf 8855491123045232099428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219142) (lf 1044957172628963398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 963853892201398296))) (node (node (node (lf 1630343) (lf 1080976070084001868) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 8855491096656953032756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 1044939576550342668) (lf 5436465227) (lf 5436465227)) (lf 16175145137)) (node (node (lf 14026940557) (lf 8043744270026546003992) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470540) (lf 123158993305676) (lf 96768634470540) (lf 96768634470540)) (node (lf 972894631594852500) (lf 8191264180520473935898) (lf 972894631594852500) (lf 972894631594852500)) (lf 3440925)) (node (node (lf 7895918115861830975622) (lf 8633850937998068514856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 8265105231896812109908) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 8781505956480817807402) (lf 123710025162911) (lf 123710025162911)) (lf 3359079)) (node (node (lf 86321998758028) (lf 8855355984270085161004) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 7010438362724686807048) (lf 117111747289283) (lf 117111747289283)) (lf 8781695141208057757862) (lf 1053928084040663068))) (node (node (node (lf 1155211) (lf 1080992562758418538) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 8043699250522946633782) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8191264177221939052564) (lf 16040845519) (lf 16040845519)) (lf 2023543)) (node (node (lf 10403111059) (lf 7895981168451274506268) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 127557845647392) (lf 122609976631447) (lf 122609976631447)) (lf 3309863)) (node (node (lf 88520954929289) (lf 131952670539816) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557105689) (lf 1053958869091172436) (lf 3557105689) (lf 3557105689)) (node (lf 15101321425) (lf 1044942878440718398) (lf 15101321425) (lf 15101321425)) (lf 3473779)) (node (node (lf 10671579287) (lf 8855491092258906521644) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 936823494652755976) (lf 127007486173379) (lf 127007486173379)) (lf 58830516477995) (lf 12080734260)))) (node (node (node (node (lf 1597579) (lf 13690830859) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 12080578612) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509478091) (lf 1044943974328483848) (lf 129206509478091) (lf 129206509478091)) (lf 630829)) (node (node (lf 7527046286980775231620) (lf 100065759117336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 7305766419586253045782) (lf 5839167571) (lf 5839167571)) (lf 1966304)) (node (node (lf 117108525703317) (lf 125354795368476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 123159866687640) (lf 118761215098916) (lf 123159866687640) (lf 123159866687640)) (lf 3408201)) (node (node (lf 102815008792731) (lf 810742498980167724) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8634112174264247173210) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 1044949475913236548) (lf 1876069) (lf 1876069)) (lf 116557292929035))) (node (node (node (lf 13221568645) (lf 15436177510) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 8486484157588052852788) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 127552744357900) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317913796814)) (node (node (lf 7600842271574581133446) (lf 10201530392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695816810634) (lf 8043744288718243676218) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1744981) (lf 7010510430214329516058) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 84022336846697872777953286) (lf 8486511165991677591580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 8634058123372137234508) (lf 3557072917) (lf 3557072917)) (node (lf 999919527894007962) (lf 972885282792177702) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391835)) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1053968764695822438) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 1044957172897398858) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 1035911486239457304))) (node (node (node (lf 92918464454789) (lf 1053958870097805396) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 112162400469046) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449731147) (lf 127557845483532) (lf 7449731147) (lf 7449731147)) (lf 974947)) (node (node (lf 11879587985) (lf 8634103130781108699160) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 131955086458956) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 1071975468905644058) (lf 52232641470535) (lf 52232641470535)) (lf 3178785)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 8486484175180238897236) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008928926708973726) (lf 8781650071668893925418) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3441003)) (node (node (lf 2214846487) (lf 8043744281021662281772) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 972859992011096072) (lf 117111747289221) (lf 117111747289221)) (lf 132506789404901) (lf 92368305848360))) (node (node (node (lf 1155085) (lf 6715317487938654404632) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 8043735279319965663286) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223437) (lf 1071975468502990868) (lf 6510223437) (lf 6510223437)) (lf 8121147447)) (node (node (lf 14161240211) (lf 8043591149838238384156) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 14362280022) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 855775192826560548) (lf 135804653068439) (lf 135804653068439)) (lf 3178801)) (node (node (lf 119307817394325) (lf 918826691014000680) (lf 119307817394325) (lf 119307817394325)) (node (lf 1405152774043533336) (lf 8855419057754612645974) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15101272225) (lf 8191246185913173721150) (lf 15101272225) (lf 15101272225)) (lf 3408249)) (node (node (lf 14966579351) (lf 7822239241346715402292) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 7674593206973476683784) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411765419) (lf 1053941277911760948))))))
set_option maxRecDepth 524288 in
private def p31571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a3adc76f0ec11d5e3b7875a8e471dbc39147558ede1d52351c7910d451c663c887568c431c6431047698e321db23a3c7470ed51c2e3a3870a8ddb1d1c37646e58ed21b92374c78b0dd1199e3bc86668ecf1ddc33346a38ee2199a310c7670c41001e3518006841b031c024820c9c3b013470e4e8b81da012c7454ea380aa3a8a719c07b1c6538d603d8e349bdf015c6f7442f80fa10ba04fc077013d027603b809c9bc301546f0426b80aa09aa218c07d086110d603e843484e70154139426f80aa09ba136c05504d909c602a8270858701ec16142bb80f60aea15ec07b05790afe03d82be9bcf01ec6f342c180f60b021ffc05707fd0556029815482b7014c0ad415d80a6057204dc0770135026603b809882b3014c0ac415780a6055a6edc0791bb506c603c81b0835f01e40d741b580f206d2200c0570801100e02b840287fb015c1fe4e0f8786383a6ebc0551bad3ae601d80d11d110836106805c8deb07c402981710de93ade2cc80268da3086c34f42a58b1a18220cbc07303ca0e1c1528196880b015c20242a58da20a9275ac5610ac61bf6259853c8da31bf43684eb381c2125a000c3510001325e1a6834f192d277e2a489de86ff01e40fd86b081d303a41bf406980a201a2758c0f1004d3abe0a281009bd301ec6f44df3807e37ca756c2f90c8d3a1e2f1806880cf014428980668d63038c23480be810b1ac40424e7f8aea142213fc04904fd1b8e37182109cf72e542a48b7c9c3b0b8c73d477380f60bb405f443380fa10ca37bc311017d10de03e84368d97015417780be8d4b02ac18d43058056021213fc27f060a387473d40a18d4a0282360c6c101411ade35b80a084ab39fc12a46bf8f1a1dcc33346b98cb20c6a001c04904f600bc02e4001809200043a386f704a600140018e868003012435786cb00011a8600380a10d7e1a82358c6b101411ad635c80a0841b3a3410646ad8d5a1ad2755c4a70a8614a2754c2f107653a9e0f781d89d4b1e4c387c78d0e1d1b8e36386e28dfb1da437e48d185f60eca442c885020a0424497488591a2042c4424ea385de09aa032c0a701660192353c6a70e613a863c9873f8f1a1cfa3c0c7830f013a7e39d87510f311cae3c6872a9d3b098c1b04e9b83fa0d9274cc6830a921a6a74bc323074a0e2a362c0d30d891e3e3c8878f1cc93a5623580be9d2303447484e77814e02b473b46f38ef61bca746c6e30d5b1dec356470d8f221c3237fc1f30df303842be82268de30ef422946b38f161aca181c6ff060508c6039804d04623a3415186f10f161be2749c04d1d191ac635b87890d613a4603b803b01311aee35d80a09d1f15842814e8d8462095270bc03d1c2d3a0e07686bc80030174000813e80cb00f40324e1580fa119405f49999332028235ec6bd01411b1e3bd86c693331b1c3bd86ba8d7b1af470a813e8e1318ac4cc46c580ee073c73b437f80960cfc0b0837f027e1c243c486c48ddf3a0c3774e8b83c604fa744c05100cd39e63c486ee8d9b1e2c36646bf8f161ae2352c6a50d7d1b7e10680a11cf21b7a0d9c07903651bd607781548d931b243b486f49d0f04fc02e8e858d8a3a0e3c486a89cfb01ec73e4e0d80fa3832352c2530d4a1bda740c2fb06c91d763c6875c9cff1bdc05086a50d7d39f617b82be836f01e40db4e7b8462094a0dbc0f7036d1bfe05086ff1cf31e2435b4e7780820262035c05100d539d633c86991ce7377c34943b180f206da1d7c3b101720eba738c0bb076539be2418e2c846f08d411b86748d4f1a9c3c34e6d841215b2735c14d06c939a604684529ccf19ec3494e658cf21a6a381c78d0e05398e08e8e5e9cc31a1c1f984e09cbf0c941a24e5d84020ecc72dc0bd0ac5396619780269c9f393c2b64e578d0a1a6a72ac12b09a9394e19383449ca315ac727c72b0f1a1d2a726c2191c97047c0e94e4989561444723c11f09a939161f98db48eeb1dd43334e438dae1cb63c1872c8e7b1cf43c886d280b7016c5ef4e418e861d4438a4e3f8e5238f63c8873c9c771cf43c8877c9c73138439487358f221cd271bc39907360ccc15e47058f061c1271ac2f7057538ce17a82bc9c630f742254e2f884a112a716c6931c5715ac24dc7810f061d32249c4930156126a714c49f0985389e006802307cd37e61e18df89c4b01f423683c3086d388e0b88e2181de04ba70fc69d0bd9387637787890dfd386e05380ab0ac1386602b83ff0d160ff270bc05101b205f40334e158ed21b22709c3270685384605880b7004d1416345850500ae11b41ff4e0f80ae11b41fe4e0d88de10da705c0d903e205dc1104e0988ee02fa703c0f509793816334866f0a0d380e06c80510306019a700c17f0a4108a605280b30449088e11480a7044537fe05c82249bfb037c18c4dfb85e619126fcc07d08da10ba285c50b0cd614126fbc5070a0a1a2c6fb4df180fa0ef46f84df788ce157e02b83bb07fd15762af80bb0ab937d602880dd00d137ce02880dd00cd37c62218465085d37be23383fc9bdb19cc1a14deb89ee13a40c44de985f20afa6f3c23305751d4e3c687529bcb19cc335826306c9378e049848f043a114c02281d89bc3173c6eb4ddf8efa37763c8878e9bb703fc0d84dd9895e12c40134dd784660bd41394dd58a86129c2934dd388fe373a6e8c48109062d126e7c3f3081d) (ReplayFast.packedGroup 6 0xdcc1a680310092030c02e8cc10d5209cc77a86b719be11742e78cd2838301dc03c8c65197a070461a4195815a02bc1db81948f8b12642274195803602b40ae87f1032a20bc7d58811100e1f2c0c980b1015e01f403d807910661a7475f8849074a181c66786271085065600d80ad02aa05cc37a810302ba1fc47d588110f8a04940ca87c71012202c653c193094213143948e3d0f9f151429441958fe201dc03c8195074a1f3c3fdccc919d606f462a47f180fa01e437e419582be0e9403b87f1032a33ac62a8c1306e63a2a3f8c07919911f162b3807d003602b47d5881102ba02c40058079026e12ac29e8faf0fe21fec3e281931d6a0e942a28ca69f5f01f403c80ad003605747d5800b026e12ac29e88110ace01f405880ad00f20dbc3e3880b1d6a064c2a28cda9f5b01dc03c821b03a93eae03b80791f521bd40eb4fa980ee01e40ea4fa78d4e13127d2c07700f2075a631cc63038230ca617c1bb037a30ba409c54510253e8e17a823304d93e86021809c8cbf197c33184e09f3f053425584d30a0e1424239855e9f3b08e411d867499cb19d411d839c998f37542a1873f0e9615b22bac5750ac5314667281bd198d10fe0908348887710ec21f8c509f3707e41c981ae9f331a0434c4f9781be07cc05f4f9583ea02fa7c9c4750805302e7c98c0b050234c27c9c27d0512300a3c7c78f0ef9351e6e68d470b6a36ca27dc4b509f60f1c33a4f8d80a63e327c8c4b31e3d395628784ab1ca93e3e75085289f1b015c2854f8b8b9e09ca041c6ad01053e2603d82f7017d3e1e07e83b09f0b16547c1c68d0ce93e0605580a90c853dfe05e80ab04da003c0344f7d83ee03dc0ae4f5d88e6100a4ccc46d1eb905060ef899902810c761c98e34862f0c7405483169ef70a843138d569bbf377c34d4f79812e07627bbc03d00d13dd6336834299330d3c64c4f73893e13127b8c5870d453dae24f8f6a9edf152474c8f6d8ada1d3c3cc4f6b9d3213147b4c72d0f293d9e2598538827303c40d74133827200340994f658c4e1a627b1c6d50e953d8617b83b49ebf12b42694f5d87860ffa1f6c09705b50f961f2801107d93d6e06b809c9eb3010c22383bd07cd3d5e33885ae9eab15142b64f53895a13527a8c4251dc93d3e193839c8a5f15342974f4d895a1362785c0971e153d2e04b81a703ad3cee33c858d084a14dc79d86029e930f7426c4f47829a3d16347850c9e870c947974f418d1e0d8a79fc4ab09ad3cf639684c89e77188c2a086969e7319bc2d64f378956135279ac1a71e67109429e4f3187ba16ba797c68f029a0d8a796c2b107393cae2a085389e5316343014f27884a14da792c72b0a923c8e3a5856a9e431a3c0a685110a0d3c7e0d385389e3b1644013452b8a8a14aa78dcef71e33128478bc7410e5a131278ac2f707653c4e09484d89e2316442c780269e1f11ec2b54f0d898a130c08183cf1e170764229820508f615ba784c4ad0a6d1bde18486f6843b087410a80be9e0f04ac1a34f058216071a781c38d0e1a1b4a780c2b10c093bfe2c685ac9dfb0ac41cb4efb864e0e5a77cc321071934de095834899431e043af4c979942325c1a88d369def12842964ef580ea117c35b4ef380ee034c05f47678eae1d9a665c04301351bc621986f1086d07b60f681e783c6079a0f6c1ed191207ac66541ed83d207940f68c8a994f028466541e783ce079465340858b26180a01ac03501093bc601d809a9943325c6504eef8ab23bb625985369dd707dc07b81ae8d6714c46ed420f81061acc1074ee981fa0c9c0d74ed781b600fc76b420d83c20832773c1e906a604fa772c4b30aa214da771c0f103de07240d740a1835e06cc07f8536809b01c402682e703ca028275bc59b1d6d3b861e383c50ce93b7e37d83e69dbb119c1ff4edb8956134a765c1cf1d953b660f983b29daf0a440344ed58942149a377c22d00061bbc1294ed388ea0ffa768c32506851ae607186b89d9f014c0fe80be9d9b07fc0aa4ecb82e20882764c0bd09293b1e06f858109293b161d98ec3876a0cb41ce46c984021b22760c131027203cc1a14ebf8c8a190c3b6c5930c110a8e06d8e88832f18cc05f4037845e0b940758037032e1db415146e181de0572359c6b30dc13af637d83ea9d7700347444e8b805606f41064e0988ee1e32364c2ff1c11095e1a88e8b0d92095a746c4690ac53a1e746820e87130c841c44e8588ce125270ec3bb09da0ff23c8c02507d11e3617f86448f1711d42af478983fa1e0e07781548ef70bfc1d9477986a238743648e8a8eef1cec333477581a201a23b8c0d7089202723b7c3bb07d51db616281b91d211bee1e083bf0ce91bae02e8e851d150a8e117833f0546092c37586fa8ed7038424a43678d1e0d821afc35f0cda0d9a042c06f0109095602682548ec300f4744427f85be09fa282c5050a0d065e17281968eb30144743430580de0c12118c2e304610176024805c84a7013412942a380e60a8a0ccc0710331066e038819a810701bc041441980ea106212bc04d04ad05060258140827f012c09f47518f061dd239cc7830eb11c863c187388e371e0c39046d58f1a1b52375c77b0dd51b0e3bd86c28d6f1e2435b47178e361c5a383c71b0e0d1b7638d86dc8e9f1d443a747438ea21d0a39dc7510e751cc63a887308e4b1d4439246db8ea2)) (q (ReplayFast.packedGroup 6 0x89434f85e500d23ecc28b818502c221d4085888910fa0dcc43f487598d231e42b48c7c90cb16c42d7823b00fa06b40d58137004e089434f805300a217940c28fda8fb31f6443a8865021618ac2a48c82a09b162c11d866900fa1fcc01380f7035208940788a1b0c1a28742f280691f66061428b81611129412e3158a52a09301fc8248a4e994332845f1504983220a7c03e90472092183c5538f03123d41264918aab1e07042c1908f03038d411e15481ab017e20dc3078840a08b2c9c821c36f14d9402e5e186151771295e17c8642949f286c526c60f142d1d863b08a4d0c1a293a3b0c6150c1e295a22fc1ef0449058e06381628833117c20c420f818a083a000c281000109de288827684ff03743b040c9819209fa0dfc47b037d00c607580309d273a4c6d94f9785e23e5a2bac1f50ae914be253852ea00b07ec805500381aa400a7e2c1f11f893e2e17e8f8a860b030c182453183f614c22e0c5c120091fae30f87ea8eeb00ec3ba46b383f61aca6f3c2f51bcd40be04d8043205d40b6816903b013941062f183fea07f0ef426c503d886610c401283c91e3e0b0281dc00f002240e615e80bd086140de0d3853aa06b069c819c5390ce60e72818c07100e63be2817c01100823d3421a502d815202ac15e802508610a1623b82f9017d00b6142802c9c3b11cc70e502b834e4052814cef50de9409e077800d00463cdc1f550258f0e399a106c6710bb105a63398364805b05a4016820ca0470c9c1cc502182b61b840c74bcf88ee08042b0416182da2f7c0b08bcea03f038c06f8582a03b1a3c3468400a037406c347868d1eb9406e23986751dc20ff41ff85cd09f906fe20581bea033036c18d46ef98521bbc6d9501782163daa27ec68f09fa0d9202ec02b00b914c607f85309de303447785015895a14e2809c1fb0271404633a86fb201f165c0134e738cf239cc34b4e338b8a3b4a041c2331c650176061808300b918067ce86750c020b0a765c1f101a63b2a806c16f018e0172805c46f0a661582804c5990846180a320c1fd076918fe31f80bd0c81401e15882d4a00b19a4337828d046e0bbc136500385a2400602180989fff12842614ffd8efe09562508d9a845b08b412a4d9b8e56130a367c4bd0ce906fe6cd840d1b5d04363478368806300c40df810c8d871b0c3674ffb8b563a1e33784d897d712ac26c4be997ce2fac2038be897bb101c5ee416382c63a1c02e4ff98b1616aa7fbc0a50012072c223809a9feb015c029866f0cd214327f9c6a70d251c96392840e9f3f19b42864e9388123692377c40b1b850b8e1718e9285d30ba413d86ee84ef1a3c7cf425584ee0952001ce8700053fc63bf872b09913fbe2c585ac9fdb19bc33485089fd7104c392c7250f0d176e2f685eb0b1616ba2ebc5db0cd2175a7f4c53703613d262558f489fb3177c3458fd89fcf19e434b4fe5884a180a7f1c09708a52f4605980a502be089c5e84fe1867e169a7efc5870eed2f46029805117a130b62058c2c8f8702d4059805500a61f0c1af4c61816e02cc02b80530ac61584259850897a305b45e8816b179705945e54bd180a605b40288bcd97a205845e6416d82de05b40b38c608f870d9419683b28f4f1f0c3d347bf8f7e0fcc3db4fdd9eae0d0a7edc7b10fb60ddc3f94fd980ae01547ebc58b0bb11dde34387771cc11d2624f8e610ad61cd43a4425585be0952000c16700013f56337867304793f4e07e80f303a53f46161832d07313f3e70883fe9f9b164c3054fcb815602a43234fc9888e1d1e1de842e8dbf078436f472781d606fc0cc45318a620ec220cc4190c5e1d1c3934fc7814a028c1de8045004d3f160b881569f8701141f44fc185de0b4411982bc9f7f107477747f987c616ba3e6c1d503b203c41d847b59dd20d1a2fdc4710bf60f2c21847a78f4e1ed408587aa8f871fe43e181090f991fe608381050ff13ef602a826d003a02fa7ddc4ab1f731a3c33a4fb7895e0fa27dac14d0d1e3ece2598537133214327d8c1f31f113ebe21284509f57163415586049deb1a3c2814e8b883e113a705c4530af6134a6a7c32b02320d1a695c5450a4d337e04b82d699ab14547a94cd38086027a3b6c07d00f61db2661c1030691330603b807b05b132f639a84e2993b01f403b844e98cf01f403c853a8e17150429d40078e16001a3f6c07d00f60a9403b801f00161fb2632c5e304e5318e33387310985070630f81c0987704941a44c3587d21362617c77f17c719e434948558ce20d0a3f6c3eb08a11fae03e807b0c3618443f582a50fd9214e2878f36909301f403b848d089d070603e807b0c2618740e04833882e149a405c4a10989202603e807910111ade1d286b68e670a8420b8d4f193a0d4c69547078e0e1cca404c4ad0a791f1e015805c80db01b442846b78a82395a354c75b0e2511761d288068747162c33a42e580fa01ec30686170c2a070642a82a510a506560ca845c80db3eac408801b015a0554057807700f201b40ba817903820eb417287cb03261172172c807074a20420e0c01b015a05743f8882e80db02b400d815d0fe201b44174195985e319c0df8c3a80db02b40ca8fab102202bc1d688070f96006c056815502be01ec03c81930382330c6648e0b05ca0e8c036445d98c632ea036c0af00fa01dc036801d00f2319466a8c3517c6) (ReplayFast.packedGroup 6 0x4d408183cf02ea0d7c5558f3d9df2116479e8710a0bb107404b8a4d208a068429a8f971756025c03e82db05da1dcc161821d091e3de42298103079e3e7433b905d0992283a82ec7310f0e1a4c50f504583ae075429c84bb05b62eac17680df05861dcc007821302693e5e55e869e9e9740840c6488d86f60de44464bab802e02d41614a4d812e107403e82a9034e3d2c7c881d50a7203d47e2866b0ce60e640f98a4d1f2e0b6a55ec097083a108403e8abd208a2af404b81d703aa14e407a869d20ba003c5d5811b058602e4113505d926a04d41098b58a08b068449f8b59802e1bdc16d4abd812e0aa40d38f4b1f22075429c80f51f8a19ac339904507323ec40f98a4d80aa41420e2c1c50a723d9c24e866b0cde1f64526905d20ca2bb420e8a570db2108414f841507fa17743068abd16b22dc419086830b123c0e78185f8a0cb2b9c515505d95da280c6414b658d3a2d92823c3f30b6d29360e287d90db214e4337866b093a3d9c20e8421208e293482e8a5707fa17743068afd0d062ca4832877d17c517e62c4862b0bf141965568b210642162435150638c4e39ca830c5490ad94176501869d0c1e417282fc72109c1417658e8af7123e2c34553867d021615241908f730e52377435185f18be21a5a526cae7149a280e2d78447140541561ea8e28a0a70f3c23d8452a08f071429c849d1436248c593810b18df13145c3c7310f0e2f8a513c3fd0bb924d616180b5004d21be09d84e290bf1ca46ee8e448fb314e425d86730cde19ac7b382ad073231bc3ec869d084201f442f9047004e413450548638c1e2b2242fc841004e413442dcb250c2a2c623ecc2ad055210748298a5720a6108403e87d910b6289c82680270c1a218a42dcb7510be009c82689348fb3414c1d0842100fa415442d904d026e009c02a80570bba18343ec886e90b7183c42d8b871ed6042c3068946970f183c3068b86a0ab2c441d09054a0a7107403e8421208a3b3c1d09053004e413482b860f15d2416e586891f021641667b58af6a0af2bb458890559246042c7b58afaa0a70154059905186ca0ed2637cc6f1109413e3cb869898df14e415684bb0cde1a7450d84210c1e31bc50b904d87c216ba637c07d026e009c11487aa838b107403e81c50d3a200c775860118f22214637860d083a3bac300807d18f21b64594836f06be29ba637c6d912992da62f0831a929b2c9c4a0c36f06be29b2442cae71435200e40182ad035a107434e842100fa4134434848f011e250422983cf1f8e0b6c80f830d141625346378731110a24d630a8b68910b132426188850216127c289893498df1e1c5f1900a929b17b45ba894d176e262c085824518dd413642090478c1a2112401c69d083a108403e880310d2023c4a0876090071ffc3068802a08b023c5d54f038ea21d7a722c6291f3121f60f780be838b107403e81c510fa359477586010db231e450a8b1506de0d7c5334d65883a108403e8d651062250615681ad1282009c6cac3e108a5359620e807d10ca21a45d5885b16212eae18882da96c7183c58641418096050243ec1c510f92b9e3068a1c90fb061c20e860110fa1264503c65b05b5061e43e8443083a01f4503894100120c0c052805300a2126432a845f0b563fd428b818717a21ec23d5c05300a22f440c287aa9307260c1bc8b6c940f21f420e8a07127a1262564c60d17752b1e4938ac586f223aa55cc97106f22c7255acb2715070de44ba4a0b8c1e183458d4a07883a01f42489046928321a449ec0e305b521f643e84530a6a108449e89410cd21a7c501c2db13ff195c2d6490986e624224a0cf9d127f0b0c17682da927b1aa41f5490f841222da483c2f90cb921f615681ad08a6108403e887d07c20c0c01380a508be014c02887a7030a148243ec453083a108403e83eb001221a416d83110d3d07ae0f587a780a601440c387a710e921c608588748fa71f4c435cb1d0ffb0dbc53447d38c1e41123e8c06903091b6611982f505851aa6007800d058602e40d746018152029c1618021035d1166503860d16ee0dbc541430381e204da0f5c1850a35071629a8191083a108414f807d082a0b1403f82d1088e111404a808f18f207143e988691dd61ff42d785850ce219a42c5860105ba0be417a83690d5221ac0f586d915cd07ae48787d1127e241c31583a50c1a362c69e8cab1aca365422c825103d6033c18146d99e0a1b64369875b0e1a17e477c862b158d21ae4358b648d53282c5248a47140618ac74b86a90bf11ff63fe887d10d621c4307893c90e33c14369860f0e1a3be4562485b8c1a183c5d547fd948a183c52447d38ffa1f4c42d8f050dae1e045f1887090fb2d8c3078b6490d725047818ac890d30aa40d580be90cb21a4307886a838b01f463c807f0a6a064414f886510fa3bac7cd85b10b5e19c4334858b0c0202e417c82f502720da44ff8aed044a071436dc60d15dd07162f2899900d23ecc0c28517156a0c841c687150db624640e28209115d2ad655c8ab5150b18ac7224a07950a0dbc5bc49ff940e28ac51489ff0d0218ac824c3a51d2e3a9434c4f9b95da320e3078ae898f30bdc7cd81f9002a02fa513c60d0c1e2daa43fca270c1e28aa43ec07d035a0ab4411802690cb14d482485b10b5e19c4334858b209a2194775860101720bdc17a813906d2))) (q (q (ReplayFast.packedGroup 6 0x21fe3bf87870e561d3c7864713812e105443f8713110a183c3b088ed0d3a2912476c4a120f61d0439f872d0e963c32442c7130ec2105434e875f949231b483d8f19079e1cfc081874b1e151c560cf80be8e2729043078a3c8e2307143af908b0db2389414f8415110a1c4c4768911125a250c388860d1262244c250832116ca252c2c585e10bba2544477868d12111c463068aad03263be438887150f021d0c77b8be316f124be3458502925b183c3068b6b128e424456549118c1a2c22476c1c50ebe221447689230e260a7c20a8aab03263be438887150f021d0c77b852d16ea1984349893891db07145834713a1161b64712829f082a280c497860f160623b455b892d03263be4389875b0bf22d9c2eb85e3130523b6501892f082a0a7c3078b0321161b6471284a1157624441908b65128a175c2f188ed06f225225b2c5890d023c0a55dc415053e183c8488aa6925f0a7c20a8b0721262aec49781931df21c543a1852b16c9424e583829f12461054555909183263bdc7208ef8a11711c417c87d2910b07143af8a4f110a280e50180bd211310dc841c3cb16430ef42d74a03858608ec5014943926e0b0c05e843707960ef42d54937847616b23e9c2c3004a10da3afc7d30ebe24dc3068aec927318345bb49378db62dd23b1c5130a051d7e84882a90fa6071484482ad053e420c3af860d0ec6162c58384a117c61dfc395908b09851d8e58384a10ec61dfc39584c50216248a3b1ce67163d1d7e8428e25082a2c9449c875f0b162c242508be30efe1cac39f84c50986149c0858109079e153449b88870b561a2c28987630a151d7e584875f164124e6849810b128638fc49c5093a126162c5f1877f0e56422c2645093a12612843af8baf1e2e41ea849cba1194332842fc50839652413e3068b268ec717740a685e104d51d7e340862b0bf21d7c3ad83a1209d1d7e25085890d0217e43af87630ea21d0c18f90831ded42463e98884a11f18a473a4a5b83ee03dc0d84a5994b6183452c508d8cca1312845c3cf0b5d42263e990879416216a842c4710c85420e0c883989e333c6483d4c858a9a3212840c6810c521a5a83fc0e3063541961d583629b732c943148b1e990b0fcc6dc4c73990a31cc34a8c8080030b9c000405b827a016a825c5450a922d52582c62720951f4e0e288710fa52c065828b1516022bd48328b0e960b2a145f1877f0e7e1d742fc8b051baa2be2542cb23150a2bfa832c54d20c941ee2508d2aa0cf284c5078a15143e38fe2508d2b1c7738ec5f14ac789861384203856a947f009c19a8921896e19d2438c4710836122c05d80ab016e1a74490830f0552389420a8225147e003471f8f9f158e01a432b85ad0cde19a443850598a1a140c0a3852090e3003443883b520f236a628b86ee958f3e6c19a8ac71b520e62563c3a1076a41e45634da9832236a27cfc30f156938fe5278657143616b42c5906698db29045248ab9894234ac71f84c2947f0b44229830f055a01f401383e1008a293c636860f1571248615682a91c4a01f420a865d0d3a08947cf8453012a009c82c85af0bbe179433786691f461dd451f8921156941be5b98a8516b5248619a887107420ed483c8517124241f483d8af120de2baa83dc10b20f541f658a906f161d41ee43a80ef06c921c619a8399060603dc2868870947f419c50d4a378cf21a4c73a877f0c561cfc51b8dd5147d419e5098a15143e28642a290658c5639ca82cc33500fe0aa483285e320ce0e641d083b520f2293c82b8b6320b22486493906f124141e625b81511e8941be3158e74a0cf06445278de320dd419619a82a920ca0e641d083b5149e419c07a80ef1e8a415c563cb63158e416682c8f9aa0cf31b41d08b63158e3e6c83c9059096e419a82cc10b0c1e416283cc66f020205140a8851710ea41de08581091101419e080835b0ce9419603f819120ca293a7cfc44705b51f4e0e28f9f0fa53f467e88bb098db31b45764f9f886e0ef483347d3838a10dc1de83cb0b5e1f4a48ec91d055202fc7d881f11f3e0e627e8c545174d247624884528fa7071421b8019123a0b6c03e82a9011e02fc7e883ab0fa541d63078a689fa30ab41548fd10fa71f4c527506d8c1e21aa834c60f1606331c57b506785a23c6e32d84529b533c6c5634c6d92462c4458c8b0712ea1514085824518d931d61b98974923b071421b8191077a0f2c833906d18ea41cc48e4871830a21c248ed069086e0ef420a84530caa2d8c6418f1b123a247c2a283d51b513c6e085860f1e362c0a438c51f02c222bc4408871116931d68368437077a0f2c63a90738b5641c632a8452a0df2bb45938b07163e3bdc71d8e6698eb41a421b8023002204dc1de8c748e0b1c143a04c7592462c4458c8aed160e042c2a283d518e941b621b83bd0796114c527906b8caa16aa834c48d0de1419e0e2843703220ef41e5841500fe16bc527869d20cb3cf46f1c60f161a247c5748de316053cf64918b1115da2c1c6f1c52b0e7b1cf478241c5883a071404b8abd149a41140c881a50a6a068482e8f9708b32eac36c8097053e01f46f182db05da1dcc161821d091e407c0078f7908a604d408183cf1f3a05d41d9867706be3cf422c84c90e621e1c349860d159d378e5d586d9012e0a7c03e82db05da1dcc10e83b3091e407c6f18f7908a6) (ReplayFast.packedGroup 6 0x2fac349877f0e7e3c345884beb97622b345dc8b8f174e2efc2a48321094e3f7a580c6d900fa0b0c49a82ed077a197426c85e903020a4a505c94718f223b45b29095122212ac288903f047208ec7dd8a0b20da293a505c94718f22d944768511212a04bc5f5844714360b6c1878cc691db251c63c8aa516ca422c36c90951222389403e8db91602388c335866f0ce637642ee82a707660d840ae8a0b11da250450d4e23a03e2c046dc894718f22a9436c909509a6135478983bd1c4610dc05e83b306be425e5058a1b2132402a80fc69f160336e44a38c79154a422c36c90951222389414f807d082a425c335866f0ce637642ee82a707661a7480f84db06c22c0450d909b964e42663708940a03f251c84b9095095e10dc24580ab1c4a111c80f5097928e425471284d308860ef422384370156407e16d830f0cae3c0e03486ee9b73251c63c8b65212a38942558f370a06142c269812f0d1605cc22184471b7238ee2f386ee9b730b6c32b86ee98f3251c84a8911055a216c04b8b8b16123f8c2328437079616bc4a3885b12224254156809717162c2403e8dd909b2047c7058c790a3d22d61bd88b498f3251c42d8911212a0ab404b8b8b161201f46ec8e0b123a1a7a5c5c07d1bb2134c26a83bd16b3045c013491d812e0ab403e8911212a37641548e25203e2c247f18465092202fc0cf891d03a92c2603e83bd09a2009c0d181d690b70ab403e8947122242546ec82a91c4a2d6442d83dd09a631e471d869d0a2a421481f8f31066a162c1cc83a11b723c0c3068be31cea2c243be862b1bba2e2c2a68e649e072c2c3068b91178232163158c849b7323b46dc8e7491db2e9c5e18b8f11da2efa71dc94710b62d643204c7980fa244484a8dd907ba13642698e250a2240fc077850d0cd216ba320c2ad00fa244484a8dd907ba136426982a90c82147c0898e3a90b7216c63c869d141531e6156807d128e244484a8dd91e06282c42dc85b055a01f44a38911212a376434e8c78a12b00441ef8095212710dc2328452a07f01f4013812f207d407e03e84d30a160f7c1de9027004d3c0e4a382a9055a2d648488c791e061904488901f00460cd421b839901760ed428f906982263aba80fc60f142e0ab4154807d004e147c1de841b09b205fc0ba81812126080c1d5886a9e07244403e841509a613541de80270226407c3078b0d20d2243e487891e98f3251c1568c79164e10547818b06a12702fc37b808f09220392320c9111c4a144480f8640a12300441ef8095086e122c2294641825e190280fce2500460cd483c843707323c8e05d83b48c8301f426c83bd004e0cd408090790c820e62781c923162219e42a286930efe1e1c39f874f1e1a39b428888ba998f22345934c79922201f420a84d309aa0f7c1de802701de044c2828b0712462c4445d8afb0412331a24dc56d09361a4a5acc2ad128e244403e8b591bb2251c5ac82ad122201f47818c7914163c8a758c07d09a613541de8eb09e4731e442d4f1389a6110c2c14f0d960e375457d4c79928e2d644888f0b0d3a31e420a860f03222c34295cb1d0a562c0a785c2ad00fa3c0e1ee84d901e238ee01383cb0b5d31e634e8191082a2c445938b070a5738ec2954b59801a00444a6c1b1017610da4a3c07d095a108420e8539128e2eac3008097034a06843548935054e2d6416d80bf01be038c7bc8fe309a2407c34f46a987be3c4a300c4ad0a72251c775807d083a180463c86d90d5203c426c83dd12991aa62568539128e3bac03e841d0c0231e435486d9084224d411d8f31129b293c4a6860f15960d7c3fe4947883a108403e83930ffe0154029835f127b1fcc434c84d06de20123ffc1ad055a21a4013808f07be24f42294711817605520e2c1c50e22251c3ff8c6d812e2a945b283b103ae0754368813505b6003c17682c296cb008401182c315cf02f421b4aa5817202ec3e9494b83f20eca4a1c73f1e4524e60118011026923b63148c848fff07144a387110ffe2dac7cd47ff838a1c4404b89470d3a0a7c20a89390ffe2d944a589430bca177c5ba84a111da2a945738b0e96eb0de44b6494b812e10544a588ed16c52dae4a1809716cf195c16d4b658d3a24e43ff8b0b09420a7c20a8acb1286177c5578b2315cf0c845b24acb8c1e2c7249cc097082a24e45834a5980420ec24a3c711038a251c3894a4186f622ba38ac36f14c11c4e52c8a410e260ab415489110d3e1c543068abb86f622f255bc37b11652ab61b78a6494b329043068b28948329045764a4586f622ea520c713164e0ab415480971222105458388ed16220dec45d8715812e01f410d8f790e2a046c087857b004e0ef47f1471580fa075438a8582922300644884a3d896a009a4a3c1c50e220ab444289471306320c501c097082a23b4307869d1619260e15688851297183c5814947838a1c445838aed128b1a7404b8415127323b4588492d82063de238ac465091e1c52489c213017d1ffe34e8097082a284c4768a148ebf086409a4713855a0aa4389888515ce025c03e841514821ffc51584a10ebe29644898fe30912123c2c080bf033e0752489c3cf170e130a442c0970d3a24241ec8885122302dc21b4909812e3f8c83884650b5623be1e584368ebf29043af8a2a910b01f41ec83e1086e009c05580bb0346075c0ea810f044d)) (q (ReplayFast.packedGroup 6 0x1d5c2db49978c1e184c4cb4d658b1218ac8234ca195da31ce30989ba98db16c42d683e11e392b1e3a7873b0e621a0c24f8549158d1d7e401841d034e40d429c866f0ce60e642d782f7088e0f8415e81d50ebe005c7d843a38d3a0e8a61bc32d0dbb1a341b243a387461b745b2c613164d25d64078b228dbb1b744e543a38dba2d946368ca10746184c58843a386de0de43098a6d12ea0cb42f28c37074631cc57d4ca193820dbc1bc89a112a60cb42f28c37074626f4639c5491b9531b636e898f0c26286a61cc4b31de90e8e2598ef50d1e0e8c4cc4c378a42145c2598fb50d1e0e8a619c0b904411d7e04681d50ebe075a5b2c6dd16ca2fae58c861d138d2dae347814d0a0d2d9636e8b638c1e184c4e14b2d86260c2c05f4b018c56291a55ec611122d2ad6308861313b1293e3098611137129368468340928f184c3088990884f251c81d902d010601f481e81a71f22075405e80bb084e384429c81d71c6e08e43358fc520a1280e2c286749307271c30f8adc928f00840119038928b0f9c2d7493580a61432476caf10e2b1c5450748858c22183c56c47a186f225ba36ec6dd0f421f64436cab514351e8636e87a110da21c63088ae090db1f644338611108d219e3088a0c90cb18ac50c48618c22183c5a4485d81ae026a3ecc30f05a91e9628187a50a191d961b9895c8dbb1e843ec86dd053e203c57687650c222cc23b2c611082a328459646dd8dba1d9459348259e8a3bd43d2c14d0a411e8e2f28a828ecb1e843ec86dd14363e7c3d1837912ea17943adc29d1de20b6a36ec7d90f42209430882ad1006203c14f87a3082a2b8436e86570ca616b42d8866f079614e421883931c22011448b810b18e51b7648b8adb0cf618ac2fc87650eb61b743cb869907421e940c88f0500fe0b6a423c37912cd20963ec829f143e20944078a18904b1054650480f8b16177c2d64803897606b429c47d98f421f6430788018c362b723ecc7a115b2184458c47d5865a3e123d3c3c308da10c23d2c5390ce60e623d1c1a70a7240cc25d83c9055a10c434e80ab0176384404881d703aa046c11347a180de40d40f5c1eb00de1e7e16c84470e270b54386c6570b6111660d88ec283d71a747cd806f0e1a07ac05d84370792389420a8a4f08b21c4a3cec1ef03e60e6a22cc45903220e6c1ce83a103fa19b4286860f20b51c4e03781eb0e251cf619683ab072d1c4e05d84370792389438983a103f207f41ce866d0a1a415a389c0bb086e0ef420a839b03221b4c229807f1e791c36037870d07360e7419683b506120b52386c06f03d638940c881b100460cd421b8397017a0e841da9079082a01bc527905708b30b6403f8de286070e5c114c1f9036107ae037807d083a40cc0d581eb0d3a071441886d300fa107481981ab038a0024181869d045202d438687a7072e145c29083b51fb23ed20f5c06f206606ac34e853508b200240298057016a0c0c16c844510ca1c341cb83b51e8a07aa386d03300120c0c02b80530a6a19b428681eb0da7111432d82d683d708a4029805103d51166037807d083a40cc0d581c58dee0b520c3c09505ad01be0c3845900de0714636818708b201bc38981c596d60ab4442406f88b2061c0378c6d00de1164389818680df11640c38097038a01c403786d321162a945b28f15076230cc61c8695186d1b4e22c8187038a1b4c4c18a030c1e2172369c867128a218222cc187012e0714038841d157a293482e8f97208a14d40d281a108b1061e0e281870fea20943e4807100de3c14369870d2062203a0c3c415038a061c3ce873d0c1a061c34e884703891cf6038806f10ce20043ea88610e7a3bda3cec8030fb11e6e1e480ff1c2210da0c3c69f0f36061c43890888f37061c0e2807100de10545278de310da219c3ea886102163c620c3c2ad038a01c4037807d08421f640d687a3030e111c04a85af004e3fd43ce879f0f361e8408581c71c863dca0c3c1870fb11e8e3ec81ad08420ab40e2807d0f46009c04a8187830e35923d1c7a30c1e1e923acc44308ca134c25784ad086d1be60e28947212a31e45b289351e6207144a38c79154a2d941d8909511da025c0eb81d5023e1d6426886f91fc51d665528b650762025c0eb81d5023e1d64113869d1e2a1b644888e251716009421b84651fc6133c7ce8a0b1c2e38ec3469096941740a428548ed838a421c295c69d18f2251c5528f1511da1d6484a8b65126a422c36c8e251416089428f852b088611942228437004a0f2426c817506be0cdc33a869120e2175a4a0c77f0e7e37523e9c46509311d6605480ab0fa514ae4768a0b128e31e484a8b65126a422c36c8e25082a1d6452789410a56183c2ee868d0ff924d603e823b079624d2295c60f155e2c2c4a48bad032614aa4a0c4150c1e147c5528f1516ca422c36c909515ee1a0c4a08b63160219ac339836110d52c0618786d916023e74348835f176b05ec1494b6396c61a4c3bf873f1baa2dd24a0d08b1c4a2c2c6428bb48eb3282c63c8947154a3c545b2908b0db2389450d87590cd619bc33985dd17d60d840ae89408eb3251c63c8a1b11da282c28f8b65154a422c36c90951c4a01f46dc85d71c4610dc49a80ab04761d642ee868d02ba2c9c84c81849c4738941e583bd0bba1364346909a9b73147c5b2908b212a10545808f9d0cee) (q (ReplayFast.packedGroup 6 0xf2e21880ab205e2d9c2d843a387961e8c2d541c7a10610c405e8c7316220e8c1cb83a1038e2c9a1d1c67106661fe470841c7895a134c26c81c7025e14444cb41c7895a136409185b10bca223203fc3a3006a01bc256853910821074210880300fa137c03f844717d606ac37b87ff05ad01fe03780352056200c256853900fa108420e83a309be210425684d908a6040c0d58191207201fc4918b19038e1b5c3c08be30c3a27e226fc4ad10820f7426c84530082137a4cbcafb1d321e543c087e797c62c9a1d1c06f095a110c01a853900fa10841d187e691e70c2c149486184ca0ea41af47e7908201f420e844508422fac3ff82d8874712b426c884110060e8c09184df9f2e009a1d1c841100631b42f28cc7143500d634e84df0746218401a84df0da7420c21a44df80de00d44888e2500fa137c4cb90910da612bc6ec8437055a02ac2458cdf1fc60c3c32b84cb1e051b4e26f8997012e01bc01a909112221b4c7f18eb10fcd1b4e03788f31be21b4c3ac499789be01bc1d18035132e183c01a806f095e10dc23884ab074628dc4078b1c946f00d41d18e250c2627ac4fa8c8513c9265e565891d9fb22af4199891c929b1a342cb8674923b0f7442d84d908a607341ce44df8c1e137a3cfc04101aa026226fc3a300de137c63c879f1639219e2a6854517091906037909112223c2c32044df80de0e8c01a854716390e8e1d18867006a137c0108025086e02f405d891d055a3cf422c491d806a137c03783a30d3a25343078a17004a10dc2458333082a0f74407885b08a628541ce8397039a0e847a48a368feb19bc33587f489bf01bc01a869d122201f44cb90911bb2137c04b88f317161f9c22986d389b21b4c08f891d0a3d137e0378035132e0e8c63c860f142e01f448890911bb20f7440784d309b23bdc7e2843700460f2c81f85110d222f8c33a87850efa0c7c3ab8a191bba19e42c4862b1f3e1a8c2db84df14213bde1968f0501e20e724cbc06f074600d44a68abd132d2c261ef845295cf0e741cc82f705792b1608f851e957b24441ee8fd92106216c55e8453086e0cb40498fc4957b0f747ec908310b6114c21b839d0126068c708494d80de0e8c01a8547132d1be61b7837b113d0e8e30780350df210d41de83cb07920e8c0378abd09b2047c1bc837b116e222c2f285aa921311fc2b546f98c1e1be2300cc7905b108a633984b10c0208a41ce46f980de0e8c01a86f9121231e44798cdf061e3bda484cb6306f20dec30983dd12a6223c2f287c9823e3fea37cc06f123e1f242a386f90fb22b12479c3dd1211216e8418ae718e520de1968fba8feb099c2ee47e796122e2a36ac021066640441cb868d07690e8e30783a28c0319cc25784b1129a0e7a1d1c035122238940378601086610d401183bd07920044012888508e206e4407903f09a6144430883a28c0306e4037860110b61b543f2837b0ffa22dc78284b1022613623f2c44705b11c4e33883968dab0f74389460180de06e45b1854787ba3f648418453086e02f405580bb18e60264006845885bb0f3c26c40c5895a3f0a01ac03510e201bc2568539083a108401a807d1e26213406241eb8bca16c20e2c5910b5903160d59038806b20dc03781eb07ba3e6425684d9020640ac29c841d087206ac0c8807d0c261fd40e288f30fca1f9c34e89c51382399c3bf87850f0e1b54391874f038e070c1b7807f0412031410389a108a6223c7da847b092226f42b580bf0a8e373c16e8034838b01bc256902b0a7210740d5807d0c021f640e283790fb51fd620e806f095a14e40d5807d0fe61fd44c786f903893e662c585df0b5507ae0f588369d630ab416c41eb80de12b481585390d3a10543088613103a2b5c4dc880f1f32134c1f183bd1d6210c415681ea9f332b6c7338adb0c5612b429c81ab10061dfc3be875d1bba17e47cf8f99053e15241d0839715a619b4196851102aa3eca822c37b116d40f63458674906f20dc5b14fc389a63d4c1de8fc2a0770dd44fe50398ffe071241bc885083a01bc2568539035640ac295860f106d40b619683a9072d20de03e8837038908b6065822ca0531a34808501f8ca60b520f5c0ab205e0b62037c1eb00de2bb2639cf970579264e309899280df07ac7ef806f18e53f7e3088ad09fb311946f88437079641aa715ce2b17c53f1603e80bd0176106c01383b5066a0e5a7cdc30f05b5368624f8b80848f091c12289529283250434943a395aa2b4c6428ada83d71a740f583a3160e36845934f978b2216ba6d0cb11082a38fa3a1c3d5098507ae34e83a303d6368440784150e862c2c7e28b148e8710543a185f114ab184c4e045f18be2184c4df47439426285483d85451f2e1d0c52a87991f3d3e5e83d85450e861e644328fe69b4307ac7cb8f9b162a0e8c20a806f086610d42328471077a203c6d08fc5a0f615143a1879916463e7e31586810d2d36865d18b430c560f4423f8da09f373e6c037861115ad3e6e1d184150be201bc3088ad49f2f0e8c20a90668be3128433c907b0a8a3c643a1833d0f3217c433341eb96c62214037c1eb00de3cf604b82d89e3b009415e4f138c26272a786c60f0c2627ca782c32d073a1cf40d84ef786f225c222cc1b108b13b0e309898e88b311641cd4e43801e3a8a71dc5490d2d388e18a865c9bc71c643be4db98f0a) (ReplayFast.packedGroup 6 0x7242d890710caa01dc049844b21063f0c7ab839c839308a40d3819f0f4615848028469089501fe11481c90ebe069c3f28563083a1f141f0853d097602dc05883d9004e19cc1ce89370d3e179405e8e370cd611cc23b866f010617741d083cf0a8201fc08187bf0fce1e3c5178f6b14711efe28b87bf09921cc43c38861150a2c9a430c3791cce25ca3f2c0ad0fc91f16234841d08951d7e3af903680ff08a40e481a703a6075c102807f079e3d6481b853d0a8207d424e866b0cde19cc75a839d15ce0e642398477010624dc1d085dd0d3e17943e287e70f1e3dbc51c478f8f1e2f8a3f3ca4914962c0473947c58a2e03843df8e4f09851efe576906f0f730de44b440e1a0fa2c4203fc1c9034e074c0e481a70d3e0384109807f206e112c2458eb480ff01fc3dbc46f0ac51eae03b807d014602c43e2479d886e113a36ac08d1eb2112423c80be8393291c2ae82290fce145c34f86d503921574114869f00de1edc3f387f310c21efa0e4c06f07c20f641968ff5207e0e740d181c9026a1e74028805303191b563db82290a2e1b543dc805100a6029405987ab0316089a3dcc69f04521f9c1f083d90f711b563f383d907c2291c7d2903f0aba08a434f806f0f6e145c196873d073a1b548178e690f391b5611483d907c23e9481f832d073a068c25e839707521cf42ae806f0f5607643ce8ef70daa112475c84010ddd291e11487e70a2e0f643db869f0aba01bc2ef86550c961794200844f148e1dd44918dc1984e36c42058dc0a0a301e40098f0aa07f24dc5e850399b8633dc2b48dcaa057008425e8b58a0233a741cb4f49802e08f415980be97a33d2477b47b78f6e2f441b647bf9e061574114869f00de1f9c1f083d91dee008425e87bf18d92f463db855d04521a7c03787e710d221861f083d90f72381c3df8bd110c23bda5e8c079015a02bc1da8f0a90c3043c1ec801d18d91efe1f083d90bbe1954348844f16b201dc77b47b99f4a3a7477b80210b2212f433a880f0d211ede11487e70a2e0f848088861002a04d402b805500a615745e88c370f6e1ee43df854d1b612186808832d1fea1574114869f00de1f9c1f083d91dee008409a869f065a3c4c0cf802102ae0f641f084bd205210042ae8861205631b2817c1cb044e1244227502b8caa192c23c844f011a02fa808c32d0aba08a434f806f0fce145c3ce801700a2014c5738e6903920632734c05300a2062a3cec3d91cd2381c1968ff507b2043c3ce8c6c9feb01e400e8ae68f3b0cb41f083d90caa17942d4844f0cea1dd436281cd0f3a0632734c32d07c20f647d28ef70042164425e86750b2216b432a85e5089e1dd40c7818b03961e761ad8f0a81c3038411380b918e61e72070c0e11cd13f660b086f9117d1f9e2ae87e70d3d3f160ab835e9f8731cc05a82b31ded1f9e11487a380de1f9c22542299f521e8c11484ad2056069c29e8e4d88de2e0a114c69f04521e8c1ee880f142a283423f8a551c9a15ac3a687811cce2862726c54514252ede08f8e4d1f42075a562c4d3158a13623d1c7a3095a202481581a709a614f43f2846f176e158a7d4c3271e0d28c682f874c924715242a28a308f471e8c7248f030b5e12ac26c8129022e16442c789231c22260e05985611fe9251e4a389829e9302d415e4f139b760e64642c1f303a51e8e642851f0f45321608f852b8a561362523c55d147628cc5238c8514913c2e1cc839b00f63a72782c07900f60e6a781c0a3015a089c7d44ef79d3a009c0d18ae69d6333ac6c285691b193a761998335004d00b66918c2719ea00b46b44e839c4a10cc388c7110a190db637c836d14e136ee0e981d701a6089a1b6c36d117d331e849845098f30bb415e4beb8cfa19fc5444229845212b40d3853d205611bc5c188090fca158c2698bb789de2d647ab8ae697070f745bec3bd08612d6619985910ce92d3e2a189431ba908a611483dd13dd151e2a386110c2618344eb4acb80963a0a55ec41713ed2ad62a489088c831904309860d13f5295655a89f90c3e2d4251bc66f1e6127de23f8dba8fff1a34131858b0bc21752114c2290d3e1ffc4f7ca4f130527a64f4861f167d27562a48af2932f1a3474e49238cde16442c78b5909b124762c8858b1f9d2446235849891232954588488d962a0dbc533485b8bb21754400c47507f91ffe71887e78caa16c2114c07d045211bc80285610fcb02e41008e3684530ce411447a38a56134a386c5491ce514b60c8852c8daf2c9430c89c6884f40d43af84268c832f0c30c89f88a8f151c5a7861f13ed18061de84348a8f185c30c89d48a5f138439087408a5719bc2d743cb8796186430a89ee87972edc30e89f684531a7c01ac69d079608a401a83a289bf055428643cb80fe1b4c114c035143600d4593806f00fe137c848852f045200d41e5852b0fca136477b90428a5f137c04b860100dd137e1e5803517d50f2e03f8fd900de0f7401a83cb21223f8c38682290c820b52114c91100fa08a41568dd887970f742a3885b157a0ccc1ce83970742064448e84ab093a10543f3877f0efa1cfc6ee852d07963a645be43cb972a14bc5c1407f8d3a01fa0e3c37b1121070e10481c280ff00d450d803500de40ac03f8803038e0e8e4008b18838f01f40e383bd07c610c44208027015640bc7588982838f071c1e583a3164d))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c1df85370a8239cc81f502f8de20aac2ff858d0b5a1ae42d782af00f6425c8175099943e25e41bb88bea12f0cc400680150bd6389c6ec85f08d73025c16d86b9089d4256538897921270dc445f50919cea41f65f186a709922a7e54f83a514c1016e5f18e730efe1cac264904b00b540be2c685af20de01142d686f100f60aac15785eb0b86171c31d8623086e40ec01383d907b61bec19281350d3e40bc0a4835f074239d481f506f8b1a16b4378807b055617ac2e3863b086e41bc045907b20fa1a7a846c1a10a79422e0a98f44a1132c2c2a28b14a0fb40ec05f821d03a607e40fb835ea0df0aac03d82db06360294837507b86920daa551caa30a9a2a82838c0f301ea19d2547c679151d41be0ec821d0d3d41b60ea857f0d3d41ae05580bb044d419e1988360a0bf01a410c806a92270864489505d83ea074a82dc1d502fe075a74dc3611d360eca82bc22703a11bc62c686f10b59414642687db06e62012378c58d0c1211c416a864f0de1411e5708b0b0e5a2bc2070c37b01c141161bc89768f431e8458a50439626185c56b4caf88fe32ba4e8ca15142628344e88a0ea07f2da4594503b80a602cc1d9835ea0673944739502f843a02fc04587cca05712ec29c4ec58aae054c2864e519ca2284a5b4c61715c11bc616c85ad05aa022c1798b691bf50dae0b0836a886f16341588605086e069c819839b05fe080476244378de210da657c3d11b390dae1b58a1e8de30ac479e44378b1a0ac4302860908e22c84217416182c210da20dc44f0de2106c7064cad8d1617525ecccaf17b2102c65650258a123b342814e518a9a284237cc6f91ca1403e0d3853c9feb096c14a4b8d8d022e327f9c0a9014e0ed278ec0a91e393f661dd84009f8f105c59c4fc385e20ed27c8d04314353e3e1e58f838d3a005a579c4a1093e2bca7b7c625208d138e34184e30d2d2a3e3418685151d3db6341854d094e3e3c34b4f6b815615927b0c4a1094e2d6a741c48f091202fa00bce831c02005c58c4f49a08a285a741c01716c51ff63fe8a16945728ac7414f258d1619d477bc595201d3a7e4a680269cd30f5c26c44e39d3e138a332c6650a51394681d88949c9f04ec1af4e378c3a26fa700c61d0c1e271a65eccbd0ef90db61b68a1e9bd7347c58e4d958d1e39aa68fc61d0c1e27e251ac36f146933965568a1295030dbc54649819f8e114a467c3ef0ba5016e28c88cf16ae260402d8a8099c31a0c253854d1f1e1a6a049c09303b132867b6869a98e70cd457343cb87961834309860f13e12dfe2a2854916fd277e2a289de91af15142a488d693ab15144ea4c618c5627125e8cce515cd2c0608d809303ad1f161ea8ffe884f109c3e24a858a0e1424239856094f300948154a498156158a00bce13002d291e05d849494730dcc44f4a2b88de10ca4f4c4b50ce927462a2872c9357049c1a349a39e4a38a24c9c10306891cb61e8847f1ca23ffa213c7410e5a3ffa159c5492101095602181d684530e747b08398802f005c1148255034e109c15986730a7a420c4a1c46f08610ace159839c926b19f47f98e2890c30f447144427834e109c29d47f188f615042b547e7928634aa3e7c36f0f9e187c30889aa8f9f29e430989a284ab095400b87cf142a284c3f387411436283420b907a8fcf1cb47ff87e587a228323e7c229132628aa12ac01704aa29523e2c4a10a510ace573800f004a0acc1f38c728f7f074c0eb80d301391e8e007802507cd13ce27b867484ab005c27983cf0f462f8c3bf82550ec91e8e1148ca08be3162c7c144f3802e17c42a3837903d62a0c4b6896f09e6259a3b2c9e90c22184c4e8475f89421f3a2f8c547045207ac3dc44f3882e17c2277c3d90b5d13a6398902488d317842d644378eca27f20e4c0931b2901fe008809307c2331a00bc01700fe16b4338859115cd01fe03f869f03920f641f0801708d208a42d484371f2212cc3f8855b0a7a3d640eb81d51c0213a4336868f1ec20e72274c67518c23a72234c399073641441998bd0886f1a7c2f2801700fe07241e78229086e19b4347839d05ee0ed40f981d302060e4450784e9099110de34f85e50caa01fc0e485a9002e0f841ec83cf045210dc24e8673096e0e7423480831cd60e4450784c309d31cc43c38be3143d10de33a8b59066a0e3c7088437089e01dc74e80b3016a3b12234c1351e25005e34f81c907b2069c0cf81a3002e11a403c8561016e31b2234c07f0d3e07241ec83e1002e13a440784690cd216b2274c0171e710e460b0836b94e20dac4bc416186f20dbc4af401780fe1a7c0e483e107b216a432a85e5002e401422781cd03961dd403c819f034e158405b8e9d02c219d4277868f09fe1d7a0b0c4f709d237ac0b08895117e03861bc888a802f1a7c2f2807f03921954114806f089e1dd40e581cd011a177c32585a9033e01e41f083d901c20e44234866d0d1e0e5c5e882b3002e1b5427985010ebf063c0b087be81c31dd40e581cd00f219cc3d18f8d031e3bdc3af84f902c21f140418397074222540708875067e338469185691a3d1f160b0818f0ce619ac1b287bf9fb222523afcf8d0346067c285875f02a91e8e29084eb03091d7e046819f00f211e436a82651e9111a60d1807916b23f3c49a8ef68723067c03c83910cea1a3c1da80b5017a0bec7a48ef68393) (ReplayFast.packedGroup 6 0x3e84053804309a2132c28f87bf20ba266e29b83b08f4b41e43d248db8ac2158c75a81a50f4b39647dd47098f420dac1f38025077e09b41af8aa90e121e9429b89df11b6254a384c36b0a82158c84d909901c239cc384899a8ee3010c3b84c61842607fc0c649f998c2271a4dbc9f913ea26dc4cf89dd0b121a041908c629b77407c2d4805b00861dd404182c1057e08e405480b9017a02742af84491e621a741a1836b0f4236ec335868f0ac6145c29b89df1b81407e3258f288de31bc43024e9b9b9a363c34a8dca8f4b1a3c1f383bb0f492eae19880269717191c32e4871874a258a3aec2fd04d917e623b8eb50172191a1c6c1cb039a063a02dc097008601dc5c5805b082a3d641de8b83086a02dc23784ad12ca14e434e8191039a069426a80270b2216b432b82d5053e3e741c6851f0d1e41ea1c6ce490f4221c45f1838d0efe15243ae8af90bf22bea02dc69d00b525960958ff680b7016c4b28bab06120f6c02180771d36407c0958fdb207e16444ff4e9b89a2147c83d868f0cae16b43388e9aa03f135433789fe9fa712b429e81cd1ea52eae5c58097203e022c16a8bab1d9324dc764865c97572e2c16a8bab00b60f6c4b28043011601dc2d490a101720a9c113903f004e134428f8fd31f7641ea850c2d51f460b0c11c834321320dac3d080e11f7636ec200851f0cd613540e6853d0aba248c50c90331b6216d46a24fab955e0e945384dbb86ca429c1b04b5d88fe15ba02dc9651716010c04b83e70b1e16b432b869d0a42010c04b83e7077e0eec0128e27079e1dd416a829f1f460b0c32a80b9017a0bdc5ae81570ac637041af853711ae41ec84a83750206428402d4b5d8a422d740e681351d6a3b447d54b5d9b760d2483d819121322d742a0838ca09715245c048d9a09623627d5c1550a153b2676482c292cb259416a83091f56047c32b85ad0ce219a474dc59104da3a6a851c027214a428c23c4e9b9d3641ea852c027017e084c0ce81d2a14715740d2853c9f57259416a8043012e0f9c2c789fe9553145c278902e92cb2e2c0218097203e01dc14f8bab1f5602f41618025126e0f9c34e811f1c9219547fb840108f215042ae84ad0a7a06441c6887190e22c9a1c6cbe31ce61dfc3be886515521c3c6ee8a8306f20e347cf8964955321941908aa89f572e2c5d5808b00861dd403b8fab023e428c26a85151f56047c03b87750086022c5c58bab214613547248fa3214a14dc045907b1f62074c0c2905d02920ec2853c2f703fa0eca7d8c1791f620d7a852c55d213e158a851c11f1bb2132c15380bf0426063a7fbcd4f068e0ca40134fab9f462e2c021809701161dd41f3802507760efc16180b905ee1a7424a8fab0a7a14dc0e68ff70ac54286536862b14d52aa6555862b155121964328a1a9fef426c83d4fab8ac241bc1b5902f1e8e37044ea87a18f4228525c5c043203e163479486051f561a747ac83bd1f460abc7fb80b7017638445c58f151a9e4284835851f1fa63eec1b550a19a9e0dac0a2835ea0bb072c07b81849fef3d6404580430eea01dc7e4905d1fee34dc7ed4ff78166014c7ac8fc9095a047c72485630a723fdc0c2505d895a02fc5c581a109a2417429c509f8342084c0e9501fa086407c836c2f90586192c49b50438b1a410a514c68f096e0cc433a4a238992288c5148a25208f129c2a68e60a087192c2d6503f9bb2009c08b84d482ef16340bb85ac9b37411c58a4bcf83b2075c10983b082ef192c0bb47cd829a2dac28584b507fd04365e785610aba07fc08645c38a8a109a0bbc6f10bfe0aac31184370b1a170c2d785ad079e178432280bb08d611dc78a86b902ee14dc24e866b0ce612e425683e701220b6c1468361207e2f8c73a877f1b362a7a35cc097089d05de37884370556170c2c685ad0bc2191405d8f1508ea11dc23580b70b5e0abc03d862302ee0b4414686b907b60f8c6ec8e110d3e045c3e6857f09a91ae61e78e27076241b482186b9212e075c0ab810306be424481f50438a162d740aa909720de410c4e8509b829a0d7a837c11d06912d7677a868f116719cc1b041778de210dc15585c30b1a16b42f0864501763c5423a847708d602dc2d782af00f6188c16d809102ee375c7688b5d07b63764708869f20f20cc408b867509aa0d7428a8101032240fc819837b11663db44584b5d9da20f3c71383e707620efc8378ef5207e1ae4819909706f62f8c3538b5ca0df0f3c817857f03a6040c837903f17c61dfc395909b213b2b4430b8aeea1372bcc263506f9c4e1a3c289909aa05f14847a3851682ef02ac2d781771c4e12c408b84d50d3e14548174177817602ac1e78e1107620f6c0bb906f205d425e10d8582952f1a0454b506f8d3e086c81f81d302064242821c88d2086411e8449046a08739cc1b7854514c905de05d83b1015605dc817ce8905252d764578fff11652d5e2408dce82ef0a4c1af817302ee074a35cd03f0d7239ca46dcd23050635a2016c9d510ea00b475848d996ae15345ae48d791ae236c2a688d88d73275482145c38b8616342d783cf0c4610dc837810306d6047409590912129170e37885ff205e170c0d284bb0a79170e81786f1055617fc2c685ad0d7216bc157807b0c4610dc2f5906f0b8e170c022909721360f6c81d8026a13701141f38135064a1bea84bc045023e)) (q (ReplayFast.packedGroup 6 0x163c2d74e718842112a6b4cb65139503266138d591ad203246a24da18c9618121adc58f004a108c1ad472d94ca151453346778d3a00b47ee86770b1a16443968091012e01dc6d04e59817202f41ff8e8e9c9b38440138495016a2e2a4c1ce111306009a6e0cedd1da619726d0c36b0f4a366e013819f16c312ec0d28b61128614f25b0c5370a7210c40d28e1095073d846d08b6093a3156c432c1a10a711cb62c78677805a16ba2fdcbe31ce61df44328ddd15060de47cf8972833f1e844e88d9b09ee0de44b689670bf61cb2016c80f1b820f6c1ee802d0d3a010c03b819f002e3e842c680a5014e02ac74e8677085e377a33bc1a7095a14e41148fbb0ac5067e6e0802d086e3ea40cf8e4d0069067e33b802d086e022c6e083db07ba1a7402180770b5a19bc33886690b22396424a8e7105aa0e741cb8309033e3b3c1da826d06c939c616882a91715396605b8e111b8f40fc08b8e228cef00b46e083db0d3a010c3ba80770b52195c16a8fa3055a19dc81f80531fb6047c0c546778086371c03b84d10996403c33a86771c46009c02987a106d63eec1af83a11b762132711c1a30202074c0bc8f129b8300b434e8dc1002e3d646efd0431e51371e196836a9b8300b47098043012e0f9c1df8f590d3a0f3c1b5832d0df61a3c5118d6da01e366a4b2c19f0756084c0a482028bf725bc2a2896c805b203c01645f98d1a2aa433a405b91a219d2016c69d005a016c1628771008601dc2fc85ad136e163405280b5016e191c71145f9805a016c16287710bf20f747d080d50cba3bfc7e545f9805a016c16280430bf2035404e831507b202d417782f11ad917e6021805b058a00b47ac8eff0ee219747e5809d07b20dac3d28ed30eea01dc2d68c6d0cde17e44b2402d8cae1a7402d82c5005a37047ac85a9079e0d0c768834920de0ca41d7909502061484271907d0bf53706021807707ba1c240528fa097070eec7e749df87762342016c69d0b52016c162802d1eb20ef42238fa101562e0c7e4836b095a0b147d080ab014e029402183cf00ee2aa47dd86750ac619dc29c81910c96181414f89df1b6f187c57049df8d261dfc3c2870f0e46277c1bc8ef912c5277e50a8a11141a374c50c402d805a0daa46dc87112bd138e160835b9a4e3ca2016c5a900b60b14021877500ee00b41ee83db1f42029405480a70156043455488db1f763c241ad82a513be40fc01083b1176e4264070886520650d6e3d08f091f460afc1af8f290276188c0a7908916162bfc25384e2829f2754739402d80b60b141e7802d1bce0a940a782fb12960ecc0f981d302062d945f18ff109ed053e02d82c5005a053c6f382a50b520f3c3d0835b16ca288e5f1877f0e5613dc261849f0f73284436ac37912d513de3dc8a0e86b701dc021805515520f9c1e7868f09d613dc7a08675004e3bb40a9814d09f2127413286d52132188c5f18e730efe1cac1ad45fb9ac6344c1638d5286b715142618ae4829f00941ec826d01523e82016c5a900b60b14021877500ee00b41d0810d013a0f642fd814f1cba1e843d28aa9144608f40138db70cd619dc1ad85371b764264087818a9b771a4c3be8ddd13aa1a6a6dbc36501f619d2511cf15214e39f40f981f91e52063429d86231b6d053e1628a231cfa1e940a74a239e5218247698f15214e080428545fb858a010c086809d07b201dc28b85210d1e05341b287a51551053e554823d09d6009a086c0a9014e0eca016c5a900b60b143b880430eea01dc0dc810d0bf60f640468a2308021e841af87a515520d84335901f1b7608f4013814501de03dc0a7853d044e15740164dbb857e02e405e85631b8214dc4ea4db7a13203848194a2380ee1a3c3d28aa906c117ee02d810d058a010c1e787751f420f9c71380a9014e02ac069802507760efc15d82a514aa19e4349877f0efa1cac39a85fb1f8a038477a854110ca39ca2fdd09b031e158c081853709921ee4511410d8a2e426c290405b808601dc02d810d01aa027418a83d9016a0bbc17885fb136e35b2616cdb7185a371a6b6c0770b5a31b4334906706d517ee32b810c89d71a3c490410d80b61dc4275865d021a111c2fd85ac821b13ac02d87710d3a1974086885590aa16b2086c0431dfe0dac7e587a5013a0f7408685ac9a4f182431a82ba936f16b4338858f0b220d1c08a80268bf317e423b81fb034a1582086c77100861dd403b866f0ce2163c2c8858d1da6009c3ae810d12cb40bc377410d8bf211dc0d2810c89d7016c02183cf00ee16a42758f59077a111c7d080a50e120dac5548fbb0d3a1e844b28be3139525963c28723138a26e46e989bc89d7016c2758ed120de42544d08375111d2346194832b004d1c261ed896489d736ec80f85a900b61c2479883d90d3a192c3d0807700860dac3d28aa90ee21dd446884eb0802145c6e08549137913ae03b80430f4a2aa41e78eed0d1e26fc33a8545096e009c11e826509d626dc2858f411ce20ffa4dbc07709f2054c36a44eb893a13ac4db8f41175719e45f183a11bbd23461b5854109ee145c4fc8e731a4e35b4141895a89ef1a3c33a84f71e820d9410088d095530cbc5d547a580aa02d481d4709a03e16a402d80430eea01dc7d080a50152029c05583b30abe1a741b5870907b6236c3d289df1fa640fc01083b1131e272c5db80e093bf) (ReplayFast.packedGroup 6 0x5de40781769d4f342c29e47658eca36842a689bc8f9f1f3c4a34177805a17940bb836c9b8f223450a436d8b6216b42c783e6833f1be41b641778d3a00b42f281c503d600fc14e829905de09cc18985ad0b1a19c4022804300220024005801702ee067c32d84010ce2005c3778521033e145a5c5ca0703b22e2c05482269b370f8c0f54c618b5a30b6338866906c52e3612d823c96cf196c32990a2844f02743df81d903de089a51cce890531281e04e8f5b208527fe0a483b28ed719e45c646ff83020a6a1adc2010765067e0a68f411db206120bbc17720d607620bbc0bf1d4e075a052c68d0bb101be74e819e805b00b41ad806f1c263182037c35b005a01bc052817707ba28e20bbc3dd08a612342288437006a41cc3ac90050ce2075482d86ff07310296407806f005a02941b588950f4a047c34e817703ae076426c8213095a12c41d8417786b601bc49b802d07b62d9c0e283e3014a009c08b81d703b2069407b89ff017a0c243b5842f05ae19740bb8eac93ff252c136835e926f3e9408f8f02814b01bc1ad802d0d3a0dac44a832d023e392485981d7034e068c2ae852b112a047c78c8e49080207641f1905916ce071401380a500aa0dac029835f07421e846cd88671859067e6ec8dc7004d01be407802d06b60b6c03789ff005a0d6c0cf830905b224dc16149ff805a2d9c1ad419f93fe0b6a037c19f112a0dac1ad802d0d3a10dc0378a07089d01be196806f08de40140ea839d04263e8c6228562833f0d6c01682db06b600b4630835b0d3a10dc32b8f391f62403c0cf503b8c6218e416150338cb6113a7e9c1ef07612e2e835876b17153ec6037846f20f536ee02281349b6f0cc41d8486790ce412c5cc4b6196c2009a6b6c32d13d1318616c8b670b5a24dc2c685fa816f164481940a5814a02dc24a4c45865a365251cc2d905b616bc18485910b1a0b0a4f4c68f13d117ee16c82db06120b0a0bbc1771e510d6e1ad85fb0256397c8288fd28bf70d6c01685fb07ba36ec1ee866f20e517ee1ad8bb70bf61a743d045fb81c239243f38be308fe1e1c3a7856b0a921ee21adc80f1472272c5b285fb0d3a28e4426858d06b616ba51cc5fb1da217ec8378847908e257c445c3751115211e1be8a388bf71a742fd47e7908e28322fdc02d0f4217ec5788c451ad235b420a8425161612842a28ab920a61f9a622c5fb176f36dc4e545fb8f420dac0168bb7188a22546308b750bf615042a48fb50f7131863d085450bf5311627b87a11ada10542128e3f16eb2dd45094bb78f42067c5db8895188a13dc2fd8a230a923ec2622c36b1f6a15042fd4bb786d600b43d0819f176e31846224fb187a22b4a622c58d0b5e42bc81d83cf1332288c5f1868f09661e1c281874f188931861b5802d033e2edc28b85211f6a15642a0858d0f4a42bc81d900503a2318410c8fa31f612ede0d38bb68baf07640ea81150bad429e1928f849bbf15447b34d6da14e3bfa5dbc0170b1a07540eb85af002e01146ef908307ce35b45db80a50166089a85ac11f19a93f4e0958fa50a561c261f187089e330f6c25784d89c4718c43024da18c3e184c56e4d6d87c60f6c6ef807d1ada3a747e981a7073935b603e82b91d3a376481f8d0b09a2388a490c68b12412c8629e85d780f2009a271cde70bad0d6e590858d005a35b41ad8da1054a429c49b84e29b430f8420a807d084a23441a3810315e22c5478c8b0a9adb34141f383bd20752c8619390b3005a26ac590858d1b4216bc1ec8d6ca16701e403d839c9adb0f9c1de83bf1ad9368619389ab0b1a009c4db82b91b4142c608d804694b3296415d50af8b1a40ec4a2c5af008a2512821cfcb0cb935261d881d49a1701f48214d05808a0d22625c20107312c860d1811503ad25165908944930719bc3348591104a14340368982987b30f46a48c4b0596342a622c541200a15b410281d0987b30f416382cd188930f661e82c91a0942b65548fb8a157283c7ff8a12a1531bf4746853aa14f3ca4326844ea14b04741134315814602bc18a50a18b1e42661ec85aaa0f710c42c785ac9b4f368c34a8da6995b01f463681a503a9175e2eb8cad1c1d40ae0d2902aa0cf0bb415f4fb989663ee282fc2ed05e618124ffc58d13fd417617682baa0b300fc82f4a47814e291a0abc1f702ad364e6778d890ad2364a7e3c1f701ee05525c7c1f907612e065c08fc7171d410e1de8026a0773ca42c68d272067003c01289449fa7163430286090c66420c217438d85ee0b0a016c02d071a3f4c817c12b09b2407e33983449fb70d941b081fd02ad3f4e1c6802d0b5e19bc6ddc4d9023e22526cdc6791b751bc62c686f0871b0e34709838d0d3a00b47cc80771fa6025c04884370b620dac19685af1fb619a42c785911f460d940298d9a9fb7195c16a4a978d36395c54b4fd38d3a19dc00b438d8d3a0e327b5c0a71ed5318673985fb0c4618125c6c68317190e360168fdd005a0e3433bc58d0b5d0e361b58677005a3e642d7866f0ce2164416088951f8a0e346304fc5829a36547a08ecf85f609b244ad09901c3038444a837d12b90e363d08775071931863d085170aba27542fd8d5913963b3c593438d8a2e0e3484c80e10bf61524508438d871a14e46308fa98f6e14f27b0c2ff0c8d3c4e23983fe9d9f0a8455749838cd219bc82c89829d1f))) (q (q (ReplayFast.packedGroup 6 0x11c40d6842ea1df01ec03e82a4a1db0ac480390eb85b243a606a809aa1cf177470786028f1b0a3c0c246ad88e21e32182c6ad06091b5636a8afe8d971b2c2ea4445888a035c2328496a1cb023c16d50e38892332a870c273052524ce01a8536920724cc084890286170c2c12f829a86d31a341b450df8b26181286ec30d05b5436e04582daa1b309ac11a8342a1af41c401350d5895a1354809c53d202614da869c2ad07391e460078790a1a30ca41a150cf87ba134a0a3c147004d43362129036989707ec6255069895a0cb40d69068a19712ac864c68f029a1422863c5451fcd38b633e85431c59034628a84da807700ec0684f2189563c82862c8530a1e430e02284d29c7338a424f8e389067129c41950c1829a062a711c5931c451236246844a916718c404246c18cd622ca0f0c1e1019a1b0285fc2f9058542f623384029a6342f413c82831a6142f6686827d1a051c0613182948dcb1b943804bdf82ca05bc5ef50bb804204ba85cd071025d42de7ce82baa15f07e41c980a0a157148c0d850a387820fa283dcf9d1c6941ce0f08c88a0db038c24b4ebb814e02ec24b40fb81f605725bec46516f91b8e00686e29c430c8c1c54bcb83f606ba0b5c16b040a05b45e546e380460fa209fc1df02ca1b8c09f4d3586a234d217ac23305ea09aa032c0ef00ca05520abc0f702ad246e01e8e209163056c0ac80a71d75170623683c3080915ae45882091235118e2e085ae88b7118c22d856a88d3162c234506b9d720a4a82dc0ef02b1416617e8270a0af297c1b78a0ca0a705340c65051a0422aa46ca504b91a2009c0888344a04316541fc85d898df127c6375005838a16c42d683470782011408880269f6319ec31586968ecf19cc33685068b6f1d9c2db4fa78b2617523cbc7570f2d1c9639286929c83375c14a45299c8214a276ec2b70552005a0ccc07b05ea02fa075c0eb03ba066211dc2bf057608ec3014a578bfe295a764c0d708ca111404d8011085d3a4e2c6860497571cac38f46eb8b263c02015c0c300561baa418c84d0fe62eac4188e930a9220a2749c68f10d12eae02a80530fe60dbc4028bab06bd3966302829f1df1394620a86029c9b064c7554da186420e2a6cfc49f09c116d62da8e729a6b0d3c69a4d598812367a64ac05700aa014c6558c950b6a327a656c6231ce92ede338866906c91a8e19086a297173e9c3494b218e5638a235ecf0105621c4a063c09708a1012e02586bc8007031c0014aad861e0a7251cc0451c4e04c2503c04507cd260e1958344923b145426a487590ea2f0c30b8b5090eb18343088b528ecb151472b472d808601140e84177817202ec32140378c0a379c2ee402d805a179442a802d02ee00dc369c0971f3500de34e802d02ee1efc2f281c50da600dc1ee8b670b5619bc26c811709d61d9401344eb80ee01f422840378da61d9401b41cb80f201f429e4037806e07ac01641439d2630a201bc0370a4200b40bb87bf0bca07141ec8143140e19bc2c584eb039640ac0d28f130a7a3d6420e872d0ac607d4656472d82a23fb20e5c6690cde050c290872d0aba072c6e547c992960d8a275c4eb01520c2c744829c8e5b3964275871582a21424789850689d709cc51c83130529072e46b886706f639420cec37b1431051e55484ea8287009c6dd807900ee028c0569056806f05dc01685e5006e0f743e440378da61d9401681770f7e17940e280370b5619bc338858f028e050c0138e11029f01e403e80ad1d6a319a0a3c02d0bca00dc2d5858f0ce219bc36981c51f6205dc3df8cc700ee009c087814f020205140a3855d0a2e371c4ea8dca829f043c01685e50b56163c66387bf033a03dc0e5814f0a2e06220a7c58f0cd219bc7cc8b8b0896122c76e8561130500de01681770f7e17940e283d9140e19bc33880370286342c5904143821e40ac0d281010a7a051c0a1841d0ac500de503858b02ee0f64369802d0bca3ec43df8037003602b405780b1123a0ecc32385611306145c05680b10ac23a6a01bca070ce219bc0bb83d9079e1b4c01685e5038a3ec4160827518da043c5568101028a051c0a183af0a2e15743968205204235a40e887151b8e33945db844913aa3ac443a8ab9029e348c6ac85f5006d053e0a78dc6955b19a433880f7155a06446b48bb78e2a371c2e18ce497173894706850c96c305141b24aad86ca0d8c12f894a940f00b44fcc5e50b591f3e0a68b6b0ce63d02396cd690e2a371c396856d0e961cac8558fff15591cb62a2872d06de284a3dfc3e103d51b4e0168f39002d05de01685e5038a05dc18787d9101e16c42d682db00f619c4334858f0b1a010c045869d1dbe393400a806f20da3b220bbc69d02ed089e2c5893c82ef00b42f2817716ce366c0e28fb1002e1d94113880916c1089e01685e502ee3ec40e28d9b16ce1b4c2c580170eca24dc013903f022e1efc07b80fd0f9e067c28f8227021a3d023e7ce490f9e24f6346826310b51f3e3e78bb681a3034404e47658f4a24f2369c02d0bca05dc7d880170da61e940e28d9b16ce24dc0138117140e39246b48da10eca27e47394b678b1e0f6c2d54a0797160c4c11346d382ee00b42f2819f023e3c647d886d3127a366c0e285ad0cde047c26a8e49080224dc5b38a07053a380e70181d896cf0c4c1858b669f6300b479cc5e51dfd) (ReplayFast.packedGroup 6 0x11cc7848401100237bc28a83ef16f6432c433867305ba39ec599861116752cce2a4847f16650b7633c82dd0e49432e3388602a18b02ec05e80b11d3a2aa41db50218226048c0134b7b9e12144428a8e31010a39ec81085490c1e2dea810cb930c1e2e527f4c68122d138ee3418e3a9f1f108487c4ee78cf6446a762c59f1f1d28963458a249c87036c721491b82e6246a032c17300c9366628890ca952f1a2c8104a5788e2295a075c1bb01d5066602a819883ef12ac86241b783ee06da06bc0d721c525367328a9683830704428479b8d1e3b12393c32f12991bce29a879a81a7034c66546c399ca2c2a018c7270d8600c2363c4ab1c923fa2002c6c70de600147734b8f80860ef422383e894b30e4c05380a9171e29640788c22983b14cc70641698cd605a260ccc19183a36628a6c6690ce245328c0c125228545fe0a281848f4f1e9c78446898d120fcc2c382510b79061e1ca81871d3921be24e886f228d45f6133823ca2f7047c0c74cbd997a1a4a8bcc5151c8d45de707844aa2eb07e40d95173880236ca6d6c5130a15307660e8daca2e3042c2644ea78ce60cb419781af1d4d45be1f283eb0086113a8b6ca1d14de0dbc5944bc1a2da2f043158bc2a2db189c3148bbea2d710841ec8450a2d3162431585b8980f301c141827d19fd3ab64078eff1d5a1f62814c425202612ec098804500823eba7c6c6090c060be43224c05808a30125bec4ad1012214c28785511bbe3b9486280f11f1a0ef45be85050b061bd47758a0b065a40a44cc503d8b1640f28b3c50901de40928b2c2b90479458e1908340a22b0d8c1b282fb2229458617d8272a2bf0e842a087cea2bb0c8c35f515b89663c9a8acd1390cde3cca48cceb70c11042608281091231152e23e854b1c5541662e390588cbf1a1c32f85bc8ccb39941c5c7930e1e1cfc332838a93bf015c4ef4d09835e06d40fd8536980f34241438c069dc33b841fe5157801e00840984c33815230ca0b1c1df02c5455601080250f4631b41f5515383aa01040e94a3d814602b411240f581ea28f2233c5550b06119c2854db987e636e473350a7824a407e80f84d49d3f0c948538e9ea2a33c442d741b181e206c242ec04110b9453e020809aa29b3b842004e6b8d16098c735909b029a311433986710a0e1424086847304020fe405f85f905e2018414949e78c3e186c4f34b439686187c4f54b41890611fc5a04fc98c120b642388fc897f3340c140827917f1154e2a98864a297009415d82c105f240228a4c59b2271419615882d89f2b049c7294db7895612bc49e4c9182920cb48324c4d8c621baa0cbc635032d31264688346987f0f7c26c4a258b2a0fe42e949318046004409749019262041c0848900926324c40828a2c925723fc4958105144923fe083810911fd0b3603e846f1f290b1e1668c4d187e0b1c6244b7f96fe2e5a5d7c545175d2fbe1968db697c32f84648816717dd2f860b7816517c1451e335867306c5428e1f985be9857309c61586951825307660c840d1839323e79490a30c052f7e5ef8c8ea00b179480251458956433a8a1c5111e6d1ede19687b6a01f043c7bc47b79e3e1edc8075141884a22ca3dbcc4b0f6d44fe1008562a27b0ac4304513b804e166c15c9139884a182289bc12d068d44d60138dd91cd144ce22584512263035c04c512f90ce1a5a6a5c6710cd20d82683c4470c0122a644f83a511510b361668d4b05963432166c2cd0592341a896c0431a1544ae31f864508e21822376c2f505b11abe37686aea22b08dc1364f7f80d23dfc88a4e338b8a157c71985e7078e16ba74ac5c70c89038e0718e94a25317fc85f40ff81fa03fc892512787320b0a892c5cd0ba219d2891cfef07d103de19880f706ae0e623fac32f0fea253274ac2f31d2944867ce82c2a23f02ec05384989cff0a3c2e58f7f07fd094e23b8642800b00141294e438516390c0344b7d88862df26cece7f0a19308e04581d89833308c60c840b1b39308e2038409184522b64568a0d06f62b8288ec61f11892a9e53483a5154d26c64d083a5136109c614e8270991f2fb40b38c8ea237161c2de511995e2249c0858a1ea22f2aa47a0415382a61a3c2834f779eee062288ac01107fd444e0a68516a223010409b510f808a04da886c03f00d1442e0d590229f4f18c47d34d039a060a1c6015109873a07e41cb5107842e160a78bc4a11e2e149a7b4c561029e02fa621c0fd035d25764ae824712e130c60de820e979b064c7b6416d9ed23ffa0b5c16d02d62f3260dc40b080e306a40bc4ab207920460958fa4810302043f447cb823a3e92040c7cb108620bc4108811054201f403b807b00f202046218c31082e064c40b47eb87ba13aa0e0c7b306f61fda09ac1c10fd626e2009c809002601dc00f801b0016007409885d70269053e058814e9f9b01f403d8fcca20b19b433885d2a207098c14d51018c2a183443990ef10f12f2675f8606978f0c6c16b4bc5978e44045e282c71791440616482cb17e943fe03b807b05a50836336820ca1fb0cb48594f4f80fa01ec3044c0589a20faa5f9c07b00f23d3a5e3cbc717e60b3460250fb84c60c3c2f182949d0f0f747438f30a1f3008c25c8bcb8a7a2f2c29b50f785a20bc41ce81f9017d43d687982ad202143ce01381ad1e1543c62c6802305620cd478082a5073a)) (q (ReplayFast.packedGroup 6 0x2bfc1b9896a84d70bf41354b518d1a2d4226bd02109ad2d4619283629683129c5724b3f8cea2cee25d84b9004d29a65348b1d06e625c2475c8eb120a0dcc4934b3983e6089259ac37314dd189e3138d9096670a1c8064af58b1a2b0e3768f8c9583443c2d74abfa27a11c478040e580c6087c0724abd965222f645e837b14392ade6eb82929563166c157860483d32ac40f181df03d232ea558cab103ba07946464ab1a0e6321a54ac2b105ad2a4e25d810095230a3c73f85cb004a3dfc054826c850b01ec1424a338a9a28ca547c5990b3640823f8ce2f0fe23c9a392c7251c092a361a88ca89517014401e90d686af0d5c8b0489b8966141a443c901110e042c44d4a89875e3a741144049988601240598f8f11a12a1e33686710ba92a062279001089529de04b8cc694eb29d45a4861f13e529d630e861b13b128de4f98613177128d630e861b137128c63278e92881f38a45d5840e945f11c43a34a09855e166c5c64a01855e08f24fbcee10bb91dde51b90ce8a87129c2a1877692c30cc4757492b855e166c11e490d8d02151434d45f38be61dfa481ca690c36297a472c4ab228614446cc902111bf0eec26948d5809206cc0fc8f2e919b2aa4013859b1f7523161ff908a913b130c1e786768ccb151433248999be2180a444cab7142520ce238842e82a7155c0a948018c1a184451047c78556181a39dc023002204da392cf131fd91bb631e80848a53064c25085291c4119960c986648dcb451c17d81688d6b02bc55486ec86031ad4486421181960c0437282108e0f389c88746ed8d1e3a0488b46cd815e0eca35ac3a51209030e06187c68c1724ac466810b113117de2558df709a517ce395880a8a5f14bc4818107020a28ba297c8d51112042c44e44f191fa22041bd8926897f2bac3158aec85bb3b942a882dc88e72c6c3078b2488ab1154470860f11c9115630a860d11bd105e14686d905a50ede462861511910e1e82b8ae085bb12cc7b38eeb0a0909ee3838340833713c47758f6681fb3d2458e40eb8cda19cc89040738ce219b43398f9d0db242fc2ea404981fa06d2018c67107de14542888e0f07fa20042398f0900620ca411a8239065e0ccc30580eb03362fac024827b00e62a4213dc5150a22383c1fe84731e1200c4194832f066619c440082390c1608d4075819b00922fac1f78be30efa1cd40f6836f147507b6253854d09c1066e338866d0802216c70783fd08e63c246f783ef033638c440781ed0cf21a4c3be8ddd04f62a1c54682dd14e909ee784827b074a2afc5608545157a2ac213dc69b0eca1a645bf86271cf507b633e804b0d262d043be87871bba1cd43a781ed0a923a6427383531a8507b655a8a768337383c1fe84731e1210041f7819b0cfa012c349877d1bba07b413d8a0106f215244b090630bc62a5213dc27b06de282213dcddd074a3a620f6ce7b15262b0c1d28e568337066c0f6860f151507b63078a3483372a0450d40eb8a22383c6f7880108020ff40558473006208e419786710cda08d442d8f09001e182c0f6851504f60e1c59386711002383c30583fd08e637bc18f83ef03362a3c07543878ce2182c7848ba70c1e2e7213dce31101e21d20f6c51517322ec43078bad1c62203c2f08b451766261c03484171ba2350468e827b184100c62888e0f100219c4301803080932a241b78a32806300c402b851107fa02c481085150091066e7848b85033638c43078b888093383c1fe8473017a02c44008def063e19cc1f78057009238c461f8e9d1552234416181ed164e2bfc54780eb162907b67c881ed0c1e2bda0f6c67d1b8e03ae253854309c21cdc39f86bf1baa17cc2fb8d5e8093383c1fe84731e1237bc18f83ef01d601240f683870cfa129c2a184e10e6e1cec39f86bf0f3237542f98fe6870f2b4c16ec545157907b61f7804b166a15140f3c47f1c55012e33e84a70a86012a024c19b094e150c0248b5112121a0c518419b97022ce443389f68093150c341804915c103ae70783fd08e63c241f780eb17622e144338b450d060122075caf507de19f4039c4a70a9a012e270873b0f0e1a4a024c4a70a5e20ca018c2dd0a220ff470784731e1202f420088011bde14540188b99010a3c245ca804b0092418c5cb4049972a177c0248e728097183c5c940498ce219b42ea865d1b7e17d46ae82c3057a3f041968f9b0dd900c62888e0f07fa11cc16e8b331ce6144470783fd08e63c2402b8def0162408416e840102be1c944598b330cf2115405d80bd0ce60fbc01884d9187e0f3c74e8027218a0b0c7c380e701f207b43c7869305d61e14391840f082212140248cc519ae322c03985f500960e945614049809201c435a86cd033603ac1c38c7081d703ac24d40319e1222cc8108673097e057c59d82c3167e3e1c5bd81e715522e945cd803103ca1e3a0f3cf0911662cfc59d8f8716f619cc25f815f076e079c0188b9b19ca23445d2c04309b1079e0f281dd03ce05e46764b3f98f631c459f8c769737316462d8b3f188d2dee6628cd719b22cfe2fa847f167d2cee193832d19c92cce7848b0a8e4b383c1fe84731e1220046f790cb0e4a2e9c5d484830c4e3722392ce0f07fa11cc7848def0ce60fbc33c8b331c6213641e78725174a183c5cd472589061c92599cf09168238aa16ec0570a220ff405890211c1e) (q (ReplayFast.packedGroup 6 0xe2a66bc515214d33162878eda90631284418489b8aa2226a65fc42d0c05316e04b81d496fb3d445be425584aa025c62d4cbb8436074c0db8188993705fc1a44c958c7618f405f4c8b9f3a0b02644c51f1ea5321e0928e5e990b30fc0134c7b860e31de18680be98e302a46ff4c6d815602ec1104c5b9ea6135425887a58f4a075a12acf5309aa136c25884af07d2095402187a484ab09541f44c598d522e6a5e7c097179d31260fe850c85470a641518294988f0b5416c80d5063530963378db693ef19bc33989f693d307e46424009801227a2142c009050914260048508967f002459f4b3b80122cea0a3c009028d135e00484d6951f002454742c780120b1a472c00911c9233600488cc9843002481046b580121ad2544c0091511307e0048ea6830f00240c34b2d80122cb248cc0091231306e0048c4897eb00248a84beb80124012166c00905992f9e004915481eb002407a4bb180123bda5d7c0091e492eae0048e6a974b0024828405b8012016a5d1c0091d3d065e00481969743002470a4b9d801244b2071c00901c52e6e00491349733002488b4b97801243da5cac00921e917e600485f8972700248794b8d80123c425c5c0091ed128fe0048a3e96e300248084b6f8012412a489c009122526de00489b680df00240374b598012342a554c0092159175e00485d69523002481f48d180122342384c0090e112a360048e82951700247fb4a3b80122aa2519c0091d39248e0048f0a90fb0024636477380121dca434c0091f111bde00486f6909b0024779421d80120872364c0090d910dfe004837e8d63002435840bf801202fa013c009004d21160048dd882af055c1b148419c1e1772050c0a10a7520f633e849f0d261dfc395915d0b4238a2296c097018e075c20a852c806f164c01b4831a2ba16847ff47f3812e075a2ddc3df0fe512360048f3303563c9c212848d1c5e12442dd8197056e181a416c0091e6606b479384250726246430386c9092220a6044844e8e270ac4389913c9047035418c480d901a0e4c799481d88ee3ad2406c4252272181c2c98e08900b3c9c866866f084a44e4857853a8fe700241f48f33035a44ea3f1c3bd07d11f8633a87db80123ada3d8cf950f611f0e1128f4a8f63002481a8f1f055a2cea3d2cfd303b11e761eb84d288df0e4c0d940fb8012025c16c83ed06120c447bc81d701f6122c35c841f08de10742e785fb1ca600d22e7c021055a3f4a06fc0df05da0c6a291c5891edd0eb609585cf1e0d074624f8c6280ab148c2174053813a074200acd35193d002642680150fe621a4029805506be0e8400488450f4a423c61b883c816b0a2469740b384fa2fd202bc16517cd0056768880506860d243398103109a384c00488450166005433f83750f6241bc61d81af10462e2c250860d0c2e20b44208f33103901461a7834d193500665468d3a801302d4059805700a601443f0883d0f3a201443487f31c2620341d683a5001232a45eb8c9f192a19342058ca2801321343f0883d0f3a21a43f9880506e61f6c1ba87b11c2620341d280b3016a0eb402b805500a200640048d3506a20fcc69d8bfd105217942048d391a6614441f5479d8f3a1f0a3f0c0b50166015402987e1100a0d7c61b83b28fc3213402a805106e61f6c2f182988f3b1a747ba88308e3f3f943378f268e3b0ae41ce4255808a0952330c2bb0c0906fe0df8c251ab236ba312ccbf06a232222e8cbc11b2d173e33984d485f3180c30482f9216d173617b80ea8b8722cc20a8dd4837f06fc60d8c1e8b77122c2488f6887f70f747fd42d39b2e360c2fa8d54858f2d6451f40ff8a26441a07dc07910f901ae4918a33147500c61dd803f00a200c407f80fb04c6099c034806b0146051401340fb952200fc1dd803101fe189416388b107fa05cc0bd80bb01f61352163ce43006203fc1dd803f152201441fd84f5058e170c7448237814e1e0a07fc03f07763f641ff850109f202f40558e89029a08dc1394031807e0eec54880510b76390c07f80311fb20ffc6e080b1017a09cc8aa8511228605f4233869e806303fc2dd8e43007e0eec54880510c4a0b1c05880ab00d209746ec91251bb2408401884d4858f0eec31285d107fa12ac28885c3024a044c11b802700f601dc16982c70fc21fbc1b787e281ff16ec721803f07762a44028806b1be63a2475c80a3015638641ff83fd0b9a097454585c31c3a03fa2e1cf370c4903fe1dd83ff07fa009c25b85cd0b9e386407f85c30c0a28fc16d8de681ff03fc29c46259fde0faa2e1c3bb07fe1e7489145bb807e2e347448051007e2e34034825b0776098c7e7833100363f6414581470b0a12dc5488dc107fe3c4c80e83cf07de093c02c8b6b1e4206042898ebd1dbe040477f8fbf032216ec2e184110e3e1c8c39587850c4a18345b746259ffe2e8c26186610d25170e5b88ba1175e109a2ddc5bb0b8619ec20885bd0e321c722e1cbb316f2170c5d445bb9726104438f871d0e561c642dd85bd0c4a19842618b76972719ec7338de30b792e361dd803f00a2028c0558aa907fe0ff413385cd028d2e266d28db3080e370a565cf6b0b0504fe6ed839880e301c456540ed81da032e065813e9703064c6704b7f815a2fcc1d945098d1e14247f68673028d2dee57f854d161527a66ec84d8828f27a40a3496b94c6) (ReplayFast.packedGroup 6 0xcac19481030242009c26483d91fbd40fe349877f0e560d24081860f207d2fae5f5867113f143de44f8c3b048d43d614d8e530206404e08884c9079e3fe272bccc11cae0d1c78c83e311a1227e33f836f06d61a4c3bf87850e561d5c3078f0b113e11a4476901306d617940e287f7048e2d9c3088c2107f60e1a879c333055a438e1ce9109036136de1878db69f6f0ef429b495f843607640488f7922f214547db84da913f0dac5088e2908d20f3c0f59012868b34bc1a246db87b239c2123c247113e091c36d837d12bd091e36d8246a1af176c2d850cb8a42409283bc3ed01be3cf249fc93f05b141ae30989529c1b0f6c46848af9c1a00d2084d077021222ba7c3c3f30b792576308895491773a1c7988129022e2e32445cfe316b21ae2188c0a9062203ac16a424786e6222a121c24712ba090c4c746db8db622ec5364ced88d241aa45dc6db1176281e30989a091771b6c45d860d14dd22ee36d86f9140e3df483a46db91761b6c86b89018c2618344e446db9202432c37c867f21ae1b6a480d0cb0df2234e6608f871cad221e443890111a51b6e349877f0e561b6c6768fdca1bb184456f50d7a196179442a86f8911f223c1bd898ea197183c7924f658d1612ac2878f649efb179472049ab861e41aa1cfccc113550bbe177827282b7449c1cf405382b63df482d80a703e2014a862c845055a3f52835c2d505b6375c8355013942228642918a1c9d5f3cc43f58eaf1d0d3f261f9804a9caf353c7fc85af0ce244da487c90f161934be339901297cf162c72b4b338a2a34ba3d8cc670f6117de28785f683db1a0c0f64709803a2f9a2e6c709205d11be0fc846e81ff155c07f402f805e2cca1c7c38f0b9939a62578e689e0b3f243024ba58d1e2e9260fc331183d38ce23a8e32972f01dc5cb4be7801e2f9a5c9cf0517253fe66608bf4972b3c145ca4b719e0a2dc2291c6870a453c460228ec099db0f3c66184c894e717847fc470990221c22503ca071da219e45398e1308d21a4c239877d1bba18546764b2b84c20c1c1494a738bc63c42460c08f21b904f61ea83d314e6230409e8b2a882f010401e84170525335e345867119ae2342861c2db214e0b62856cf3d07da429e18382c2a1330c1c14a508b843a074a839c0111d81418e1ea83d31181281e23489b6899f19d437d84cf140d4146553861d1361412e2a08e7296ff02bc5bf4cd787f2177253eccd714f9410e1fc8f88a0270ca46858c3f11a122ee1ba88ba96832d045714ced954e33b2467c623119d097612e90128a5b0f3c29644df82ee094c26f503f95ee3dcc57450358aa23e52810c15920b612c426a4b35966a25da80ec8d10685404e156823c9f833f04422501182163dca806c18f01de06327e0c2ad1f8140162358642a0030ebc11182029ff702447cd4ff783563fb429d867318953fb60d5853c85370484729427184e20a6a535ca6b06de28627ebc1ad15cd31ce0d68c72827304e41a24fc184ba3f527cac9d1096640ac26f4f898ce60cac812412786860d2409388d096c70dd448249b79c022d8c58c496386e6258a4bdc61312f526ae4db85ad0ce226aa44bc30f03d6225c16d4e41861e39043ec4f8786923dfe1a18f7587b60ca46854f6f8a2212ac3ce8f6b9842450a7b4c1fb0ac53d964298d4307f2459a792c375116d3c7e18782db1d720a72788ce130fb201cc1a14f0b86de285a2eacbb10ba93c1e01d81d89e030c34031829c99b73e8c66d4ef7a0e204c2400c80114352ef62c58fd70776216a5a6c67122292d2e5a58bbd0c222d326d6c14d1b593bce25b8714996b0f6c65a4ac5a2f22b12770cadf0c3e272275ecb3b0a6d2d2e306861716951abe4228c5c849b1abc1264eaf8b1e16446854cdb84da0bbc16a498b92b2184c4c54baf87b22eba65ac58b07c63762488cf81122129065208a0e9517342c5454c5d98422472613c1970cb928a62c68a28912f035c7574107820e225a015cc5d184e32d40158cda9d6f1d741af4cf598ba336c0de8cf48ebb3e8c3ae8604920f0af417689069d5f332c06a90429d4f05241d5835e9d3f3b641af4e9da0e2062a38ac68f0e2922e61bd88b888bf06240c5806308bd250e4a180349cf719c473d4e83807e062a73dc6691cf53a060138b8d213121f62d883d910f939fe4ea8b0e96730c4c59c4e7b86ca0d8c0e28ece9cd712442294e5f96ce0f741fd85ab0b22308272bc58f0e491246248848b017d38c605580bb044906760ce88b89c5f0c3c8034ca1840a328270eca49150138567ce82d49bff12ac28649d18966274211dc23b0c0d37d60c4818d007a37d26fbc4ad202537ce42286748ba730b42e94df191ae0dec0354a49814e29226f1c4ad0ce9376e6aa80269bb321142fc4dc996421e4a6dfc17906c936de15682d49b670ea41d580be9a1704b46854daf9abe360e26a84d307ae30826afc4af108a30841ef84da8b2b165c2ca4d5d8ac607ec29e45958cde165461084d49ab3113c29b80891675055e19681570731350e0fb8d429aab430c26a4d4387d23b6a6a0c30f0529316608f8c589a6b046c51d4d2f843645ea68ec0f1036930e62a88c389a1704640134b6186622d82549c1a515252e8e59d8ba299db3d9458c4cd9828a009a13dc49f021609ec2624baf9476051a25ac4b5175d24be1fc892e87170e943b285450326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc7698999017a08ea440c7fb1101138e2f18e230b2622cc31884e2914b238c79288a4921f349c30148d78b320f3454584290929232601189508a3302e40538318837f2d8c493413d84460d241a18e1301e619cc336867106520ebc0df8ec1155600f409e82f90a42146482d8e0f17be22a4461cd75182610246be45199d8200f48658dbd1a024174711413d837e2aac33b83491d8200f470983af0446230c82d851917be22a46ba8ceb194a243c4649029027923262ae88d71b19230e0df83491d8200f47098343065219c4336867301e6291c0538155119240a470983af0446230a523c3af0446291c8148df911873a5445484930a42230c6c24e958a422f7a6ffc31921c137e67e38ecd1ecd291e3308155119314845424661817202ec15d83190c0a0a7474a8292837f0d0c1a481bf1eea19da0dfc343069203cc70983291a163ea40da812d0ce219b4339869f05f210a421181bf20b615748008b2d0cc202a431a8e970c0a379c1494661813e0aec28f906a837f0d0c33986710cda384c17c8df9065223241d7834901e6088c33080a7148e3a5c0df88a9151519860aa85611bfd06fe1a183290ce619c43368e1305f223241a480f31d2e125402b81bf02aa192c05c8660a0d730f44dc861b138532a6654816519dd370e2f38dc305453f46473861111953ea62168df69d1319c45a388d097533e3c0a78026959f0aec7d04951885a2f2a294cb79153625445d48529159d31263368673040231225d6c5991f2238443224b47884618225a2cb450c362eb24f8cfa90a71275e4eb86190c2e18544e949d793ae27c430f8b4693af186c30e89d69777186430e8bba978727ec3098bc2925f3a2401e834884a70bcc31f8253125d356e6ad8be89e571bd46ce405797b2015a6a1c50f198a0eec6a14acd95323f445664d01853a172c1494bf797ee0a1c1408d009c331e0c2864dbd8a423b040088f1307fe28e683585068a07140c28641bf837e28e43774bff87ca06fa5fbcbf704f22ffa281c1750a05260e37a898302a9356e79583ea8f4f13b43d34a2b9456008c21a45f59b7a17d46ad4a3989a228e26bdcd85081a35d26b7c3bb1c312a2e6b78a8b081210346bd4d6f9ae630342058d6e896b248425a8026a1ef1d1c7c650f58b26205a83ac5eb0b5941ae05d8782868b204409583449b870bbc14e4c2990fe2f8a607c3d513452fa66d28dc3081a30a201bc631006d2a2e60784071821237667b8165196d2326682807d077a2a2a461c8c911ba12044614bdd9c1e3e4c7944bdb85ea4164749405797d2015c0b28bdd17b5232623f84831191404e148828b0419228e03e842320392286450854d11453fe633b8b5905493eee5ac8608995f37445a98b79195e2eca52bca57084643aa7d0d12b0c093e46302860700fa1f6a77bce17069130260228ef6980301141f540b5816a09f41408c08816b02d46004c9999320d441a68ca49933326469c4f859f260f327add14d1fb216aa566c94f16ee2b342948ba69e570eec37745f58bea3732788cec10691278e71489e29e170f647ee4cfd869204847098ee905b60b5404d80a9224132ce1448287050233f25ecc16719662f6202bc05717b132ce206840919653b0e5c8854d17513a5e744812d06910d161eb83449caf34bc1a14c838926306263ac67107991c6638c8728980b11fc5a94beb8c823ba443a4bc7808a30140118130960f3f742688e5695973f74555cf11069129b63478513029a226a503cb8d14763eea4e3cfa11eb62b2a4afcd6515b5227e08f895e910b0cb47c78a3a90873e145d885f8907b19ec33e8af8874719f487b42478746091c53648318fd63a1c798811302462e32123c247106220f44218ee90746281a421c3a320e920f61d1883d0c2618348b68fdf134120f630787fc90630e8c3088a5e8cff1d3c55a43a38cfe0e8c442889f048e210c4e38619164a2fac63a43a3848e0e8c44f8ee90cfd1a6e03d8077014602bc5e3467f910a227c33f82471632320c5558c3b15da20f43498afb0efe1df43878ddd10622c1c25983a51d2e0644795869a90631cac4184c839c26227a1d1c3a31d86221456e867f048e227c8928aed0d261dfc3958c8321ea0d1c33883290b5e185c5928311199617ea1d1c88507453b0e123906f113f22147c8487f893e21fa296c80b1ffe040c2964885910a2404442889f048e3b0c1b9861321f241aa442c247110a3b0c44f8ee99982306c09081111ff20f6480e4c1b868e306c33884ee9907040c0909012983733041a38c1b0ce2413209ccee90271227e123889f110a3b0c83791810cfe091c64186930c1e1dfc41d872b0692384c0818121101640747c78b0296fb2df46624ec39d8618348b64c238432308a76dc5111db53b0e785836f1d853c2e7858fdf86d611a47be4a4f86e6259a442ca4f048e221489691250cfe1a4c7ef877ea26b2b447ff8ad4a25b18441c350db99821bdc86d80bea24f00b434f5125824a395a891c3430ce20cac19485af07b20f84013489788d2179444b511b8eea3b5c16d50f38bca3fec1b650b3823e42cc8798c20a22f028c0578318a19f1fac1ee90cf1f2e357a87bc5891b7140fe5b386ae96832bcc5a04f0b8c1e3c2a44fc67f048e227c1b990f7207e1a4c3bf8fdf20d6184c48090f98fd22faa7efc72b19823f741a18349079e) (ReplayFast.packedGroup 6 0x9fe7868acc82c7058c4ee424d802606fc1a483430ce619b433883290a2e00bc4fc8a7500af06040908111075e091c48784e303e23d3c4cc8b59203a140c2168e1b20a2235a017c1bf0a2e004c1a4817f03020d0c19486710cda19cc0908111075e0ce413a82211f5609fc2cf820917860b040178ba908d23c2c02b8fcf0a0500be249809f1ba233a46888c531aa2304401780330596093213fc013037e0d240888121068619cc3368671065208847d583af04fe07c4320427f8a2e0d240bf818106860ca409083e509262a2c276827f07f2340488b8b6e84ff124c2f38d931689088612381f113ae082633b8b5905f107c645182f8837f30ec009413191ce22ac4748f7b112504b630e911c81a7082458a405780ae158470d80bd1bfd015e05c80a71bfd00a63378f4f1089004e014892f00be3c4400980291dee24bc06e80570b0602ac02f80a701460d241a18e131a9e19cc3368d2711a2134c3ce89df037e40942b24057805224bc02f8f111c2600a44978eb901b60b6c1a180130d3a0d24014892f015219cc7f98eb90cda42dc02f832b0652029c09c80130a1e22c477b827509a2015c7fc8a73048e3e041398fab1782355c6788cab199e34f40b2877880af134470589d68053384c01480ad01460884036805717be1eca02bc029003e02c4005801b075e02b405182210a3204c4009850f07fa1344036807d00ee117402b8451092d00a61d7801301a604b4014834306922ab4565867306563b045559073008207c413f87bd17ae35d46098409114a35f483183b71bdd09fe4548bdf06ea160422941f19d8201048398aab075e3f1c09e905b0f063b346ef80a70176160c24b82d908a2331c2ff81f1119622020f8c3af11520c0467a8c2b0d2a05bc67c4029869204b406983af00522aac0f58a730cee091c31f8fab17823642014c0d320e6300400981f10b02004c34e802882c7184c5bb4029875e04b406987a717be22a40f891570026159c4eb848f1d820034014804104ea35d46758ca51826058c20487fb1afa09fc0d743b78aee141422841f181a641cc0968be9183207c4636813d20821b146198dfd0f5107c609680d3075e004c34e87a717be1332096c0d3002604b42bf834915562b2c55680131d8201041d7857b08a607c41ba8b63076e185c30d88e086eb2a9c30a861b14f60e9455941f18a3a0ebc27a8a8b11523eac1ba8902825b004c2bf812c827b07c44c1412d8692034c56580d3178e034c009812d027a004c2bd805708a6112c3cf8d01133104f68ab83430f0619c434e80a70cc20f2a096c0130d3a275a069c013027a0d0c1a4869d0ce619b4194812d1a160fa469384d30f3a277c8b39021087631b406982db1d8e1bbc14683af0f762a9c64c861b0c2a29ea21dc013027a1a741f48349068619cc336812d09a6277c8b3902117be349c1948d0b0f3a0cac5ac867108aa091c21d445591520ebc30187bb01ae3aec07182da87d304f41a4812d06860ca4009869d160e370c2bf869d0692143c82d8b07075e0fa41238fab16c611521f4cb2b0692143c82d84d106860ca4685832b0ce60ebc46481b50af615cc02b82031a020fdc63b413d827a407c09e812d1bda134c3d68f7f07d21e441e083bd0f5e30cc37a82bb0c12091c1d78fd11f561ef6652816718251eee6c28c13081635f23d7c013027a37b4269812d0f5a3dfc1f483bd07821e443d7902117be1a7445483af0f761ef430486ed05751ef61238fd08f5f046409e8013075e33143d68f650f5e2f7c454869d0f77179c6c747af8f063b342c1869d1d751eb61eb8e56827b04f41a447a9875e0a7414985e71bce172c54588a913622f645e2413d80261a7409e445d8d3a004a09ec4d1025a04645fa8343079604b44a889d68027088c09e80a317e62dfc4978519002601b405880ad044615843d48b6317c2117440988148f531eb43de87af0f520e2c3dd451980da01dc03c816b115206543d444cd91522f5a0dfc0c51bed066e3369042827b2f94709819b027a13341a48519048e06fc1d782231f56232e609816f19d51e9e8ab834320b61e0c3368f89014e09fa28cc03d1d8113360cd852084ff02e428c8d011bfd066e7098349033604f41238223023209fc7488e7702aa2f7c45f427f8d3e133413f8d7a899b04b40cd813d06861334339866d11a2349c49780db19161e7483544cd82320ebc1238223099a3eac5ef8ecd1d622c52399c0dd125d133612381bf9126184c473419b875e1a7c09e824704460d241a18d4f025a1334268866d065223440f58c8b0a3e066c4978eb901ba02a4053845302aa04e47d58c6504e606fc21dc8e30c1e239a0dfc247119606fc1e187a70876253c48a893b121623ec399892888772b8421d8c50837f06fc64f840718a331446274c9f99ce059464f4c658bc632a445f48cb99460594674419b868619b41a484d103d60ca433884cd025a35ec0cd879f01320a7414980a918c9066e28f83af048e088c2298fab03362d8c465861b11c535ee32a865b0539349e3398f7509a528ae66b828f1449066e0cd84f514560f32646c0a904e504f609e8be5948e2ab434f4bd79af6304a5b1cb6302de05945eb4b63991a059c5f24aad9356178c5564a47925e3ae406d82da87eb459c1e183f507f23e324a8c32711a2452c7444057875e2a2c02b88a88477)) (q (ReplayFast.packedGroup 6 0x358421e82c913b1085e459890f041f41bc4d5417d802600e41dd902f078a04e41d7817d048e18fc7d583f900bf017c165417d80720eec33b801320de05f20ffc66d05f105f60be8039004a3e2c00882a282fb00e42e285e6827301f41e181268073004c01c81390d3e192c328844f08960d14837817c83d3347c126417d9d721484377417589d6031c09381638b3205068a58b468273004c8378013007201f40938423048e0ef48178fab0d3e0ebc2908d751afa101c32586511b11017e29b853d08ee3da202ec0a901561912029c63f0fb617f40578bac8073004c837803906860ca434f87d9207626aa01cc01300a60ebc01c805d00bd04562cc890e80bf0eb401683e502861ccc5c4405d875a19342f283e5183224bc1a483430152029c05581150ce619b485b815500b900e601c805e82230bcc18c405f8026014c1d6849317121bbc1f2892f1dfe3e0201cc01300a60eb401c8493022224bc1a48343014602a402f8f81022a19cc3388329024e0aec7dd83cc82230ebc60c87bb07ca389c68285a907ce1e8c1df8fab048e0d0c336820880a7004c69b85208073004c8378039002601f4093802522521f641de902f0a42291c64140398686004c03e8127002219b401c8f8900a6009408883bd08e20ebc02ec05d0926125432680dd028504462ff82c080bb30645c48eb905220a3c64c8c3d134100e6009807d024e0ef4817851b0cda004c03e8127077a40bc1e48023219500be53183a515410056031821f0319004e7098013087e00bc1a183490ce619b43388c3b020600e42d689f908d233047ee8ee9019e40741e783bd0776375c09c8f291f1a044423580ab017611dc68e914f0a060b6c3708291028203b41d7805d002a1324398878717c62da4761401582c6189400a8c970a4a2d7c1f98b5482c729f42a68a7e8283145c3e14139887e3ba40678343065219b433990a719f904460888f2881db41f47d540759fe21a4a02ecc151afe102c6c34057982e35e42068d8a80730ebc02b869d00ba091c7d5803900932f0431f85e71b2d00e6009802f1876015c1a180390d3a10fc660901d1f1e017412381411f5601242b3834906560ca4338866d075e04e40b1807502fa05cc0ba82d50db233246758ca51ac6326407641758522390c54340758d3a2cac16182d505b205d40f48a8d0b0206340a5807483d3356c225828d0ede17720bace2516b23b2454541639f1e091c0a08fab0ce642fc16a825300e904e67c782470282144c09c414195922ee209cc2471f5601d202ec013087e00bc02b83430072330480e869d065219c41a488a3201201742f38f8d03e211dc244818102fa160a02ec013005e30ec1a4810300ae0d0c01c843f1982407413f90090ce22d1c45180491182017464a40758c2a3b0c150405d875e0d241a18139042e076c21f8cc1203a19c4339805d02e6080c2bb844f05a2363c2d983af0b8e344c6c28d8119d634e46b1845700ea08b202ec21702be09d40c681ff220e017416884491a020f3202ec2c5075e31543fd805d182504e610b857302ea080a01cc0570d3a00e2042c6150c362d4a01cc02f0692040c0098c3b075e0f9413f8039048e06fc04285e7178218fc6d5408586860ca41a4843f02be0ce42d981411a1e0b1413a830721d20b0c6278d4d006608bc12586e70dd239e435582e3018634cc7218c0c8073004c0178c3b0692040c13f83e500ae159c1a18329075e10fc660901d02c6347401c8141020609fc1f286710ce60ebc1868139010a0f0c2149013092e2a2a09cd0e9061a033c68e810304fe0f942b382c5075e057c52b8c95079a076c10b8e331bc20a640c0813880730b140af85e71e0207c468a8ccd1aee453c0be81730072315c67781e91861050616d8ef110ba340454541399aea315468987fb19d600e410740cfa1d60b5202bc02f0692040c0098c3b06860ca43368673075e10fc09c80571a3a1a7c18787d904fe033c12386d905860b2c14980b9030205cc54240cf8fb20c3c21f8cc1203a23041a1832906920ebc0af88a320120aac459819704e639041498655030205f40b982030aba13746b18d851b0233ac69c8c99194a033c16f807508ae0502167c5e70ba10b2e28b855d10ce3632150c6150a5109fe5538fab153e08861ea8b87099106fe11082a116d904e6017869f061e1f643ad82db0bc63bc455b41119f1a02ec23b81390a7d00be017869d002610fc08881bf048e09fc785901d10f2184c3f7427f802604440df83ca8223004c21f89d706920d0c08886730cda19c41948209048e2faa126c247146d058e0b1901c83e30a741778298837f0d241a181210ce619b433881f082c7008c216809f96762f2a02bcba91f1e006c5b7402f805e0d0c19486710cda19cc0098349024204440df83af00ae27e404f8fab049a058c1658ba904fd0b2e1f28d7505430f441ea8b48849b04840f88a7484430f4c1ea8b30813f27e41d78247121e07c45ac809f20a2344c62a8d75059e11042d289d280af00bc1a183290ce219b433980130692048408881bf075e08847d5805704122f0c160824d175211a47858acd178218fc5b78d570fde0a8440c405780ae1902126c4931ba2361202bcfab075e07c41f28493195e3612017c343065219c4336867300260d240908111037e145c01789f900ae3eac1268ba903e2) (ReplayFast.packedGroup 6 0x41d215ec2bd13b2185c4fd43ad8c32185c4aa4375951a113a1a2c2b121c50c66431900a860319c482688d085df252c76c81d4845b19a4335822d04750b8e5ad83f316e50b4e56780bd21ed0b3e12d825f159d0b2e337859918690a2e1458c3c85930abc06742bd8c3e18645a942a3a1da010483242a1998e01048988099089602ac477427f8df61b3a0ffc58d21de049c1a183bd077e07fa125c00b049509ce1f98ee684c3192c8044253a2ea0d7a126c1970c09092e00f83eb09d505063ed8141004d08ee4a5835b0a71072e0e58f4e846f009c216891884633e4403d87db197e009a117c35b1e8108b617f82f70c0906e640481b880073b4400142178b0e16e2107c4771f1908362109132839719bc0e541f18c3a26b20f4c623201107760ee86190c3a2c6a0eec9c90c2a270a062c0c521a9073e4f38b3c839b26647848f1309f63d720dcc7db1bc5034e45f80d3124d066e596865c82fb02e415e910882df163411e8ff882cf155487b4165834a1f6a0acc5410c461c7a0aac59704b904f61cb9109076904c64cc878b0c0504b65dd89fb0c2a27ca08ac5e506d903b64cc823b004a045201cc59b007101ce1f18e0c80cf3bac4f8405f9d1a3872014c02909b1015e3e9845080a7091c31f8fab059d00e63ed805300f63e42009c0bd01563e8418c82330525000e01c869d1c26004c01c8003024e3eb40518073048e017c497806d0c7e0ebc7d58bc10f8232ac0b38c1680070044012805f00e618fc0098247075e00e42b38fab17820b3c2e6906f06920d0c03386730cda000c1d782471f56015c28e8d908007345c1a4906f037233b452390c3051a305c0e681cf1a7a333c67881dd02de000a02bc2471f560ebc01282c1026236440768cf11e56385c2be83bb00ad03b60b2816f1956305c75c80ec80e701cc1a140ed9f8e04f40ea4073802641bc1a48103002634dc195807300be19c47a7812700220ca43368673075e04b433b82090a3a2f741e783bd0c063e34523846b01da1eea096c01300be19c47a7812700220ca4033805f0bcd01ce009906f0692004c01c86730cda08b402f86711e9e049c008832b0652019c2f386771e160eec87b83f50ae61c42033c1f105463234497405f9c260d0c009906f00be004c03381270eda02c405782470c8601ca033c3490022007c195806702b2017c01c8013025605541fb851d0546098410e812c82ab11a402f9105041a0bf40aa8013200a3e04194892f02563e0414e8111215a2ffa0aac05f220a083417e80130256004400f832b00ce0ca433880390c7608740aa412d875e2374096415582b214740aa8bdf148e24bc06e8de71f762e220aac3af025b22a46c7405f8ce6019c00985e120de04b4093800b014602bc0588811039624bc1fe851d07d6306424b87ed14ee091c321805e825b0cac338866d075e019c0098159025a0eec2e585c5205e147464c90e7075e091c7d58a990c4e2a6a096c3490656019c0ac85e10ce219b41d78013020604ac28e812d0bba0a3c0aa82471f561ef4452861511d1055680483e503d204e422284651d763acc2168d48825b019c009812b0a3a0cac0ac83af0b8e326409682471f023eac453892f0f7904b62e380130256004400f85e106560ca4338867300ce16cc01c82750c7618f410e812d0aa610b405f81391f760f9446082ba825b17bc1d7832b02b204ac28e8c990206004400f8329025a254421186b9148e15dc5ef88a911423632096c3af0a3a0f9409c827f225233ac69c8d53194a08c40b2812c80cf384c1a1868b0072004c339822d041e004c01c868b0ce608b40aa832900ce049c10b80a3125e0a647c58fcd048e01ca033c01300721a2c339822d02aa0cac51283f903362a5c17e84df02fa3bfc033417d8022007c4a884230af61ae2033c01103360fe4339868b1caa15ec5ff857300ce291c0be82370a1908b60e58ee50aa2049c1e187631f29055601c8013041e05542f08013045a049c7e6824710f2183c439422d82aa00e42f080131caa0ca4339868b003e00441fc819b14560d241169009215a40241238640845b040c1f281e90ae23aec70c41e9875e07a20aac5e10ce61a2c01c80130b8a085c0aa90350aa21d8a0aac155041f04742898cba82ab004400f832b0ce61a2c72a9025041e05542b9850c82ab0cac3398fc7027a05540ea80b902ee025c85b8e88842f0ca43398127001601dc0368d9d0bad083e1f28673075e1a2c00f813908e210cc31e821d0af615cc2868fc703aa422c75c810303d309fc54540399c2600e20dfc1a7097210b429e409d817a3c8a039c07d00f60ebc43c8fab05a5017e03d83af10f21fbc40c887b1f563dea01cc013037e027434f80390026017c0f483430fb201cc72041e980261a7c0168039013a017c0ba417d8076380a02fc59900be180c1a18e410786441204ec69f0072004c2f2809d00be05d612381e880bf00440118025201204547c8842d00bd02762f1820e80bf0aec05480b9013a017a09cc67318e9017e1d887a5214a075201cc013007204e402f817d024e0eec0ba82170ca2112a10bc3bb1222112a02fc01300be06fe093817d8f963c0a02fc013007204e401283bb078e40bc0be8217004a42fc3ec82471f56009485f83c50776004423a83af005a06fc6b88d4d00be0fe47e586471d0a02741798d73189e))) (q (q (ReplayFast.packedGroup 6 0x15462b986170c1a2b721bdc32d1696399c3be8ddd06f63cbc1d085510ae74374592437b90020dec55d455f816e225c7e2889488af19dc1e7855f08ae15c684e883d0d261dfc39585659c52133a22bc55f0cee0f3c0708529078a01cc514869f08ae06d452086790d261a9c222455f8cee0f3c07085290b1a43bc1e28073016e3ce444a81311446151e3ae8fc5213604346248f15049914a624a8676899f2bf430b8ad288d72bec3088ad288bb43dc63685550b0611ac44c44579dca377c25989990f3606ba1c6ccdb0d1e154c6a581fd071a3aa416a444589923ffc47f860b110510f666585ae838f16bc0218146836b163433b814d0d1e144c44d8f05055604c46d690c906b6451a070c1b501c201cc45689470c22187c0e34357898613143f2810b07a2245a0dac0e10a8e01cc070843d036a02dc22b81150bca07ac01f829906ae01cc3838457022a179401f836d1672061221ec0e10d3a151a0dac0e10a8e06d4070807303d6115a0dac0e10a8e10f40398707078a06d408a85e513f20db401f8c2d0626063c0a48224836b0f3c0398a23087a389c3d183c50d1e1114886803f014e02ac1f38edf16b2157c1df832d1e8e3ad460f81b4888b10f43d180730e0e0f140c7909b18e209b221ece270f4601cc38383cf078a1a7421e814d0a26451c2794167829a144c0c540e180e6038433b83cf02ce2f8c3bf872b088a0f320b3c07301c23ce444a40e182ce038433b83cf0b1a3bfc1e2807302621e8c22e8f39087a1a3c0a684cf0ce60cb47a2907b1c123a4a267c14d0d1e36547dc828d051e43dc71884ce88bb1634877875d14461a3c0a68d950ce60cb47a2907b021a1b2474942d386f2263a0b3c58d0cee3bfc1e2807302ce0f3c2f58573065a15920b3c677079e16340398f39016e1d74511909b078904fe7dc81671b59038633b83cf00e604fc29482d301c23ce421e813f0a520b4c0708f39078a0cb433b858d079e1a3c33a849d17c61dfc395845c81c301cc07045298cee1e8c2c68e350d3a18243568e9285a719dc0398707079e3bfc1e285291e7210f46228513051e430209fc58d0cee01cc2b888951e7204fc71387a3079e2b3c16980b9035e377c21e413f80e60f142b888951e7219dc2c683cf087a0cb43478fb90cea43dc05d813e8ae319dc039858d079e3bfc1e285710d3a17ac2b9c2cf213610f22b8c3c5065a19dc03983cf0a523ce42b2cf2f087b19e4349877f0e5610f2294ceff0d3a17aa1bdc80106f614a22a9c66f169915467228b4a8a53183430b88c68a4b0f8c1ed8a068a373f6430084788a3312ac7908d991e2614161ed84d289db17ac2764503801a04a43d244638b5e16c42318d4a831f063c889818489f30ab46ec44b58bc21c021b4c32f22f90afe25a80270ce60fe428642398d1a39f404182c1057e37a46458239017a1fd41b484f913ed13ee36c85ad038a0e346a54457928e0de422b44f590a607dc255850f12621c5409744cf830a0a4c1aa84ce86db0a741b6803f0b6113ce0a6818b219200fc5c144ed9cf616b2271c14d0a262f9a26fceeb2229137634784f31e810eb626683790759111622288870991110630b8440860b00b418244cd899a267430f8a2089a30f3c6e944cd8c2e18644c8445788ae25744ab44578c3e25ea222c3cd0c2e186447a9171132110f61e68457087738a421e430580e60dac12384691e7219dc1e283dd08760f3c2c68073088a02862128fe5227a3e3423b80bb01410b861588f0481870c14061421185c2084225ec2af15620a9431d842e878b01cc1b5824700e63ce41e24495a1da010c832443b848e3bfc039843b0bc20daa21dc2471dfe10ec2f2807302c111d688680d9031110f621e8b368877091c33b83cf0b1a01cc21d844508ea01762128fe51f1a01742358a8088eb01cc1e2445d89860f3222bc619099238a447b845582162652222ca6b11da1b0c7fe8e6688830f3430c8e29139d10f61e6861f13c510ee03982470b1a3cc41e2d16d0c2e415a1decfa304ca311a180c58308f2087203ac2af0de101ce03a8cc1068619c42d7807307b20c02039c343064a01d466086710b5e01cc12383cf064e0d2408189451e52188c848432b819e453c05482c283ff1b440ec40759c263b4403a8677048d01d6768807503fe091a194c26722fa1b74360820982923c5203aced11c260ca410482470cee0f3c0b183011d5e000c21983470cf2040c03a4329a1de091a104c43d0412000c194832b06e6297c30f89a08657091c46d8e750f1e188c2a08e930cee02dc1de843b1c4e02e425981af0a710ca600182092302211a104c3c514ea0f141a1832b065219c43368673075e3eac0018a55057a16b42d7820917b600fc2208c0720ba28c2220c97f0c3e256a1e2c3c5087b000c21e40379c1e00da21eca3514d10f161a183c50006091c33b83cf12d624d421943c5878a091a21dce931e520aec05e874687970f2c4d98617136910ce4b4837314c110a61578f048287050c3268c18881b19f465e4409971a2cfa203c01b003e12f21fbc5111e7d0fd62c990e687d3211c84a43cd879a2cbc30f89da879b186430b89cc8797187c30c8ab287930bd486f426f8006434413743c794c6393452e43c5a1de01cc33b43c384de2f6c0e243ad875a256430f897c877b02dc15d43b7908a24721dac91d0cde) (ReplayFast.packedGroup 6 0x4c0028a17123e2ba408587fd06f225c41038617163643ec1e88b1709d21322103c013000a187c4e140c5865624fa002c3cb0442186c06288ad02be1f9c13a8917103e206c56b8ad30a962f8c33e85490f0a1df4737878f1ce6126c715860f0eae1cd417581e1040e082c35d87690c5e0fcc32f800509cd088630d83bd044222b428888210fce2eac13b42218c36245c5688a0d02160882062c61b115a10d428a842b0fce0ef40098a0d15a619f4349877d0c1e185451a8add15be38bc54e80c521f60c841da8f7115b510d6215842f8c362b441d38ad28857186c45683bd00260efc30d83bd115a29b448b8ad1141a2b5408583e78be62f8a1e6c8b514290f2e76883bc878b183c43643bf9a8636621dec013077a0dcc48143bd877a186c4b343bd8006186c1c343b994220dbc53143b595aa129c56943ad81720bdc12643a787aa24d21c4c6290369037606e849686d3166c8b2425d8b2e09721abc0231de50d4e7248ac4800b0d4c002431d8b2e0da2188c599168d0b9e257879c8567028c6ac425d866609720f1c82d101a2012038c1e300e10a8e05e8af4845b1f9c570400585ce0012115ca5908dd061e03c8186838f179475641b58cfa36e20b7c0d5172d045e08b87da82030ac48768495054600340088f4d00ce19c41818f2c80cf44f455f842e8027004c407804d08d21a6c2c585af078a04040338550822336642e58d9482030f14009804d00e611a43f388950b1616bc1e785ad09ee288c5f1814d0efe1e1c88d872b0e9e1324081818b030a144c1028b5d0f4102de102818e80cf162c3fc83db00ce12f465a404d80e60f14009804d101e0eb203ac809095a3d7c3938cb480cf202425685f8809b203c2f084b504c61ffc14c80db0221004e0398013005a013403a88ac809b004c033804d078a02dc893802d045902de08f8f191f4a14ac1f18a3b005a3bfc2c685eb063a1abc34f40758c2e22f2027ca4514350136009804d00e600b4027404d816e27bc0808067002639240268e4900e9019e033867700e605bc44a81eb0aa105be0338013078a05bc016869f21ae16bc33485b10cee086c7d681b50566043c0a2878d16c106d67d6821b045616ba0b7c067016f19dc4f7406780ce004c03981b5112a43cc2a88073036a004c033889521e61a7c033858d0262004c21b83cf00e606d444a90f3033a19ec349877f0e56389c6dd87a3078a05bc2bc857f038e02da0dac1b5002600b42a841b5802600b434f83c5002600b40338437079e06d42b8406780ce27ba09fcb591d790406016801280cf0f14009802d00e6019c2c68eff0202013a033c067224e004a033c3c500e61a74027858d02621a7419683cf027e20f4349877f0e56019a180c00b12261cb2167c091216108b631f821b1c9242d408f91790a2a3c6425884db080210d41f181d900ee271c1db8e4b076a08b412d90c4856b0ef466d422d876202e475d81fb060108ae2c8858f045608b40878026856716bc86b8591171a0244861422d8122454c16c82db0726118a115c1d303b2068c0488b8c83cb186430b89b8838f16348778c391dea1e9433981c682df389c2c681d903a602447ac83e71e523e341df80bb08ee266a080c5eb0f46389c1678acf017a417c7c6829300c22d62060c6231ca101d610d90ef07c60f6c85a811f0a2a1abc03a89c703b102de2b2909c80cf0f34220843a8027004c039889500ce154444b89ee80cf004c0398067112a02dc1e284d71e720132033c073078a02dc1bd806708d61542033c677079e01cc00988951e720f1405b837b107a1a4c3c28723115a0c44267404f915a133430b8aba8027019c009869e809b20f434987870e9e1df46ee84cf05660d5a019c97306f22862009c0670aa202dc03383c500e63bfc87786770b1a0f8c1ed8a3b0d5e17ac010825b063a09940b7803321ee02ec0098f150d820d7c48d891c806702dc877867707b60f8c3578021078a28ec77f80670bd6096c0b782b5053e01cc28a858d063a334c132827504560dec1a584ad19aa435411d810308560d7c09d81491dd602fc80a80c10a8220f4349877d0e6a1dfc3878703079613341c4916320623be426781e51ce60e9c273840d08c2013c1dc84a9009a1a840198c4080cf02dc1e28073087a11ac0808073016e0f1421e869d107a43bc33b858d1e720f8c1ed87b914761a4c3be8ddd00ce1e84349877d1bba1dfc39f87b91c76188c30184151baa2dd2033c7a10b1a12b46f1822d1c76188c7498fa300cd040603980b7078a10f423583c5016e14a408045198fee0de43ee446b907a27bc34988970f0a21b43ab846a89eb0b9442b432b80820caa26bd0ef0cee28a4292446b8c22257c23544579ebe3d34610851e887b144428c438d8956144426b437b84ee13d2159c61715ae0acc56d4357899e2c4c55a8ade86230c4455d8b5711710c7612d8a00862328745068b571431099612d916480cf0d7c0a4806682033ce4877867707b60f8c51d858d1dfe0c4413280210962044c0a2875d02020d7c18e8609145e3a4a132ca3b004e459415c826522121162188d0ef20d2009c32582b91d2503868228a1c816f115c2a8807308ae038444b84f7016e1ee424f8be30efe1cac1ab40b781c2115c03983c506f6154405b88970bf6157c1c6831108790dee22b80e1078a01cc196855f06f5)) (q (ReplayFast.packedGroup 6 0xdf2126ca8d017e31ec04780e4826f00ac2f1847307fa00ac2f18003000a1eac28b82630d1a0fd431e863b026e0a4c63d8ea7029217141af873b0af904de131868d16c2000c0318061192a04dc2e2402b8b3e179c34e802a82871a4c307877f15f61cac7148aec80570ff42cf85e7000a0934147855f000620f4349877d0a2e167c717802b0cd60d740c6818b1dc61cec6008f330aba01ac6d185a51a4501ae41e806b1cfe161c5a086a3154500ae717825f0a2e00ac1988145201a3b641b1402b8006167c12582750056097c12d830f0006050c01380951f35050e39d9009031e18cc42682da805720f4349877f0e06145c0af859f069602ec0a48403031a062c0fa81ef03e6040c39d8c0122220d8c0158faf063e01ac1a08143118616946d3424d87fa167c2f3830f000a092c2b285cd0cd2171c7538a950562023c12645c78b9a19a433583fd0b3e179c0028565107a1a4c3bf872b0a2e092c2e3814506be0e8472e810d1e4e0eb41d985c502062d043c784c511b117365b085cc8acb20f434985650ef9174615883bd08b1173641e83fd0b3e179c00286930efa092c2b285c78a2e0c3c001829300c6018409b85c5032e2ac480480268b8b05240c481f306bd157e41e86930a531dfc395860f15f6415457643fd8a521a342f18263000a1a7c28a82e704ba01ec03e80ad015e02c487e8ebf07660ff46a585dc84bb145417382630d1a16542af85bb0afa0cb412e8d5f0ce915f61d98ed9029215f22ddc0bd05fe289a2bec2630dba06342bcc0611475157e13189970d820cbc62e454b895a3e3c3938c21190911ce2cf861508e514a62cf85e70d3a20f4349877d0e6a1e143ab80050b3e179c187854b0abe093c147825f04b615e430785288af3011c8038574808f025409183df008d15d64228d830ae219a41ae8573004e30844b081851c6215d40f78f27036515ce1eb900908463e122b8c84502720cc40a281130f92258209cc845004e1f841eb900908463e4c09c455f907a1a4c3be87350a960c3c149806300c2157c2b2c60f0a55157e803855f065e24aa2afc8451b0606040bd8e6906be2edc01383ad129625822a5c809105620fc823882e8a571cd46ee883d16222bec58f8e990a920fcc1d08e4f09cd14a657d8b1f0b0e3e1a292c3b3228d13a630a88bc899f2c4c577887f15f9130639587030ea6169c526833d09821afa266c615143a12d64928afd20222bba254c61b1159125e010832f04b63f6a1c5c6150c362b7a17cc5931c4618c4459838b1dba107c489416586de072c21284ad211a0be40b289f0860301e400f80af01620c0427542158fda000c7f186b9083e0e9410a8496874b025c7bc83a503a9126e1578f3c892f087463d82ab19bd023622786030c12023414241bf837e058a180c30107d511be33787db034a3cca107c20f0c0511ae2118026878f025c83b8f3d07da3de40ea82ab055e41fc078831b1302113a1b7cf350cde0dba1c5c0930716068c08781d2874b03c46dd4177927236ec66340e382ee038c84286b88717402430282b9004d024e08d809286df10947f290cd034e3fdc40e41f1884a43520b0c16103e2000c4758e1306de0dcc4b1887112da199430a896f0d3a2cd21b7c16103e2384c001884711d60dbc61d843317c61dfc39f8a6514ba0a7c533436f8d3a11aa0f8c24702c2339424b8dc70a8a07c41b788fd071639cc3c786230742187435e898e83e3058467284971b8e151412380050b3e0e941e38e730f1e11bc31183a10d7a07c2237c59f000a058424b8dc7074a0f1c6728545048e1e3c1d0818708dd0f1e67285450df2091c5f18e730f1e1dfc31190510e7e2ac44038f6f078d0e960b08ce5092e371c2a2824711da38fc5f1878f082a0e941d087130951125e30a869d22d90ed65478428874b1e1c3a7877f0e7e1cac30e83b4853f064c3af4161853e0e947098160874b000c0028247053e072c1de8496853f0a7c1d280030c2a2cd21d2c29f0c2a45b20f8c61503e10a7e002824709361a7414f8161108e30ec220843312d6330c637429f800a091c001829f06de28141d28158853f0014001849b095223b412384250d3a072c25684411e123ccc52481fb03222f8c0cb877f0c0e1c3c14f89fd1df22972254cbe30efe1c0c39589fd14ba24140859171064216941a0449b892e000c23783730c3a254a24bc46f06de18744c7446f8c3a26820acce7502b21e3a235c61514dd0e2e5028a150716284a231c2b1200e41941888077012a28cc5b8809d02dd0f1e53283c71209061e15883110d7a3bf41cd8653030d06ee50a8a0f142606ec47e4441884a053c2598fbf0dfa3c9c0fd8441089e023c5c581970f8d110632887c7092110ee2dd848c886b065c303442b812a0b6a1e5c14f07790efe28f812f09a9030686380c11a550ef6212913d0e2619bc0f143b591e226a44d289a70377202c3af81bb1ea90df652187c5145908c60cb823086d3293c52f41e795a20f5489a4005802600140f38ad8840f0ccc1b441e7840e079c002801315ee2c34195c67d0d2619fc3c342078c2e0014009869d1635079e0f38003040e0014009832b190e29a2195c013000a079c001897106fa22da110c25b1b29079e0098005040e08843fe8f210a820efc0f38b0c8443004c0028f48840f004c00282070417000c7688a68840f) (q (ReplayFast.packedGroup 6 0x7d607183c71e7a07d415a838f1b29022e0a3869f0da601ac0a38e4901161a7a10bc0931fa62c02101cd950af20a620a3c06b028e001413b84f707aa2f8c307877f10da1d4c39587c50e86132433185a7067e07d41d08159142507d6797909b065e336a0a3ccc1028d079e2268820828f01ac0a6868f0056001434f830f028e0cb46228c9106c6097c24883a1195a19720a3c02b00d6001434f830f029a3c04108829d052a0b54030825b0db2079c31181970bfa07d40a38f2f110a23548258202828f0d540a341f59db207d40c187ce8423097c84c41e7956240245cc8027096e06620edcd250b4a36920ccc3b306b602ec462406b998201ac0f381db01c6025c0cc41db80d61e843dc883d0d261df439a8ddd01c6076c1e241e780d6079c3dc883d0d261dfc39581e9a0aa13da0f3c06b0f421ee441e8693000a1df439a8ddd03b621b471d862b0065076e71d8e990a92188c1d08ab1201221bc6108c3f004e05146168eb682870f3c69285a70996280a035c06b02860c3c1f681db0056167c28b83e507a636920a1c06b03b620f4349838b012e1854267406b83b620f40358be302861dfc30785a50b42286c2608aec80d7079c18781db0056167c002851700d60f2c7c7829d1a4a01842d283eb1b4901ae5f1877d005615746e5806b065a3cb41a28a5b08bd079e0ed883d0d261dfc39584cc83b7079c0ed869f061e0ff408f802b03d23de466f82130556124461341e983b61a7c7fd83fd023e167c0f48f4d213e1e44371823083d33fec41e86930efa37743c28757061e00ac2cf829505b6093c12d80090dc62e746478623042e39fc34b40918122140a0edc1db03cf183c5f187850eae0d7457d824f04e62c7a0edc0050d3e0c3c01581db095a3ccc2128f27079634240d48a491d1a309a0edcbe30efa37743c287570e46001434f830f04ea057c01582c50aba011c14e8295200e0164127825b0272211433483591b0615cc0c08183004e13644b081b303b6079c32e862303d220f42d185b9161e38ec57c41e999c6343468a8d291a4215a410841e7879e11ec20941398ae204e412f8b60808f0184023402b8056079c2cf8e1e83cf3b4401588950056079c28c859f03d20c1c16785e9037713dc1ea8be30c1e1dfc3c3886d0ea61cac39f874f0b2618c47f287430992198c08185a7067e03ec0dd4307829a14446cc85e902220fe41978a3b071a308474141e9805607a43dc8301874e13da167c02b01c507a6015851903d2038c3dc87a10cfa1a4c2a48e730efa1e3c3118735074221bc130c3c50b262ac48048dd9184230fa0f4c59f005617a20f3c02b0b3e17b20ccc7b90f4230a427b40e38c3608b2015c0e30d3a167c2f380e30056000c274815384c6144c0a6909b188a37940a986cd1755038e01580030332079c0f48a410a420f5407185e3061e06741ab8e670c1e1dfc027872b07da0b6c16a8e2f088a02541578ba883d3000c0f3819900561a3c2cf869f061e33040f4828f04be23041f682db012a09841968c911c5e3cbc24882250742063c3c7873b0a820fac01a844a84c307a401581990d3e0c3c16a86d905b6025412d825f1982079c1308f2f028e0ecc1ad866f0b3202ec820882484c31a7c0f48199061e0b5416d8cc10db202541308a3a83d300ac0cc869f19820c3c16d82d5012a426c6ca83a114760e3c0f48e74857f0df419f84c915dd079e0cc802b0006079c0e0869f0bc60c3c0ce8be30b0e19ec3c2875705b6025475c8293049e097c12d8fe90b7a16e402783ef0c4638bc8048027147608be0a8822f20f1079e76d8d991e4209dc1eb83df0b9613f42f187ab1475066600184a90602001401582bf0bc6022e18786790d261dfc39582db05aa022c30d81e713a23ed42ac88690332426a15fc02b029a0c042cf83e5000a1a3c2f382630dba30dc84d8b61176e0cbc1e6830705220b3c754835b015a0afa1e6c59f0bce098c015814d0dba0cbc5db868f16c2426c61b810d052643fc0308a3b057e0fe436485dc8603001401580031c9212a2071c00309d100ae015869d0006038c274402b805614ac07180030951038e1e6802b0da6167c1e6802b08e60c04295821b1ef2043c0498529012e179c3468263176211e412683ed1656038c42083748a571b4c34f452985220fb223cc0b91d4e0524177835e88e7025c08f80fb03fd0f361e685e307150f4e1ea83d315a110be2f1869e8817098c49b868d16c20184205832d1f82210a205c403126e047c12a817b03061b741af81691c9628ec72e83531f6e2fba201c11f029227a41af43fd823e308a075c0b9029203ac1b243cd885e00ac2cf85e71ff63304187869d023e0b2c2b2825f04b60b5416d82c3108a00243db8fd91a0e1954325855d08f2259486d435d97c614ac3be42cb8596192c55886030fc6002209bc6731aa9041e3b68c9507e900ae001802b020e178c27441078b3e179c34e8005000600ac0ce8587107a13c4111851f079a1a4c3bf87850f0e1cac3ab874f06ba04dc52083d520aa45c408384c886bb093c14785bd07e615ac5f6840b0add04de28f82e7080206742b28137079607c209bcdf10aba36c42da8d448057000c2cf83fd00561a342f18263026e0014125831f049a0d062948be2849b0fd431e863b04990c7e5f1877f0e5602e4753814906be05a411d8615096a) (ReplayFast.packedGroup 6 0xde33480368497183c593423d828a094c4b0423b895a2a3c0fd4211802a060a0fdcf271fca44e47998a4903f60a120bdc4ad187e39a451d8f5304ee378c0bd825b04be009c2ce90690ae105ee1b2817b0532195c149420983b636641fc8c208377076c255851107ee0d5c27941838c3a272a0b2c4af041101ae0b2847302ca047c7248275002a167c1a581bb0aba219c035869f061e3fec1088ff5053a2114723818302f603a20efc61b15c103a66948c8119f632e40ef80e884230c3c16a8ffb023e39241658211055a259415486550012192c28d90da8423047c12a86d908060a4c78a826480d739242cf842f00d506ee0b283fd023e39242cf8f531e9a12b484f86e30f221edc0dd824b042208ec11e869f061e3fec16a813f16b21b641428c8e84973d343c886e30bce0c3c7fd82d5059604fc72d82c2837743ec34f4165823e167c00a8a751cd2392430e89e5000606ec0b2899f13da10044fa89eb0b0e150c1f9833b067a31aa0ddce49049606ea11ec265053105962cf804b02ca18544fd42098ce619bc33582631bca265c2dd89fe82d3096c7ea86c1041205a201bc0370ce9059608f8f4d07be39a451d82731736096c724824b095a3d4c0b2866904c209a472e823d06be419c5da4273828a2a4a134c11f1cd23d341ef8a3b095a3d4c8158f0910ca2e6c20e825b165a08f41498e7d04cb05ec1af42619fca3ccc79386330c6a06845248b8a82cb047c7a683df095a3d4c7348e4902ca19d42ce825b06c20d9411d817b11e504e67938425041d00de2cd8138802b00dc00a861d0fd100de7688036837f1a7445e4037802a00dc30e888e834b12ac3548f33037e069446642438d1a098c2f185d4806f3b4401b422185a6254a01bc037002a050c30e898f13760f5461787530e56130c26486631fc1076e19782208287050c13b8f6f065e099c6ca41439c92001201bc0370286076a11cc84317620ca20edc679064a0054349877f0e5618744dd89bd13263dca0a1cc87006f00dc00a8be30efe1cac30e89bb20aa26f2025c36f1d8900de121869d04c21ee433e869303b600542cf87a1006e00cc2f4858707e606d402586231c6e1e843c3874f0efe1d4c256860f10da3f943f882390ce219a40a1403784c21e843dc867d0d261dfc39f8243002a00dc0ed82650c1e187443685c3137d099634684ad04ca0cc40a2906916c20d8c134823a84c3090c34e8273002a187413089bf138227147e489bc84c31874139883d0d261dfc3a9815f002a0d2c15a83cf138a161c13085a6856b090c01b81db002a0ad4256825f04b6115c7388f8f08423fb424842b59ebe3d340c08299052619643cf845284e7090c00a868d04c6178c7d38e0084cb12b42a582650faa1c9c6104265895a152c61f832d108500de0ed80150b3e047c73482430d3a09943dc82390c1e21b401b80330bd210041f98d18806f1a3417c8037116509960ed82430d3a047c0af80150696092c41e86930efe1d4c130861d138a26f413289c084c320f434987850eae1c8c30e85a30b4a27144de8261138109962c383f30b4e012c1e78f4d137d09866e783f3036a12142de82e90821092e08f8e690d1a098c2f18c25127a2d842cb8c58848700542cf81dc8473167c12141bb823e39a434681bb04c60f7c5b08b9b176228ec18e899706ca05241258ec50471092e18e82f704ca0eca118c5e31f4d07d65828a1a83d3086c08f8f071665076e00a8a348377098c346811f06a6136c3378673095e37943608dbf02f616ec0ec8823052500567688014818705347bb9052814b1a3451d836106c6099c66c408b89ce00ae1278e4e802b005444a802b0c2a3c7c45e40458d6a066200ac02b0b3e00540458519014a05340618513020e13dc1ea8da5028e3004022802507f214220a3c4750315041e0fb8ba504ce2392061c0a50116005406180e30376022c00a80a5018613dc61783d50ea61cac30a87430992198c2d3833f1439030e28c84ab0e4e186c7b7822c814b029434e808b0a32005401587b90cfa1e842a486931ce61e3c3be862307421cd443780c309ee098407140c38cfa1a4c3be87350d1a127c6cf840d07de04ec2e940a581161ee428c801500561a7c07183010d1a1454173859510b6099c6d7408b802a00ac1318d41002a098c015808b152e426c6228d95150e0bfc10180ad0765022e00a868d04c62d84015859f0d3e022c10d8fad113e0e2c0498bb1014a383c3b780c681171a7c00a82630d1a0014072808b063e041c1a0408b800a098c015851505ce097449e80ad015e43f41d98d4a80d7098c2058298802b01ac34e808b002a07d4061401580d61a74035808b029a144c00a802b0186086c7d684670f9a155c10880be818701ac0458a6d0a2600ac1bd80c317c6349430a877f0e560afa061c3cf03b5022e035869d00d6022c2cf889f028d022e41e806b0056022c3dc86930efe1cac002803307e607a428a82e722e5022e41e806b02be00ac162859f04ea001421c808b00ee01f412584eb089e14541e7847b18be1a4c0618fea81170014045814797c61dfc39581470c2a415457e41478c2a2bba072c48f011e0c34072408b808e00ac035851505ce10043578a3b04b6282431f860f1a8e2c7a035c06b028e392404580e309ee08c45f1877f0e560f54264810301f508c60a3806b0116))))) (q (q (q (ReplayFast.packedGroup 6 0x12b43bb83dd0a3e3e5c7a6835308ae048c106417b8cd205ea069c2230a5e04cc0698c68844f17841134211842225e2120c80f08790846108823d0d3e17940e2825313d62d0c30987bf214209045d380271452219c12242538bca094c77f8a5484a7151412985e5038a1efc8508027048a28a46b442458bca0912129c5e5038a0904125cf3914a909162ae85171b9509068508c2107f508f60038b1c8423070c5948007163a17940e2802d161615144e5861f0c2622b459382110f7e428411885210a5e04cc01383570aba31f2108c58d1e61082630c89ca8407267c1bb8892816702cc13b41f9800e3d240a18ae883e317842c590a11279070e324869e8367188c2c68fe4835f1524563806b0e921e6439b8721090a11f471d8e990e561d343168f730ada042c36f40458482348a011c00d0046054425b80451731061e48086d6823712045fb40e3931618643068956802b0f641f08a3a800f3b4400a8851047a005450f80e3000e0f12071c1af000e084434f8187002a038c1968c4d05623cb477e8191034e0e845858ce10daa3f14012859b1e7a019a071c1af000e084434f81870366038c0a680970882046c08682ef05f62edc1d6411b829a3d0484d8c2d065e0cc4104875d179e22cc08d8b588367001c36a8015035e08443d0869f030e186c11681b315e2070c09686b9084a2c2a0e1c47b181d06ce08f80fa835f001c34f8211035e0f141968015000e061c62682b10e7a40b40d98fc5001e00842e890ec83673bf41d08f2d03221b54670861b045a0ef458541af800e0f1400a8007124e08443d0869f038606bc30d822d03661b542208aaf15e2446458591630e0a0a7a0d9caaf03662bc20d7c007030e1a7c10887a10c3608b40d7844122863b6c1da88e4835f005400389270daa2abc0f88b0b095a06ba0f8c3210d06064c2538f6d1c9a188c3a087450ea21c5c2c28e58838709144bc41b3864209ea0d7c42503f63ccc45986710cd2137a0d2c68d1c46379c7d34187800e2252096cfe30d720f3c20a8ab8816712ac39388e480570e84015405780ae124a014c029196602cc5f84029850609e41438bfa800f000c00381c1005104a64988e68822f0cbc50441058156107c2448a8080df1ce42914029802a00a434e81f88097108c0634029802a001c0d9802900960cb4125800315e22c8c58a861d0c36272c4568f2d1dfa0f2c0c883a116162434750875e809700541258015000e06cc014804b1646000c3408aaf15e2161c0fc861b07aa22b430e89cb08822c2c2508c630642287a025cb2315e22c540968afe80530414196869f002a000c003804b106e186c456824b0956167c2cd85990876187403789cb061e2a5404a8345030e00a2037c6a900dd012e0038003002a2c5457f854903662c8c34f81050a3e04a41f9861b001e008401284971b6e22b4200866b1b620efc025855c820b0054125869f000e000c00a81b30c3622b408b8b15034a2c2c2a2861d117e287c55789cb061e0fb427881931cda04147b181c2834b12ac2208f271e6606940b1855b188606bc7758f41001a0112094c4a915fe2c8c1f9851f02520b9c111840101a633ca08bc0150006001c0d98b1515fe1524591851f0c360fcc45682e70802183c6d88b270aba12b464481f103f61aa408b41a588820692094c2e715220f7c09484da8367080c11881b2800f001c00a88508493144c0a68fcf0a4a432211fc32d05623bf48848311075236cc546841f22de112a003c007047b1a74101c01503f3185459441ef96163c9c570412d87aa07e201bcdc91c75001e00a8003143e07bc00a869f006e08f410883d50b0e183c340861b02be0d2c10186d3000e45c4129894e800f09d439787310eaa169c0968249047e128c252884b109e001c1c042539ffe45c436984411275080e00a8ae083df005434f80371646018e13185e3152e080a01bc03707aa08f201bc015006e1a7c1298af10b3e145c187806300062c8c2c38257149607bc5c24257802a00dc34f825315e2167c28b830f00c6090e59181f915fd018e0af82750b661a3413185e322062d84030806304862ec431b86390bb202fc3b781491d4e34fc6b38cb106be0b7c12b894b19a1094e34f823d002a347c11882530c3a27b2129c2530c3a07e44f242538c3a27d2118c68d04c608c211ec037002a2bc2104c32d0662031c04b8faf084634d45e741f98d020fcc2a48e3883df127c3438e290e5e1cc43aa812c837705340dd8b6b2192266410741bb8b321c92096c5a70676199a074c5411f69021623f89a280d7127c2a48e60806f00dc34e8037002a01ac04280470a2a0b9c51d8daf1412076c2cf825d0c7e2f042f38dcc80d700542cf812c806f084401b806b04c203a40d9c015049503a613b8a8f01d212bc2b94085802a02120b2cdd1180a2eca0aacf9d019d03a60918c2114762822035c211006e048c0898bb100d60824131868d0d3e0c3c2f18165127a176437f88de80d71a3419681551be500de00a824b04c239a4108869f21f606ec187806b04ea00542cf834b04a60f7c51d8187006e15744338a09004e21140fc814512c206cc0f780e883f306ec7348a3b006e009c422823d04be0a3c2ba4187830e0ac47968a9503f2023c5c78434806f12b401b81fa84c300540ef425584b643140b4425389b219cc0238a090051) (ReplayFast.packedGroup 6 0x2c6c2f3829904aa24740b9835f07420c648478b168047008c45686171579008e34f8023000a11a40268abd0076022c31488bb0a3a011431f8db507e62bfc027c60d009d011610a86770b020e9201dc023000a00ec099851d08d2013455e862900c6011431f804f074631fc0848a1080c711a40268abd0c52163433b80a1079e0b840318be311123ff4520406389e22bfc5578bcd161500ee55e800508d201341ee8e871e6219dc2d886710cd200ec1d080628077055c01d40639c8a423c3ca8aff00de2c9a026c19d164500ee1b08363051a03bc20b812e8047001c07e4005800e008c03181bf009a144c0a68005035e138c00981cd0eee0d5c0cc85af005a0692002c0230d3a008c02681bf03b60534289815314da04e4002821b20a6062423380610076037407a87cd01fe05448644005827200140314139804601340df81530a260d5c0fc80ed89c604e2026c0230d3a018c02680e10c320882026c0230d3a013202ec1e51dc101360fc8063009a07e40f8805d037e059c076818682cf018c01181bf03f201740b38be30efe1cac0f88203030e2bcc44e4167839e07a202ec06300ba0012082c5150d5e2114282405d83f206fc031802303e207ec1018be30efa1cd43bf872b020a2bf425a818714a601748238a42820b2f8c3bf873f0c32061c2c6810500ba3e344df841509420f9c29381670a9a1152101caef15d62b8c1c48663005507ee28a8776805719f4349877d0e6a1e143ab83f3211e18a4272802b0b7d07e600389c30c322c6a0eec617115906fe0318023037e018c30c888e839f047c1ee80d0839b203c0a690d71fde0f8400a8d9504ce172c284419b8d1e144c0a6843d0aa6066a0d2d10f028d06660a684ec82d3036c886416791f2153447b414389c60d5c0a14151a0362fbc0ea414391ca05342898ac102ce01840138509077616ba09cc1db11ca144c09c90c120a6086c560413980c213bc01341158a1e4512076c58d084a44e409c820f054640dc0b482ba8117170485e811480c7008c34e82091651011628e852f0266011202ec58d00b901165e0863f18fd008e01187a1004622440038023161a070c79c8b128047018c011808b008a2f8c3bf872b01da21b4309822081db001c02281af005a2254347858d01da0cb441b867509ee127444e40ed945216340a68143087a03b45608547001e009435a8b991db204343e841438bbe0692031c023008a070c07040238116018c34f880f0bca01145f187850efa1d5c6ee80230b5a16344f785e5065a16b42c6858f0b0a19bc33c880f0d1e1efc0a0815106ca3d0435a824f07420eac73281990a82151428689bf07de184c2de8b9e8047022c031869f1e72008c4f781418bca07143df8e8081d316347d04063811601140038f49029a2f8c3be8787136e37743a781dd00c603a40a08fb50a8224243c78fe715b20e843118c2d1fc905060038f4900c62c5c5f187870e9e1df46ee89b7028605041968f2f07422434581414180c6076c011814082872b640e785451211050610b814081d3022c02280071e9207e40ee806317c61df46ee817b02860cb479783a101d239920a1c08b000e01140fc817b096607745f187870e9e26dc7a48143004603b40d9882515b2150448441b3884a2f2a0bdc91f142e042c1f38b028117011434f817b0366203c33c86930f0a1df43ab8ddd0e6a1ee40198e9907e615241d0808b0cbd06ce0bd8045000e06be4b88379142d05ee34f804502f6203c2f286790d261df43c38ddd035e3bfc0d98afb0c2626f20d9ce3b158e12fa0d7c69f02f601142f2804d1cbe147c3bb417b8d3e05ec11889b682f7011400386790d261e1c0bd8ae9158e2bda0bdc0450cf21a4c3c3874f000e05ec56c89090a92187c4f0417b800e011434f81af1e9226dc256823b02f607ea0d7c0450cf21a4c3be8735000e2c5c57b9047160504567ec844a808b2c540228a1e813f1a0c08a4045808a027c13a8223047a22544e581af0d1e12cc0a6861f045a203c2a99115002a16ba0d7c09f044608f413a8377008a25d44e586d50c3e08b4427884b112a06bc5788d69095a0f7411d84d8822b3e7c3cb8d64808b287c111823d005a027c13a8115008a225458589272112446457880d31e2e203c55784151ad20cb462282a504663f120cdc3570b5e2b040a3404590ce157428b80451395045604f8223047a09d408a82411129045611e809f04ea219c2ae81151396187c418822c822b080c28f804481a7042c653409f92f2084411e81cd013e088c01680d300c63ce401685e5038a1a3c08a832d188a3244797825f03322b9c0d6840900c207ac1b68707062608940c741999f7e12447b0819a822b00b401181b30229034e29080d2822b12cc08a814d0bca0044030830b033231820d9c5e5038a1efc5d4409f847a070c0d985e5013e1a347cc82631779027e11e81c3036600b44e5851701a6027c79c8a55065a17940e287bf21423f5c013409f8bca3d6c0e2802d1e720b0457f822f028a2bfc28b820d08f61bbc5c4806116b2027a117c5170a92083423d8dcb0dde3974748828b06bd08362a48af10c261d245df41b397220af45bc8ac70f3238ec0d98640839b084411e84ad041a135c11185e51b362d9c0e28a3b004e17c40e681510d6a3f5c117422383862ca2106c211047a083412582bc841b)) (q (ReplayFast.packedGroup 6 0x8c01d80850142177c01180610056018c28980070076011c042814d0142027c07385da81430534289858b020e039c2d5409f91ca0cbc08840858a260732031c02b0d3a008c023800700763fbc01180cb00c601d630b822c80c7008c02380750196176c00380230076162c00280630c1a21b203ac0230196011c30b822d00ea176c0038061004600ec2c5806b0c2e08b482680158b160f6400a80a50bf204341948b3b1c0e01a48bf802680eb0184015821f0046011c003803b0b161a3482680690afe035c2c0807522ee306203ac58b0d1a005411c80dc80d7001c0158061004600ec2c5868d000a145403a87f9219e0414012832f04ce0c7425e84f906c203ac78a4047800e00ac03080230076066c023869d0055011e011804701ca00cc07a80070076032c2f585b100030f3c0004047800e00ac030802300761a7401bc5eb008e071481f40018c52127c1f986871c5238e4207872f0e52153c24387230eae377439a84112146391400084e4805700ac8938036809f0f44042403780561a7c40780230056225401b814d0d1e154c2d7802300561e8401b8895016600cc340814d0d1e154c002804f001e008401281c5221e2aa45cc911b01c20e840c285451941013e0a6868f1f8a013c19680e70e0e02840c7877502d20b6a01bc02300561a7c07a87a1013e0394035868d1f32177c2c583cf0a921a0c01b88cf1c7101ae01180f5013e00cc072849f0f4201ac56387370f0e1cac73391190989027e015869f101e027a07ac7b915fd027e015802300661e8407a822d00262bfc2a48909013e1d34436871b09a219da07ac831112903b622190a881cf1c1c0a340e589ee2bc2070cb75161503761ec8027028a41c40a340d7828a3a72019c0331645032e0708b28816f19dc49f40a198e205e41368e9e809f0f6400a83e1009d01be26983db184101860118894809f009c0a28b611d9e0d8a026c9311e31011e1f190d6808b19bc3fc8844807706bc58e402b8046001c0d7823c804700ac34e802b007600b401d80450056008c002800701fa2c3472490fb0da62ba458b8ad91cce11fc1e8877f0f0a1e1c39587230e9e13242098b5d0206016405b403b808a0014015830f0046011c23489f903d6179400982db0b1e035c0a08dc10075011e0228007000a00ac01180fd21f62c5c48f8b0d1cce1dfc3c3872b0e9e011c56c8909142e15047908ae907a245c2023c00700560114002802301fa43ec58b8e670efa37740a6868f04ee2ba40bd84411f6615047d88b18808b00ac022802d04790116002802b061e008c11e846913f207ac2f282db0b1e16443ad809501ae3704013803b8cba41e423b81c68057008c002869f008e0114026802b0076004a026c061008b001434f8047004608f4022802b88d2144c0a6821b17ce00ac2d640478d3e0014011804d00de11a40098047007700ec02788bc80df0134030c0230d3e001c7a48b1b0a26054c58b8629211e457c739404d80461a7c11e8469008e01160228abc808f144c0ed8142808b0774002823d08d2008c34f803b008a413c55e40458a260d5c076403b822e163433b904d175d00c637285248057076c0a6905303120184148828f01ea0b546ca909b03760e3a011c0230d3a00ac0028023061e0d2c01889f903d617943ec8f3905b6004c46083ed0cd20a7414a84fb01ae05041ee85171d72324432e80e701ee35ac1128285196e33dc81c80ca806300ac0038af7161a00c41958ad8806300ac003802315ee2c34002830f058a10e433e86930f0e1d3c3be8ddd0c921c3483085491d32188c22d82eb1c5620e441a81e108f619742f18b171f621882015c0230d3a2bfc11e8023000a27e42c881eb061e0b6c021858f004e3ce42f282950fb21b6407b8c2d07260eac14e8031005600b444b402b83d60f3c4fc866f061e0b6c2f2846907ba11244f8865d0c460112011c03b08d2008c0268013106201bc41e802b15f6183457e402b97c61dfc395802b15de38a47b9849f079e16bc2c286bf067a07d40da8a5280572f8c3bf872b00562bac7148f73093e0f3c2d785850d7e0cf450c402b97c61e143ab802b008d01be01180050076013400988310d3e11a441e81170b1a19dc82683cf07b2009c349814501161dfc3c2877d01421cac3ab873500de2bf441e806f15f2423c31483a106be093c2dc866309862b8a037ce2915d6411c572404d965200ec234804d00de2bfc5e0863f16460fcc06e80e50b5d03763b5914d01b903963b58fd907e6037668d8a1f164e2bc419d8589093e16da045c21b201d01be57f8005004600ec026861715c211a433b858d022e41341ec8027028a2c8c33b83cf15e238a43948ddd1c8a42041d085410a9a451c0f74063877a0b82026c03b0d3e008c002804d03f621d2026c1170b1a1fe408240478a462bb2022c55d0ed6145c433912f1b621e4c59082e2807700ec0038b1b0c2e2b6201dc03b0046001434f821b1ef2040c0038af7113e08f46378ae88077001c011869f15ee00ec02280470632247c5748c6f02161d82023c007000a2bdc341868d04c62d84072823f049a0fd40a486231bca0d7c0d983a10d321e4c3ca872b0f021a4c528894916da2a0c08584c4808b001c58d8b1715ee001c58e8ae90057127c015403b8046001434f825d000a008c34f85151b5e045c12d8047000e) (q (ReplayFast.packedGroup 6 0x24c38f8ff70572194415981968187384c03140b59e4e24ca049c425039645648a48607012606ac31a8197092220a204fc2e71bb50036709800d061e018a006c2d5001a1a740a7809f012a03ac0d680e71fee023c1e582ad05520e541688285004e124405f865d0db639c477783d70df6145c07a80030bd2446c06185c9016a091c4c4860f131903d632e80010d22178c03140eb8a7a19cc8698b3a801b1074073807d001a0c3c37b82012216018a006c00d084201f416d82d5012a0ab4013400d81ce108420e853300fa008400683351726312c1ce88690dee4392073cc67077a03ac01a87b101cd03ae63390370a7614dc33984b9013e02545ca90af01d60c24000813c81d714ec29b84b918ce027c04a80ea813f3fdc2279033013e1242073c41d0842039c0d586f7085603ae5ca839305a9039e1de8035064e1084401839d0a724054156866b0cde009c14d809506920b6c6048f1a81cb11a40008f7c81c7000453840e1992a1baa06ece910539018603080368037128400d40db800245b206cc46f1fc9035e250852c81a33ba406740cba1a23a8a064c16114d1031e70983ae8187053c5d140c181520bcc36540bb8af6145a059cd5d0ab9026600683351e5a0262052ca0b0b05028e0e2826a80ff000447680030865005e1b7801680af19dc2c69139055e3cec1f08b3a80973cf401680571ef2316c078804b00f20fb445d887d014a01fc5c685af07b23b5c01382ad014502961f682ed00ae316c03c8f7901e221f445d80b3005a012c04b81a703420b0c8908f97096614d476b86b906ea41fc00180a50a2e00047a540b3805a015c7bc8c5b01e201e43358669209a3cf41f6887d0b5e0bb41ec80b3034202ec20e8c7b0bd617e4891836a81771ae41bf8536816700b479e805718b601e47bc80f10cd241342d783d9004e0ab41f6887d1dae22ec02580a3876206dc05380bb002a2a9400186b9014602942bd818c8097012c2c6904d21de126c013404b87b2012a02bd12700ae43bc04b85810de23a2c155821c80af02cc10982190182015c0e480c3012e075c2278f3d07da03ec3b99077083a173c86181a31115030e01680b302e205fc10c80970182015c227810f1e7a072444582a7059a084c1f6877308da142c20e8415043600048b68dc70d8601d42418b4e8183047460d4057800202cc10d802d0f5611ec10c8213040a025c79e83ed11760bb43588ba100ae0f3c6e388ed0ade1d2c3958e291ffe01d477686c2816f0f6474740b3805a00dc0019076814b3de462d80f1012e0e940bb8f97034e02da051c4990d7102861738399026e248a04fc2a905ad024e0d68236811b05b43b2408b800229a2030c00300c1001e1938006810b0004476408180021ff203ac00107722bfa028c00f21750066028801880d7163421b82b10cee0b8489c849480d30364886406380020daa030c00107d1011e095811f006d00ee6ee890c806f00040cf403386de109479a90cd1fee19bc2bb808c8063047c10d81d88047047c068401b8efe1df439f8ddd0181005605c80a70635002e05e86a4800f04f41788efa8003000401d8031000e2dfc7a14007800200c45bf800710762144415832500fa01e400d800b16a217c409d849d080e1c2c206400b8062000c00080a317e600ec7318007002a20ec66090ef16fe02c405780ad00fa01e47de86c10a7a002c4248080801702c400180ad014602bc7de800b00d20c542f58c0b0045006e0188001000e00ec41d8cc121de00ca00ac031064a00540038001107617c45f9803b1cc63304877801b0016007401b8407175227ba01bc03100023304877803b0067398c5f988090065005600080b1015a158c0188b7f0076398c00180af014601f403c800706963ef43608d4b0a7e3d3c0018cc1062a02c4057801f080a02b40518fbd001601ec03480370a2e011c3248014806f20ec6608bf300673abc0404031807600cc018800100c2054c05780ad003e006c005801d21fa0922018c001000e20ec030814d015a00c413187ff186e1dec84d40318002002c00d801f003a3f3c0a690fd000202c405780ad014600c45c58f44806700cc34e800100c2001c41d801f044e00dc000885100fa01dc41e882b104e1a4c3bf87850e561c8c4308821193a114423d83cf1b9e20fa019c0010066018400080071076203c0008063000e20ec87785e5016202bc32390ef00fa01dc03d80790a2e00b42fa8cdd18be28f43eb81bd19ed018e000800710761fac000807b0fb204d2030c51910a100ce01b8001006643bc05880a300fa01dc24c80611056209c49a83cf07a2079a01bc001006643bc3f580370001018643c860d10f5011e2f58069093236a201dced10382000201bc2e509ea184443b40338002001c41d402b95e2090c58a40238006038a00ac55d016a03244ea896e80033b44000400590be131a000c005000e00ac03080230076011c10d80010a2629b40a684e320a6030c6fa877501b6029c84b81d505ae2fbc11584dc800300ac0308023000a011c003803b005a032c07a800100d601d42c5868d0436025c045809303aa00541968437034e17c413f8a790de6031a00ac21b012e0754049808b002a3e5c7f180270af637d48b581b68003008c0158061000e00ec023802d019600cc2f580370b620004072404780c6011c003802b00c2) (ReplayFast.packedGroup 6 0x3eac69d4019813e0004063801880570284015809f06e60dc461d88be805702b404f8373163a09d457880b1017602bc34e8af107aa2c54027860f00562b848a08b26815f09d405d80ad013e0dcc58e83d501062dec7ff80af0c1e1ca45918b271c7a22cc20a8ed481631a7405880a1015a027c1b98b1d15e20f540008b151c263eac04680830c1e2c9c22081de816302b404f837303062c72057c6890e324152056c09f06e6024450f80ad04ea0004057912510aa3f740168ee90f46384c407826f0692341488d85a9128a0314014864f191d02be04f8373139602bc2ef8b23013e09441b982750002384c1d78fab0c262c9c5ed867719fe0a1c1418bfd02d234b2057c09f06e6272c77f8b64815b027c1b99092813f027c050c27500c5027e13a806101c641bc03980c8812309d40544083800229941b98b0a80ef1d6421840718d0a4122033c083025a1d2c7874017a106005a029d0b500c100fe33784b1095a12bc07f80670122009a006c03f00a602141d380750002014c123803f010a185406d861d0c362f8c05a877f0e561f140448159088200344d84053800205848378060807f00040b08d37000205840308e49048e17bc0af805f00ea15243868be30c461e1c3a7803f121202d435480530112053c06c405397c61e1c3a7854912121df439a870d0f1e0bac33c81ed01ae411c73783f1083100fe5f187870e9e1df439a877f0e7e1c342a4878f05d619e424e84ad007e1034270808908c23aac71680711ea900f603d807d015e02c45e440398206143c662885303ee00e48a283db0d3a00f42c6804921e203cc089892105ba1172024d0ef0592009a01ec0390002143c8a2869d048e21d201cc69d020604345be8853198a143c2558039171e110c01e841b1c4a029201ec03900fa143c08682e702062df40fb8853198a000401e868b0b2643d40839071147e34bc19b403d998a043401c844300fa143c0818b7d03ee214c00084ab13320294029806108523dba01cc10d03ee214c2878103000200e403b808f007a15542ab80bf00922b0c37680538ce219a42cd8a8f01ea0332024c001020604345be8853007200f42ab81b10a1e07dc1738077151202842aa808f017e091c7d5804900a6165403040538d1607dc42984ab20e2016c0848c7b1c3e030201ec10d198a112428782e702062df442980010956160c0528ecb0a0e043c3b38e050d1631b404e90b30262014a01cc001020604345be81f710a6331428784ab089e15dc2fb803d204e00e4123403d821a113c0818b7d03ee214c662850f000212ac2fb902714b600e401e807b015a02bc22c806c807b043417380010956027c07e83af1f560124345803c8073044401c806d0c120abc04f410d821a0184092800f0c3602aa088d13d0ce20d12087c50b1ade141a086d14300c102ae04080ab14a1042600084ab0d16205c70a8336820f166c21441039c92018207fc0250b3603fa07bc07b01ed03fe15780f681fb009c51990d281f701f423540f78c0a20cc30440f58b320464685803903723844056869d0ac103ae18c887500961902066c0eb019903b61f5804305b503ae498813307fe3c4c2558a38819b033409940e781ce09f41408bd481cf2f4c1448c92819b12ac8b34071819a01c206ec00d02523a1c1ee801705421fe48994017802e250a064c0010191028e82c80a281af19f44a040d580020da205dc00112d502d600090568167000444640ab800221aa054c0010721022600086c28073164c01c40838e561cfc06b405f8002371a01fc40d069e1e3a005c00b20d900f67ce82d8806b3cc40094017801a22ba007c001070d00360068e13016602ac054800f065a2b9c00b85330069005e05980ab001e0034054832d02fa2b9c34e814f007e0224709803d002e112c32a848b0ca212446d9902d010602ec05a836700bd02ee25986b301763a6a059c03f001a1a7400b814f084a039c2468ff70966017a054c69d029e003407a8e13016605d2044c0a9014e022473540b38282018a055ce13007e003434e80b2807b00fc7a680ab007e3d3406a8041007a114c32a865b053a018a06ac69d029e00fc256848d001a02ce00b80eb226502ae092806081274604030403f8d3a053c01f83d7095a0f7421d800d136d00fe006869d002e053c061803f084a22cc04980e7057203ec15b8e910ee2010c8018a81167629240f18f3317260e541e090091f72192c138403f8186003434e814f01ea050407e8ff7007e02ac02180ed089d02ae07e869d029e030c00680f50282005c06a865515020fac055802509720f0409f80b31bd635b412340d581fa030c006869d002e03dc2278a8101aa037207bc03f01fa3fdc34e814f0186003407a814101db12448168174807f03f47fb869d029e030c00680f50282005c041803f01fe040c07683eb0e120e541e080f7027d040e2278a811d22035414b40ff807e19545408f1d07d500fe041800f007e010c63c844f0caa0a5a07ec0c30006003434e80f5029e050421080eb006a003c60e8ae7065a05d207dc69d029e10940498ff7089e0adc24840f79fee003434e801701ee2a0448380a914923ee409e40f79d1a3ee40ba40f5804231ca075c69d001a00d40a78425083a108460e80eb0966156c2128421183a28cc5e8868f045103ae89f8a330731039e34e814f084a)))) (q (q (ReplayFast.packedGroup 6 0x3fcc832800980120402028c2b11dfa44247e182d48013108c0044041a10e00e607f833900ca01ac057860d01b500de01b801d067201fc0318613015e187479c801a806f02d430c807e803b02440584017802e007404980371db6450c00d803919823dbc0278cc1055e2a3c16c84470c1100e600b806f003500760868017802e144403040179e6e005c00e80610a2204945f389f900c5007600e80299062018200ec69f0072017200bc02901ea00a40778001095601440918edb07b6005c877858d004e28cc10382b9207a028412c89f901d1005e000802900a2048c02080170b22016a00bc0010052014476d83db0296048c0928511008203bc255801d00f228cc163903d09fe14043638017086201dc23880c9014a032c6e2401d800200a40288edb07b6048c02080ef00b6007407e89ee80b73b6c1ed8f6b00f6030430f80cf00e501460778fc70f121e0c81180b900a204bc1f186771eae056a020c02901de00043f58eaf07ba20c408a8f31117619dc3c18b8d013e010488f8b08805300a407283dd07c60d0c0368e4900b603bc1ed80f90092154207cc0e507ba016c02e406d81de040c097405b81ca000403680ef07c62e344fc80290686018a014c00100da03bc07283db07c6009c5c6823500b61e0c0b980f90b5a195c4fc8029008503e625580e507ba0f8c000806d01de0f6c013866d171a016c3c18e4902aa017202dc66d0956052c081805a81cb3b6c03040db8672036a06ec617001d00b6005802d008f011c007402d8016186c30b801b01ca00b406e40e58c36006c30b861f00c6036c072807e81eb03e407a8619016903fe70980b081f300b4079c0f301e903de000805681eb008c03f40f38c3a006a06bc0e101ce022206ac69d0169008e06a802301e60c9c06b40f3804603541a180d7801a02c206ac0d70d3d008e21b80d500463e0a038c19100e1016e02d90b8811314f404440f1884a0222075c1ab0111039e216808881c706a404440e189720222026c4bb0111004e009804c80ef119403b40df8eda0382009c0110025028605083c281bb000c4bb40bd817a2b0a04cd17900c101f619c8084808f000c023406f8c3a01fa004c06f00fa02542238027001203c404c40c39c5e030a06bc0d70123002c04840d781ae1f6403140d98016011a06bc08300360ac4027c60f015d008e027839f00c900360068022812300340484019801a006206ac00d01d5034600680e2819b003459140cb801a0592064c00d1781031e0068faa818b003488040c1801a216205fc00d10a102ee0068aae816b003459440b1801a287a057c00d164d02b60068a70815700344c340a3801a1f7a045c00d13b9020600689ec80ff00344e54073801a1fba02bc00d135d014e0068926808f00344bf4045801a2792021c00d12f100fe0068984806b003410480da806712b40444031a2b60222006c001001900be25684af0cde03dc01f400989d60022015c5370111008e19c8b1d0c2a1a7406d401f9d4a388200dc08b000602aa009c025003e0412006c00d060a091c00680130036003401181fb00c1008e006802301b619e4349877f0e5600ac0448677079e3ffc03f402b8cf21a4c3be8ddd0b1a00ac8778f3b2272056402b8b3b057218644d8401b801a004c018800d005e1634011805f00fe120c5f1801b1c561df404485491bba3cec2598074806300342c68034805f036c011c073001b020400681610046014c040800d00460584123804507aa018410d861b17c61dfc3958031006605647a8802f0c3a127c4d8892d098d00c6007800301a9008e0408089004601145c387c4804702040b08047010200340b0824700c214548bc80310436008c7d6889f0cde2e3c021877103a618241db8583057214c2040c20b0101028605183c8802b145400a409f80ca005c06e83dd1d0e048c89940898112000c005896c80df166c01082b9066601bc89c83028123000c4bc40678a8a019a041c04f10aa0192037c3330e3901a60f98fc280cb00047ef404f809e330489185e500c5013e00985e5001625e2022c00b12d2000c042402ba09a004a00cc16b030a22fa00ac04500de1352005c09f06e6013c015800b05fa0004050826f04ea0bd40638efb002a437c16a8018809f028400582750002436200ccb291f562abc4e58f7b164d0056050800b04ea0004065400b8016000406380a08017027c1b98091143e09d400c802b0bda027c1b9827506e222fc0058065002a01a47ee4015801600540158275009e062c18b80df023a04840684065813e0dcc1b888bf1936002e00c802b013e0dcc1b8827500ca22fc0318b290bda02b4041804f062e3ba4570800b0235020e04f8373124e09d4031802b0bda0dc445f80010eea06047298fab032a020c7ee40ad813e005464c4083a21a029c3da4065802a00ac04f837306e209d445f8063023a06143ba81fe809f005404f80e706a20d3c0274059887e4072027cbfd051234b200ac019002a00ac02c401580561a7c050804f015a0d0c04f837306e222fc08e8927024209d4000806510a200ac1938aaf1dd600a400a815d19ae377c3118083032601c2056c3490141016613a85ea809f03e407783470141006604f8019069a09e401582751a622fe468a82f12031006600c80591a05006613a80631806027c1b98275000200640328e53075e) (ReplayFast.packedGroup 4 0x22cc06685870d0200e401d81d118c6011424e8031011215040c88001070626c402b801f129900ee19180f680731a0425085451ffe318c2138729070a00ea01ac415157203c2015c02b006d00b6033809701e2113c81984510ca24024076402b800e02ea013c0270106008a013c0230016009c2c689f90085009e057861300fd008e00280b480330354002c0050ace070a002c649000a006401a860d015e192402e80f502c6031409340198c2a006c025802c800b186403f86150036183405780c50c2e0014058800301b2163482680b72039001600c80050165006619c80dc800b185400d80390c1a02bc062864900fa006425080010152014c06384690cee042c06683cf000900662c6904d01e202f47948609055e004400c8d0901c2009a00cc04d01c600ac1ba808f0509004606b8089009a009a004cd090111001e01c801b009e030c0008041200e00f4008809d0046010400482b1000e05bc0348fc3066a118c0fe91111de2006201ed06500810046011804120ca0ac41cb8333066a1af43898471073600f4028805b01d6004404a80fa8023026c008805480b70ac435e871308e2037c6fd82d480a30ac41cb83350736018c3894009856200f40288671066a182402d839b20ca0024031c0a7010e42ac0738a3280b70ac402886710c12)) (q (ReplayFast.packedGroup 3 0x24403a80010706031c0028b8100a500160008383018e024400d800b000600cc030891d02260024048801b000a186c007400b8006005c03a805f1d321e4c387861b0162003c6d08191000600cc044800581e2013a001c0050006002c00880b50106006c30d80468023002c03f861f008d000e00180b10046007c01583830002031c00c80270036183c057805f010a00b41ea805322e2034c80b8729015a01d46ee86b70061000e01583830002031c00c80270036183c057800300160184068843f007e02ac051805907aa00d40129009011a188c0388010803f00640158023004e006c30780af0c3a022c04083d5006a) (q (ReplayFast.packedGroup 2 0x240018001006e001c2c687f9000a02fc0098061002a00840244009800600a40004007800a1a7405a860d015d001601b800101061a7a000c01d00060014030811f01e60004063801700360ce400680750176017c74c87930e1e186c6d0800f032218743f9807e800b006c00280bb000e01ba002c003002e) (ReplayFast.packedGroup 0 0x6000401b88d3000a00dc00180070012002c01780988017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31571 : (runProg 6 (evenMask 217) (s31571,get4 s31571 0) p31571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h63 h64 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31571 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4299,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5319,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u100 100),(R Z6814 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2764⟩,⟨⟨Z267,(R (R Z4738 u32 32) u96 96),Z267,Z267⟩,⟨(R u28 Z978 28),Z5466,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2042 36),(R Z7170 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z436,Z4949,Z436,Z436⟩,⟨(R Z1203 u32 32),(R (R Z5625 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2235,(R Z7496 u82 82),Z2235,Z2235⟩,Z3548⟩,⟨⟨Z587,Z5150,Z587,Z587⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5794 u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u128 Z2500 128),(R Z7783 u44 44),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4428 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z805 u96 96),Z5370,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1902,Z6869,Z1902,Z1902⟩,(R u54 Z2795 54)⟩,⟨⟨(R u7 Z317 7),Z4804,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,(R (R Z5512 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z7259,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨Z480,(R (R Z4986 u32 32) u96 96),Z480,Z480⟩,⟨(R u57 Z1242 57),(R (R Z5644 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7559 u52 52) u82 82),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3654⟩,⟨⟨Z629,(R (R Z5209 u32 32) u96 96),Z629,Z629⟩,⟨Z1553,Z5829,Z1553,Z1553⟩,⟨(R u54 Z2566 54),Z7811,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4454 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z875,Z5393,Z875,Z875⟩,⟨(R u54 Z1943 54),(R Z6967 u44 44),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2873 u127 127)⟩,⟨⟨Z334,Z4849,Z334,Z334⟩,⟨Z1074,Z5555,Z1074,Z1074⟩,⟨Z2145,(R Z7328 u44 44),Z2145,Z2145⟩,Z3390⟩,⟨⟨Z518,Z5038,Z518,Z518⟩,⟨(R (R Z1313 u30 30) u58 58),Z5729,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2401,Z7618,Z2401,Z2401⟩,Z3737⟩,⟨⟨Z663,(R (R Z5240 u32 32) u96 96),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5866 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R Z7843 u44 44),Z2643,Z2643⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z181,Z4575,Z181,Z181⟩,⟨Z950,(R (R Z5433 u32 32) u96 96),Z950,Z950⟩,⟨(R u7 Z1996 7),Z7038,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),Z4891,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u44 44),(R (R Z7407 u44 44) u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3470⟩,⟨⟨(R u28 Z549 28),Z5094,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R Z5766 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2451 u127 127),Z7697,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3806⟩,⟨⟨(R u7 Z713 7),Z5279,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6761,Z1757,Z1757⟩,Z2696,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z5332,Z771,Z771⟩,⟨(R u36 Z1822 36),(R Z6835 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z286,(R Z4749 u124 124),Z286,Z286⟩,⟨(R u28 Z987 28),Z5474,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2058,Z7179,Z2058,Z2058⟩,(R u57 Z3034 57)⟩,⟨⟨Z456,Z4963,Z456,Z456⟩,⟨Z1212,(R (R Z5629 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2239,(R Z7513 u82 82),Z2239,Z2239⟩,Z3581⟩,⟨⟨(R Z595 u92 92),(R Z5181 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5805 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z7789 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3866⟩⟩,⟨⟨⟨Z35,(R (R Z4434 u32 32) u96 96),Z35,Z35⟩,⟨(R Z810 u96 96),Z5377,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1909,(R (R Z6879 u44 44) u52 52),Z1909,Z1909⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z321 71),(R (R Z4813 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,(R (R Z5516 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u57 Z2099 57),(R Z7263 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨Z484,(R Z5010 u124 124),Z484,Z484⟩,⟨(R u121 Z1270 121),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7564 u52 52) u82 82),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z638,Z5215,Z638,Z638⟩,⟨Z1590,(R Z5835 u124 124),Z1590,Z1590⟩,⟨Z2589,(R Z7815 u52 52),Z2589,Z2589⟩,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4460 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z5399,Z884,Z884⟩,⟨Z1963,(R Z6980 u52 52),Z1963,Z1963⟩,Z2878⟩,⟨⟨(R u7 Z340 7),Z4856,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z5568,Z1079,Z1079⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7366 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z525,(R Z5045 u124 124),Z525,Z525⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z5741 u124 124),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2407 63),(R Z7639 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3758⟩,⟨⟨Z679,(R (R Z5244 u32 32) u96 96),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6720,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z7847,Z2648,Z2648⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4650,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z961,(R (R Z5437 u32 32) u96 96),Z961,Z961⟩,⟨(R u71 Z2012 71),(R Z7078 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z389 1),(R Z4901 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2216,Z7456,Z2216,Z2216⟩,Z3489⟩,⟨⟨Z557,(R (R Z5117 u32 32) u96 96),Z557,Z557⟩,⟨Z1393,Z5775,Z1393,Z1393⟩,⟨Z2463,(R Z7727 u44 44),Z2463,Z2463⟩,Z3823⟩,⟨⟨(R u7 Z722 7),Z5288,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),Z6786,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2716 u100 100) u124 124),(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4372 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u32 32),(R (R Z5343 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6851,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z290,Z4780,Z290,Z290⟩,⟨Z1015,Z5481,Z1015,Z1015⟩,⟨Z2072,Z7199,Z2072,Z2072⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z469,Z4973,Z469,Z469⟩,⟨Z1224,(R (R Z5634 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2272,(R Z7534 u82 82),Z2272,Z2272⟩,Z3593⟩,⟨⟨Z599,Z5197,Z599,Z599⟩,⟨Z1485,(R Z5814 u124 124),Z1485,Z1485⟩,⟨(R u121 Z2542 121),(R Z7793 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4442 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z5382,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z6920,Z1920,Z1920⟩,Z2852⟩,⟨⟨(R u71 Z326 71),(R (R Z4829 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1058,Z5533,Z1058,Z1058⟩,⟨(R u121 Z2119 121),(R Z7268 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z488,Z5018,Z488,Z488⟩,⟨(R u121 Z1277 121),(R Z5715 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z7586 u52 52),Z2334,Z2334⟩,Z3713⟩,⟨⟨Z647,(R (R Z5222 u32 32) u96 96),Z647,Z647⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5848 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7827 u44 44),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5406 u124 124),Z926,Z926⟩,⟨(R (R Z1975 u110 110) u118 118),Z7003,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u128 Z2912 128)⟩,⟨⟨(R u71 Z361 71),Z4864,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R (R Z5598 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2177,(R Z7373 u44 44),Z2177,Z2177⟩,Z3446⟩,⟨⟨Z535,(R Z5054 u124 124),Z535,Z535⟩,⟨(R u28 Z1349 28),(R Z5748 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2428,Z7655,Z2428,Z2428⟩,Z3763⟩,⟨⟨(R Z699 u94 94),Z5260,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1723 36),Z6749,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2659,Z4093⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4666 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z968,(R (R (R Z5441 u32 32) u96 96) u124 124),Z968,Z968⟩,⟨(R u71 Z2019 71),Z7115,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),Z4922,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,Z7460,Z2222,Z2222⟩,Z3500⟩,⟨⟨Z573,(R (R Z5121 u32 32) u96 96),Z573,Z573⟩,⟨(R u28 Z1402 28),Z5780,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2485,Z7770,Z2485,Z2485⟩,Z3833⟩,⟨⟨(R u71 Z736 71),Z5300,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1767 36),(R Z6793 u82 82),(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R u54 Z2720 54),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4416 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,(R (R Z5347 u32 32) u96 96),Z795,Z795⟩,⟨Z1894,(R Z6859 u44 44),Z1894,Z1894⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z294,Z4791,Z294,Z294⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5504 u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z2081 u100 100),(R Z7223 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z476,(R (R Z4981 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1232 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2290 u100 100),(R (R Z7550 u52 52) u82 82),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3613⟩,⟨⟨Z621,Z5203,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5821 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R Z7799 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4447 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z5388 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6931,Z1924,Z1924⟩,Z2858⟩,⟨⟨(R u71 Z330 71),(R (R Z4833 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,Z5546,Z1067,Z1067⟩,⟨(R u121 Z2126 121),(R Z7290 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨Z492,Z5033,Z492,Z492⟩,⟨Z1288,(R Z5723 u124 124),Z1288,Z1288⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7601 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3719⟩,⟨⟨Z652,(R (R Z5236 u32 32) u96 96),Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5858 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),Z7831,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4018⟩⟩,⟨⟨⟨Z141,(R Z4548 u124 124),Z141,Z141⟩,⟨Z944,(R Z5413 u124 124),Z944,Z944⟩,⟨(R u7 Z1986 7),Z7024,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2923⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5602 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7389,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3455⟩,⟨⟨Z543,Z5070,Z543,Z543⟩,⟨Z1385,Z5758,Z1385,Z1385⟩,⟨Z2438,(R Z7682 u44 44),Z2438,Z2438⟩,Z3787⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5266 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1744,Z6756,Z1744,Z1744⟩,Z2663,Z4110⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),Z5460,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2024,(R Z7163 u44 44),Z2024,Z2024⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4929,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R Z5620 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,(R Z7485 u44 44),Z2230,Z2230⟩,Z3519⟩,⟨⟨Z579,(R (R (R Z5125 u32 32) u96 96) u124 124),Z579,Z579⟩,⟨(R u28 Z1409 28),(R Z5786 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u128 Z2490 128),Z7775,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3840⟩,⟨⟨(R u71 Z745 71),(R Z5308 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R (R Z6804 u52 52) u82 82),Z1805,Z1805⟩,(R Z2745 u61 61),Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4302,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z5320,Z754,Z754⟩,⟨(R Z1816 u100 100),(R Z6816 u52 52),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z268,Z4743,Z268,Z268⟩,⟨(R u28 Z981 28),Z5469,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z2047 36),Z7171,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z440,(R Z4950 u124 124),Z440,Z440⟩,⟨Z1205,(R (R Z5626 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2236,(R (R Z7499 u52 52) u82 82),Z2236,Z2236⟩,Z3564⟩,⟨⟨Z590,Z5151,Z590,Z590⟩,⟨Z1447,Z5798,Z1447,Z1447⟩,⟨(R Z2502 u110 110),(R Z7785 u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4430 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z807 u96 96),Z5373,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1903,(R Z6874 u44 44),Z1903,Z1903⟩,Z2825⟩,⟨⟨(R u71 Z318 71),Z4805,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1046,(R (R Z5513 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u57 Z2091 57),Z7260,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3325⟩,⟨⟨Z481,(R (R Z4987 u32 32) u96 96),Z481,Z481⟩,⟨(R u57 Z1248 57),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R (R Z7561 u44 44) u82 82),Z2295,Z2295⟩,Z3656⟩,⟨⟨Z631,Z5211,Z631,Z631⟩,⟨Z1565,(R Z5830 u124 124),Z1565,Z1565⟩,⟨(R u54 Z2567 54),(R Z7812 u44 44),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4456 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z877,Z5394,Z877,Z877⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z335 7),Z4852,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1075,Z5562,Z1075,Z1075⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7339 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3415⟩,⟨⟨Z520,Z5039,Z520,Z520⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z5730 u124 124),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2402,Z7624,Z2402,Z2402⟩,Z3739⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5241 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5869 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R (R Z7844 u44 44) u52 52),Z2644,Z2644⟩,Z4058⟩⟩,⟨⟨⟨Z184,Z4578,Z184,Z184⟩,⟨Z952,(R (R Z5434 u32 32) u96 96),Z952,Z952⟩,⟨(R u7 Z1997 7),Z7059,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z370 71),(R Z4892 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),(R (R Z7409 u52 52) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3471⟩,⟨⟨Z551,(R (R Z5102 u32 32) u96 96),Z551,Z551⟩,⟨(R Z1390 u92 92),Z5768,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2452 u127 127),(R Z7701 u44 44),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3808⟩,⟨⟨(R u7 Z716 7),Z5282,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z6775 u44 44),Z1758,Z1758⟩,Z2699,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z773,Z5333,Z773,Z773⟩,⟨(R u36 Z1825 36),(R Z6837 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2771 u125 125)⟩,⟨⟨Z287,(R (R Z4755 u32 32) u96 96),Z287,Z287⟩,⟨Z1002,Z5475,Z1002,Z1002⟩,⟨Z2059,Z7185,Z2059,Z2059⟩,(R u121 Z3058 121)⟩,⟨⟨Z459,(R Z4964 u124 124),Z459,Z459⟩,⟨Z1215,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1215,Z1215⟩,⟨Z2240,(R (R Z7518 u44 44) u82 82),Z2240,Z2240⟩,Z3586⟩,⟨⟨(R Z596 u92 92),Z5187,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5808,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z7790,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4436 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z5378,Z811,Z811⟩,⟨Z1911,(R Z6880 u44 44),Z1911,Z1911⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z322 71),(R Z4824 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1053,(R (R Z5517 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u121 Z2112 121),Z7264,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3352⟩,⟨⟨Z485,Z5013,Z485,Z485⟩,⟨(R u121 Z1271 121),Z5708,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7572,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3708⟩,⟨⟨Z641,Z5218,Z641,Z641⟩,⟨Z1591,Z5840,Z1591,Z1591⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7817 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,(R Z5401 u124 124),Z885,Z885⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6988 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u128 Z2909 128)⟩,⟨⟨(R u7 Z342 7),(R Z4857 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5574,Z1082,Z1082⟩,⟨Z2164,Z7367,Z2164,Z2164⟩,Z3428⟩,⟨⟨Z526,Z5048,Z526,Z526⟩,⟨Z1341,Z5743,Z1341,Z1341⟩,⟨(R u63 Z2409 63),(R Z7641 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3759⟩,⟨⟨Z680,(R (R (R Z5245 u32 32) u96 96) u124 124),Z680,Z680⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R (R Z7849 u44 44) u52 52),Z2649,Z2649⟩,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4658,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z964,(R (R Z5438 u32 32) u96 96),Z964,Z964⟩,⟨(R u71 Z2013 71),(R Z7088 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4908 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2219,(R Z7457 u44 44),Z2219,Z2219⟩,Z3491⟩,⟨⟨(R u28 Z558 28),(R (R Z5118 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1396 28),Z5776,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7728 u44 44) u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3824⟩,⟨⟨(R u7 Z723 7),(R Z5290 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),Z6788,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2717 u100 100) u124 124),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z785,(R (R Z5344 u32 32) u96 96),Z785,Z785⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6852 u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨Z291,(R Z4782 u124 124),Z291,Z291⟩,⟨(R (R Z1017 u82 82) u92 92),Z5484,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R Z2077 u100 100),Z7216,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z470,Z4976,Z470,Z470⟩,⟨Z1227,(R (R Z5635 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2275,(R (R Z7535 u44 44) u82 82),Z2275,Z2275⟩,Z3594⟩,⟨⟨Z609,Z5198,Z609,Z609⟩,⟨Z1487,Z5817,Z1487,Z1487⟩,⟨(R u121 Z2544 121),(R Z7794 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4444 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z5383,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z6923,Z1921,Z1921⟩,Z2854⟩,⟨⟨(R u71 Z327 71),(R (R Z4830 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1060,Z5539,Z1060,Z1060⟩,⟨(R u121 Z2121 121),Z7273,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨Z489,(R Z5019 u124 124),Z489,Z489⟩,⟨(R u121 Z1279 121),Z5717,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z7597,Z2336,Z2336⟩,Z3715⟩,⟨⟨Z649,Z5224,Z649,Z649⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5850 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2613,(R (R Z7828 u44 44) u52 52),Z2613,Z2613⟩,(R (R Z4000 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4532,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5409,Z938,Z938⟩,⟨(R (R Z1976 u110 110) u118 118),Z7004,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u128 Z2913 128)⟩,⟨⟨(R u71 Z362 71),Z4865,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5599 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7379 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3451⟩,⟨⟨Z538,(R (R Z5060 u32 32) u96 96),Z538,Z538⟩,⟨Z1358,(R Z5750 u124 124),Z1358,Z1358⟩,⟨Z2431,(R Z7656 u44 44),Z2431,Z2431⟩,Z3776⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5262,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u36 Z1724 36),Z6751,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2660,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4688 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z5454,Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z7143 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4924 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5617 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2223,(R Z7470 u44 44),Z2223,Z2223⟩,Z3501⟩,⟨⟨Z574,(R (R Z5122 u32 32) u96 96),Z574,Z574⟩,⟨(R u28 Z1403 28),(R Z5781 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u128 Z2486 128),Z7771,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3835⟩,⟨⟨(R u71 Z739 71),(R Z5301 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1773 36),(R Z6794 u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2731,(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4425 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z797,(R (R Z5348 u32 32) u96 96),Z797,Z797⟩,⟨Z1898,(R Z6861 u52 52),Z1898,Z1898⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z295,Z4796,Z295,Z295⟩,⟨(R Z1021 u92 92),(R Z5506 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2082 u100 100),(R Z7225 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z477,(R (R Z4982 u32 32) u96 96),Z477,Z477⟩,⟨(R Z1233 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2291 u124 124),(R Z7551 u82 82),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3620⟩,⟨⟨Z625,Z5204,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z5825,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R Z7801 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4448 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z5390,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6937,Z1925,Z1925⟩,Z2863⟩,⟨⟨(R u71 Z331 71),(R (R Z4834 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,Z5547,Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z7298,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨Z493,(R Z5034 u124 124),Z493,Z493⟩,⟨(R u28 Z1290 28),Z5725,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7603 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3722⟩,⟨⟨Z653,(R (R Z5237 u32 32) u96 96),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5860 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2636 u52 52),Z7834,(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z4020⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4562,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z945,(R Z5415 u124 124),Z945,Z945⟩,⟨(R u7 Z1987 7),Z7028,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u71 Z366 71),Z4876,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5603 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7392 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3456⟩,⟨⟨Z544,(R Z5071 u124 124),Z544,Z544⟩,⟨Z1386,(R Z5759 u124 124),Z1386,Z1386⟩,⟨Z2440,(R (R Z7683 u44 44) u52 52),Z2440,Z2440⟩,Z3789⟩,⟨⟨Z705,Z5274,Z705,Z705⟩,⟨Z1746,Z6757,Z1746,Z1746⟩,Z2664,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4724 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z5461,Z973,Z973⟩,⟨Z2030,Z7164,Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R Z4935 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R Z5621 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,(R Z7486 u52 52),Z2232,Z2232⟩,Z3521⟩,⟨⟨Z581,Z5144,Z581,Z581⟩,⟨(R u28 Z1410 28),Z5790,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u128 Z2497 128),Z7777,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5310 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,Z6807,Z1808,Z1808⟩,Z2757,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4318 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R (R Z5327 u32 32) u96 96),Z758,Z758⟩,⟨Z1817,Z6818,Z1817,Z1817⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z270,Z4747,Z270,Z270⟩,⟨Z982,Z5470,Z982,Z982⟩,⟨(R u36 Z2048 36),(R Z7172 u52 52),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z452,(R (R Z4953 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1207 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2237,(R (R Z7508 u44 44) u82 82),Z2237,Z2237⟩,Z3566⟩,⟨⟨(R Z593 u92 92),(R Z5155 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1459,(R Z5800 u124 124),Z1459,Z1459⟩,⟨Z2507,(R Z7787 u44 44),Z2507,Z2507⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4431 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u96 96),Z5374,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1905,(R Z6876 u52 52),Z1905,Z1905⟩,Z2826⟩,⟨⟨(R u71 Z319 71),Z4807,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R (R Z5514 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u57 Z2093 57),(R Z7261 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3326⟩,⟨⟨Z482,(R (R Z4988 u32 32) u96 96),Z482,Z482⟩,⟨(R u121 Z1265 121),(R (R Z5647 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R (R (R Z7562 u44 44) u52 52) u82 82),Z2310,Z2310⟩,Z3658⟩,⟨⟨Z632,Z5212,Z632,Z632⟩,⟨(R u63 Z1566 63),Z5832,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u54 Z2579 54),(R (R Z7813 u44 44) u52 52),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4458 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z879,Z5397,Z879,Z879⟩,⟨Z1954,(R Z6978 u44 44),Z1954,Z1954⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z336 7),Z4853,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,Z5566,Z1076,Z1076⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7340,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z522,Z5042,Z522,Z522⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5736 u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),(R Z7627 u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3741⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5242 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z6717 u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z7845 u44 44),Z2645,Z2645⟩,Z4060⟩⟩,⟨⟨⟨Z188,Z4610,Z188,Z188⟩,⟨Z954,(R (R Z5435 u32 32) u96 96),Z954,Z954⟩,⟨(R u71 Z2007 71),(R Z7064 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z386,Z4898,Z386,Z386⟩,⟨(R u7 Z1143 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z7453,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3472⟩,⟨⟨(R u28 Z552 28),Z5110,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),Z5770,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2453 u127 127),Z7704,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3809⟩,⟨⟨(R u7 Z719 7),(R Z5283 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),Z6784,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2705,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4370 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),(R (R Z5341 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1831 36),Z6848,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨Z288,Z4764,Z288,Z288⟩,⟨Z1003,Z5477,Z1003,Z1003⟩,⟨Z2070,Z7193,Z2070,Z2070⟩,(R u121 Z3059 121)⟩,⟨⟨Z462,(R (R Z4966 u32 32) u96 96),Z462,Z462⟩,⟨Z1220,(R (R Z5632 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2241,(R (R Z7520 u52 52) u82 82),Z2241,Z2241⟩,Z3589⟩,⟨⟨(R Z597 u92 92),(R Z5188 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5809 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z7791 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4438 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z5379,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z6881 u52 52),Z1914,Z1914⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z324 71),(R (R Z4827 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1054,(R (R Z5518 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z7265,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨Z486,Z5015,Z486,Z486⟩,⟨(R u121 Z1274 121),Z5712,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7579,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z644,Z5219,Z644,Z644⟩,⟨(R Z1600 u96 96),(R Z5841 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7823 u44 44),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z890,Z5404,Z890,Z890⟩,⟨(R Z1973 u118 118),(R Z6990 u52 52),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2910⟩,⟨⟨(R u7 Z343 7),Z4860,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R Z5582 u124 124),Z1088,Z1088⟩,⟨Z2166,(R Z7368 u52 52),Z2166,Z2166⟩,Z3443⟩,⟨⟨Z529,Z5051,Z529,Z529⟩,⟨(R u28 Z1346 28),Z5744,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2413 63),Z7652,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3760⟩,⟨⟨Z683,Z5258,Z683,Z683⟩,⟨Z1706,Z6733,Z1706,Z1706⟩,⟨Z2655,(R (R Z7851 u44 44) u52 52),Z2655,Z2655⟩,Z4082⟩⟩,⟨⟨⟨Z194,Z4659,Z194,Z194⟩,⟨Z966,(R (R Z5439 u32 32) u96 96),Z966,Z966⟩,⟨(R u71 Z2016 71),(R Z7092 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),Z4915,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5613 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,Z7458,Z2220,Z2220⟩,Z3495⟩,⟨⟨(R u28 Z560 28),(R (R Z5119 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1397 28),(R Z5777 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7729 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3825⟩,⟨⟨(R u7 Z725 7),(R Z5296 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),(R Z6789 u44 44),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2718 u100 100) u124 124),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4396,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,(R (R Z5345 u32 32) u96 96),Z788,Z788⟩,⟨Z1871,Z6853,Z1871,Z1871⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨Z292,(R (R Z4786 u32 32) u96 96),Z292,Z292⟩,⟨(R (R Z1018 u82 82) u92 92),Z5485,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R Z2078 u100 100),Z7218,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u63 Z3231 63)⟩,⟨⟨Z472,(R Z4977 u124 124),Z472,Z472⟩,⟨(R Z1229 u96 96),(R (R (R Z5636 u32 32) u96 96) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2281,(R (R Z7537 u52 52) u82 82),Z2281,Z2281⟩,Z3595⟩,⟨⟨Z615,Z5199,Z615,Z615⟩,⟨Z1490,Z5819,Z1490,Z1490⟩,⟨(R u121 Z2547 121),Z7795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4445 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5384,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R Z6928 u44 44),Z1922,Z1922⟩,Z2855⟩,⟨⟨(R u71 Z328 71),(R (R Z4831 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1062,Z5542,Z1062,Z1062⟩,⟨(R u121 Z2123 121),(R Z7287 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨Z490,Z5025,Z490,Z490⟩,⟨(R u121 Z1280 121),Z5721,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z7598,Z2339,Z2339⟩,Z3716⟩,⟨⟨Z650,Z5232,Z650,Z650⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5855 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2632,(R Z7829 u44 44),Z2632,Z2632⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5410 u124 124),Z940,Z940⟩,⟨Z1977,(R Z7005 u44 44),Z1977,Z1977⟩,(R u128 Z2921 128)⟩,⟨⟨(R u71 Z363 71),(R Z4866 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5600 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7384 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3452⟩,⟨⟨Z540,Z5062,Z540,Z540⟩,⟨Z1378,Z5753,Z1378,Z1378⟩,⟨Z2432,(R Z7658 u52 52),Z2432,Z2432⟩,Z3780⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5264,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1726 36),Z6753,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2661,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4698,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z970,Z5455,Z970,Z970⟩,⟨(R u71 Z2022 71),Z7149,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4926,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z5618 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,(R Z7483 u44 44),Z2224,Z2224⟩,Z3503⟩,⟨⟨Z576,(R (R Z5123 u32 32) u96 96),Z576,Z576⟩,⟨(R u28 Z1404 28),Z5783,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2487,(R Z7772 u44 44),Z2487,Z2487⟩,Z3837⟩,⟨⟨(R u71 Z740 71),(R Z5305 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1802,(R Z6795 u82 82),Z1802,Z1802⟩,Z2735,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4426 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R (R Z5349 u32 32) u96 96),Z799,Z799⟩,⟨Z1899,(R Z6865 u44 44),Z1899,Z1899⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨Z296,(R Z4797 u124 124),Z296,Z296⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5510 u32 32) u96 96),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z2083,Z7232,Z2083,Z2083⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z478,(R (R Z4983 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1234 u96 96),(R (R (R Z5641 u32 32) u96 96) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7552 u82 82),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3652⟩,⟨⟨Z626,Z5205,Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5826 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2556,(R Z7808 u44 44),Z2556,Z2556⟩,Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4450 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z859 u82 82),Z5391,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1928,(R (R Z6955 u44 44) u82 82),Z1928,Z1928⟩,Z2864⟩,⟨⟨(R u71 Z332 71),(R (R Z4835 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,Z5548,Z1072,Z1072⟩,⟨Z2131,(R Z7303 u44 44),Z2131,Z2131⟩,Z3386⟩,⟨⟨Z503,Z5036,Z503,Z503⟩,⟨(R u28 Z1291 28),Z5726,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7604,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3733⟩,⟨⟨Z654,(R (R Z5238 u32 32) u96 96),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5863,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),(R (R Z7838 u44 44) u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4024⟩⟩,⟨⟨⟨Z162,Z4567,Z162,Z162⟩,⟨Z947,(R (R Z5418 u32 32) u96 96),Z947,Z947⟩,⟨(R u7 Z1990 7),(R Z7031 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u71 Z367 71),Z4886,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R (R Z5604 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2189,(R (R Z7393 u44 44) u52 52),Z2189,Z2189⟩,Z3458⟩,⟨⟨Z545,(R (R Z5075 u32 32) u96 96),Z545,Z545⟩,⟨Z1387,Z5761,Z1387,Z1387⟩,⟨(R Z2448 u127 127),(R Z7685 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3803⟩,⟨⟨(R u7 Z707 7),(R Z5275 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,Z6759,Z1755,Z1755⟩,Z2665,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4733,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),Z5464,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2035 36),(R Z7167 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4939 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R Z5622 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R Z7490 u82 82),Z2233,Z2233⟩,Z3522⟩,⟨⟨Z583,Z5145,Z583,Z583⟩,⟨(R u28 Z1414 28),Z5792,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2498,(R Z7778 u44 44),Z2498,Z2498⟩,Z3858⟩,⟨⟨(R u71 Z748 71),(R (R Z5314 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u100 100),Z6809,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2758,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4320 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z762,Z5330,Z762,Z762⟩,⟨(R u36 Z1819 36),Z6830,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z285,Z4748,Z285,Z285⟩,⟨(R u28 Z984 28),Z5473,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z2049 36),Z7173,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u57 Z3032 57)⟩,⟨⟨Z453,Z4959,Z453,Z453⟩,⟨Z1209,(R (R Z5628 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2238,(R (R Z7510 u52 52) u82 82),Z2238,Z2238⟩,Z3570⟩,⟨⟨Z594,(R Z5176 u124 124),Z594,Z594⟩,⟨Z1461,Z5804,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7788,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4432 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z809 u96 96),Z5376,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1908,(R Z6878 u44 44),Z1908,Z1908⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 Z320 71),(R Z4811 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1050,(R (R Z5515 u32 32) u96 96),Z1050,Z1050⟩,⟨(R u57 Z2095 57),Z7262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨Z483,(R (R (R Z4989 u32 32) u96 96) u124 124),Z483,Z483⟩,⟨(R u121 Z1268 121),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7563 u44 44) u82 82),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3668⟩,⟨⟨Z635,Z5214,Z635,Z635⟩,⟨(R u63 Z1568 63),(R Z5833 u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7814 u44 44),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3974⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4459 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z882,Z5398,Z882,Z882⟩,⟨Z1957,Z6979,Z1957,Z1957⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z339 7),Z4855,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z5567,Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),Z7362,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨Z523,Z5044,Z523,Z523⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5740,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2406,(R (R Z7628 u44 44) u52 52),Z2406,Z2406⟩,Z3756⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5243 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6719,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z7846 u52 52),Z2646,Z2646⟩,Z4064⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4635,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,(R (R Z5436 u32 32) u96 96),Z958,Z958⟩,⟨(R u71 Z2010 71),Z7073,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z387,(R Z4899 u124 124),Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2214 u44 44),Z7454,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3488⟩,⟨⟨(R u28 Z554 28),(R (R Z5116 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1392 u92 92),Z5774,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,(R Z7708 u44 44),Z2454,Z2454⟩,Z3817⟩,⟨⟨(R u7 Z720 7),Z5286,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6785,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2713 u100 100) u124 124),(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4371 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R (R Z5342 u32 32) u96 96),Z780,Z780⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6849,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨Z289,(R (R Z4771 u32 32) u96 96),Z289,Z289⟩,⟨Z1006,(R Z5479 u124 124),Z1006,Z1006⟩,⟨Z2071,(R Z7198 u44 44),Z2071,Z2071⟩,(R u121 Z3060 121)⟩,⟨⟨Z467,Z4972,Z467,Z467⟩,⟨Z1221,(R (R Z5633 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2269,(R Z7531 u82 82),Z2269,Z2269⟩,Z3591⟩,⟨⟨(R Z598 u92 92),(R (R Z5195 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1484,(R Z5812 u124 124),Z1484,Z1484⟩,⟨(R u121 Z2541 121),(R (R Z7792 u44 44) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4440 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z5380 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,Z6892,Z1919,Z1919⟩,Z2848⟩,⟨⟨(R u71 Z325 71),(R (R Z4828 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1056,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z7267,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨Z487,Z5017,Z487,Z487⟩,⟨(R u121 Z1276 121),Z5714,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z7584 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3712⟩,⟨⟨Z646,(R Z5220 u124 124),Z646,Z646⟩,⟨(R (R Z1601 u96 96) u127 127),Z5844,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7825 u52 52),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5405,Z917,Z917⟩,⟨(R (R Z1974 u110 110) u118 118),Z7001,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2911⟩,⟨⟨(R u7 Z344 7),Z4861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u54 Z1095 54),(R Z5584 u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2171,Z7369,Z2171,Z2171⟩,Z3445⟩,⟨⟨Z531,(R Z5052 u124 124),Z531,Z531⟩,⟨(R u28 Z1347 28),Z5747,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2420 63),Z7654,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3762⟩,⟨⟨Z689,Z5259,Z689,Z689⟩,⟨Z1712,(R Z6744 u44 44),Z1712,Z1712⟩,Z2658,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4662,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z967,(R (R Z5440 u32 32) u96 96),Z967,Z967⟩,⟨(R u71 Z2018 71),(R (R Z7093 u52 52) u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),Z4918,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5614 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,(R Z7459 u52 52),Z2221,Z2221⟩,Z3498⟩,⟨⟨(R u28 Z563 28),(R (R Z5120 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z5779,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7769,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u71 Z733 71),Z5299,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z6790,Z1765,Z1765⟩,Z2719,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,(R (R Z5346 u32 32) u96 96),Z791,Z791⟩,⟨Z1879,Z6855,Z1879,Z1879⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z293,Z4790,Z293,Z293⟩,⟨(R Z1019 u82 82),(R Z5501 u124 124),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R Z2079 u100 100),Z7221,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z473,(R (R Z4980 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1230 u96 96),(R (R Z5638 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7538 u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3596⟩,⟨⟨Z620,Z5202,Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z5820,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7796 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4446 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z5385,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z6929,Z1923,Z1923⟩,Z2857⟩,⟨⟨(R u71 Z329 71),(R (R Z4832 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1064,Z5545,Z1064,Z1064⟩,⟨(R u121 Z2125 121),(R (R Z7288 u44 44) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z491,Z5026,Z491,Z491⟩,⟨Z1282,Z5722,Z1282,Z1282⟩,⟨(R (R Z2342 u110 110) u125 125),Z7599,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3718⟩,⟨⟨Z651,(R Z5233 u124 124),Z651,Z651⟩,⟨(R Z1605 u127 127),Z5857,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2634 u52 52),(R Z7830 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4544,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z5412,Z942,Z942⟩,⟨(R u7 Z1981 7),(R Z7007 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u128 Z2922 128)⟩,⟨⟨(R u71 Z364 71),Z4868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5601 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2186 u122 122),Z7385,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3454⟩,⟨⟨Z541,Z5069,Z541,Z541⟩,⟨Z1384,Z5754,Z1384,Z1384⟩,⟨Z2434,Z7659,Z2434,Z2434⟩,Z3784⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5265,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1743,Z6755,Z1743,Z1743⟩,Z2662,Z4108⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4712,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z5456,Z971,Z971⟩,⟨(R u71 Z2023 71),Z7160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),Z4928,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R Z5619 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,(R (R Z7484 u44 44) u52 52),Z2228,Z2228⟩,Z3505⟩,⟨⟨Z577,(R (R Z5124 u32 32) u96 96),Z577,Z577⟩,⟨(R u28 Z1408 28),(R Z5784 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u128 Z2488 128),(R Z7774 u52 52),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3839⟩,⟨⟨(R u71 Z742 71),Z5307,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1803,(R Z6801 u82 82),Z1803,Z1803⟩,Z2738,(R (R Z4264 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4427 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z802,(R (R (R Z5350 u32 32) u96 96) u124 124),Z802,Z802⟩,⟨Z1900,(R Z6867 u52 52),Z1900,Z1900⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z298,(R (R Z4800 u32 32) u96 96),Z298,Z298⟩,⟨Z1023,(R (R Z5511 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7258,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z479,(R (R Z4985 u32 32) u96 96),Z479,Z479⟩,⟨Z1235,(R (R Z5643 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z7557 u44 44) u82 82),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3653⟩,⟨⟨Z628,(R Z5206 u124 124),Z628,Z628⟩,⟨(R Z1499 u125 125),Z5828,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z7810 u52 52),Z2560,Z2560⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4452 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z5392,Z873,Z873⟩,⟨Z1937,(R (R Z6957 u52 52) u82 82),Z1937,Z1937⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1073,Z5551,Z1073,Z1073⟩,⟨Z2136,Z7323,Z2136,Z2136⟩,Z3388⟩,⟨⟨Z514,Z5037,Z514,Z514⟩,⟨(R u28 Z1302 28),Z5728,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2347 u125 125),(R Z7608 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3735⟩,⟨⟨Z657,(R (R Z5239 u32 32) u96 96),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5864 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),(R Z7840 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4030⟩⟩,⟨⟨⟨Z179,Z4574,Z179,Z179⟩,⟨Z948,(R (R Z5432 u32 32) u96 96),Z948,Z948⟩,⟨(R u7 Z1993 7),(R (R Z7032 u44 44) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),Z4890,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,(R Z7394 u44 44),Z2200,Z2200⟩,Z3469⟩,⟨⟨Z546,(R (R Z5089 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1388 u92 92),Z5763,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2450 u127 127),Z7686,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3805⟩,⟨⟨(R u7 Z710 7),Z5277,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z6760 u44 44),Z1756,Z1756⟩,Z2693,(R Z4184 u124 124)⟩⟩,⟨⟨⟨Z247,Z4736,Z247,Z247⟩,⟨Z976,Z5465,Z976,Z976⟩,⟨(R u36 Z2041 36),(R Z7169 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z4944,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,(R Z7492 u82 82),Z2234,Z2234⟩,Z3545⟩,⟨⟨Z585,(R Z5146 u124 124),Z585,Z585⟩,⟨(R (R u28 Z1415 28) u32 32),Z5793,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u128 Z2499 128),Z7779,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3859⟩,⟨⟨(R u71 Z749 71),Z5317,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),Z6813,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2761,Z4298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31571 ok31571)
