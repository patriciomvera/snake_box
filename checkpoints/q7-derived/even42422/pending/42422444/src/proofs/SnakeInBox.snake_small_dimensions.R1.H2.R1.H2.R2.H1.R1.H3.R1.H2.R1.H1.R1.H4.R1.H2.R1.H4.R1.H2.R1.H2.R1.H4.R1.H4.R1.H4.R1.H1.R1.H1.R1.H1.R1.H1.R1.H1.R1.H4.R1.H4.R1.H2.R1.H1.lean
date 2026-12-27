import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s40245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 7969786158045244817434) (lf 90117)) (node (lf 8265006124671624773776) (lf 1117009265149542484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197630113) (lf 123157785346106) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777063) (lf 855777391849848840) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 3277145) (lf 7674638258362913259556) (lf 1663115)) (node (lf 102815948431523) (lf 10469408796) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712331) (lf 16643981384) (lf 1712331) (lf 1712331)) (node (lf 1941739) (lf 8191029985643268849676) (lf 1941739) (lf 1941739))) (node (node (lf 10134659219) (lf 774704906874748956) (lf 7453376415266868084784) (lf 10134659219)) (node (lf 12819226791) (lf 1144030862041055272) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 139653412798566) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 6493929535256949604372) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164982626875817996) (lf 102258474123275) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105016045559963) (lf 139649520484396) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555800609) (lf 891794094777597960) (lf 53332555800609) (lf 53332555800609)) (node (lf 3252619) (lf 6125039690877872898070) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597573) (lf 3424565) (lf 7305649331493499338784) (lf 1597573)) (node (lf 1351717) (lf 1053965467167572064) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 954868679890862144) (lf 15235375299) (lf 15235375299)) (node (lf 1908841) (lf 114361557975048) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 3424615) (lf 8191327236412815376420) (lf 385041)) (node (lf 59926403964965) (lf 8412724189696705167388) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 6493992581253686394892) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295408787) (lf 10470121500) (lf 936857586492899398) (lf 14295408787)) (node (lf 105564995960976) (lf 17046683688) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 1103463281961631756) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 7674566191972782178324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 846764701413179532) (lf 1138740) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559197) (lf 1008922871206674484) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 999881586956746760) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 936849888300892192) (lf 1409392645)) (node (lf 125355869642884) (lf 15435874315) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 9371972915721065496640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644907238) (lf 999910174259494920) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695883) (lf 3506547) (lf 1071957877524906022) (lf 1695883)) (node (lf 103915460059277) (lf 1116987273641295912) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1053967664244621398) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 8560054939110678544396) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 5771689995) (lf 1071984267011932264) (lf 12416458903)) (node (lf 12416606359) (lf 1008900880974020652) (lf 12416606359) (lf 12416606359)) (node (lf 14899888330) (lf 134704134553680) (lf 14899888330) (lf 14899888330)) (node (lf 2007229) (lf 7305676346494193844244) (lf 2007229) (lf 2007229))) (node (node (lf 10671579287) (lf 1144016568389681163) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 1035953265466703924) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 855771894291628040) (lf 15504007331) (lf 15504007331)) (node (lf 3211543) (lf 7674737329858134196246) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3342667) (lf 8781695102167609573408) (lf 1630343)) (node (lf 57727649128487) (lf 1026906483658653724) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852041) (lf 126450683002952) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245291) (lf 828743704692031500) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288604689) (lf 3506557) (lf 7969786166841337839658) (lf 3288604689)) (node (lf 3288719399) (lf 1026926274868150312) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 9371972933313251541088) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674701295563557027852) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 94567060111404) (lf 8191291228506517274698) (lf 102815008792731)) (node (lf 1107989974287270038) (lf 8634085127377715462188) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12913288357932668928030) (lf 765688905285599240) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1153061708850118878) (lf 8560181044298291658772) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10625756967207516225552) (lf 125353654517832) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1441187619047604256) (lf 102260353335354) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906709733) (lf 972867685371379720) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8560009910810986151962) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3309867) (lf 999900282681540634) (lf 548871)) (node (lf 2886000675) (lf 123154631229526) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595480224) (lf 125356808634426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 1071950177184858120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 3342687) (lf 855785095276511268) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 864776895194464284) (lf 129204361715875) (lf 129204361715875)) (node (lf 15906463885) (lf 1026937269984608340) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 828747003226963980) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 837755296490422283) (lf 8560181059691454447664) (lf 10403111059)) (node (lf 35737416622121) (lf 1026943867054456872) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 9372063010803357253738) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 8559964871516177481748) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223397517) (lf 9060286516) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 1053944574500094004) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738600517664) (lf 999880487445102600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 7969714098252183502870) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3359035) (lf 7305658338692754096160) (lf 1597575)) (node (lf 55528357437477) (lf 1117015861950873696) (lf 55528357437477) (lf 55528357437477)) (node (lf 1876181) (lf 116561118134336) (lf 1876181) (lf 1876181)) (node (lf 66527500755017) (lf 130854232637448) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385031) (lf 3457387) (lf 7305703377987562766374) (lf 385031)) (node (lf 59926403915789) (lf 126454307012636) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 9150639019429028773972) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 7969732107153134878732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 94567328481320) (lf 1071965575314260038) (lf 14295408773)) (node (lf 3557187603) (lf 1008900880973856812) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 1103490770289606676) (lf 66526426865737) (lf 66526426865737)) (node (lf 9187586568371679461560) (lf 6125057704176870785044) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128799) (lf 139647305891892) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 14227767348) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564843680) (lf 747682203089190920) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293453) (lf 828759098526138390) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 7305766425083811184672) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1144040758518464614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 9150639008433912496192) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030211084363) (lf 1044949469739221000) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433759) (lf 3424633) (lf 7674737338654227218470) (lf 1433759)) (node (lf 103915728511117) (lf 123151745187880) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252492816) (lf 1117019159478976598) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 14563942549) (lf 126452897726504) (lf 8560262132181328658494) (lf 14563942549)) (node (lf 12416508055) (lf 8265096202707324796972) (lf 12416508055) (lf 12416508055)) (node (lf 122059885199514) (lf 1103500669249847366) (lf 122059885199514) (lf 122059885199514)) (node (lf 69826438225983) (lf 7453277320681902964756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 1008911878707740736) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 15435874356) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 972865486348091400) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 7674755344256643710998) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 7674593222366639472676) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 774704901304713244) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 139646433149000) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 129207851638955) (lf 7674512144379207122956) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 3408255) (lf 972878685991010346) (lf 11879456909)) (node (lf 4228243499) (lf 5771952168) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 136354475212896) (lf 48933972369429) (lf 48933972369429)) (node (lf 958565) (lf 7969885229540465754124) (lf 958565) (lf 958565))) (node (node (lf 12550643867) (lf 954857684640038923) (lf 8560262142076933308496) (lf 12550643867)) (node (lf 1581241) (lf 8486529189186280128556) (lf 1581241) (lf 1581241)) (node (lf 17114603743) (lf 909804095508938760) (lf 17114603743) (lf 17114603743)) (node (lf 17249067257) (lf 7969930269934786052116) (lf 17249067257) (lf 17249067257))) (node (node (lf 12953329823) (lf 589835) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 954865381355978810) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616135) (lf 792724797103849480) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277089) (lf 6272640667264605274138) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3506477) (lf 7969903251635556663322) (lf 286739)) (node (lf 12013838499) (lf 704523) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 9371999934020294885434) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 909823886718533640) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537279629) (lf 3490145) (lf 1044936279626416164) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 1008892084880998428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1941645) (lf 1144030862041071700) (lf 1941645) (lf 1941645)) (node (lf 61030076833839) (lf 6125039685380314759180) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 85770967367708) (lf 8191327243009885143088) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 1144037459110920232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 134700106678280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164312) (lf 7453178241490100633620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103914386186381) (lf 5771788299) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 1008911876090232884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490649) (lf 738672804676943880) (lf 141302345490649) (lf 141302345490649)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3506491) (lf 7305676353091263610912) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1035953267949748324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358554235012) (lf 1116998268757917760) (lf 125358554235012) (lf 125358554235012)) (node (lf 66527500738601) (lf 909835981346619400) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 3244399) (lf 8781442903887011250214) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 9372062967922403770396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 9372062998708729348180) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 7305658327697637818380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1252017190627065862) (lf 105562176487464) (lf 972891881070067792) (lf 1252017190627065862)) (node (lf 12550824099) (lf 8633913990591875072044) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1103490771094913056) (lf 15101272277) (lf 15101272277)) (node (lf 1007725) (lf 7674584206371291693076) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 1026922976333217803) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705567) (lf 128649974693940) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 891797393312530440) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 8191147084731138834454) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3260743) (lf 8191246169420499304480) (lf 1351813)) (node (lf 127005338427555) (lf 16644104312) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035941177349128326) (lf 116554004594760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 1071984262045827080) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 3539321) (lf 7674755353052736733222) (lf 1187857)) (node (lf 6936768500368374268044) (lf 954865381221548072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 1144042956669141078) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 891813890684928012) (lf 2023669) (lf 2023669))) (node (node (lf 118757994446996) (lf 1105960) (lf 7969930297422576746566) (lf 118757994446996)) (node (lf 12819259543) (lf 116559775957036) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 1103509466550960216) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 936849887495585812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528793629) (lf 1035933476740448320) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 16643981364) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777378) (lf 747687700647411720) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3277083) (lf 8560262110191096102934) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3473749) (lf 828755800930730020) (lf 1138699)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 1117015860944044104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1062978719843958954) (lf 8781316788803793485836) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 3539327) (lf 855785096081817648) (lf 14027202705)) (node (lf 7449600047) (lf 589864) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 9371981942711529554020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007269) (lf 8191291194421656813580) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 1035922481355735084) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9371972904725949218860) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 1044912086343319560) (lf 17114587343) (lf 17114587343)) (node (lf 17249018049) (lf 8560262109091584475156) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813469) (lf 116557561380948) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744817) (lf 8634031091878768312378) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798918) (lf 909818389160312840) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 7674593216869081333786) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 6272631663363885400096) (lf 1106053)) (node (lf 15235080355) (lf 139647037456470) (lf 15235080355) (lf 15235080355)) (node (lf 1859779) (lf 105558888218688) (lf 1859779) (lf 1859779)) (node (lf 8781695141208057757862) (lf 1071953475719790600) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988677) (lf 3424613) (lf 7969885242734605287460) (lf 11610988677)) (node (lf 1417261) (lf 1008892084881113116) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9371954912317672259668) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 7305631306099873546252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190509587) (lf 1026906486007955484) (lf 936853188446388286) (lf 46731190509587)) (node (lf 864788446912544912) (lf 1144040757645852712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 134703462531080) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956300009) (lf 6272613642368306118676) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 720662262378037388) (lf 125353654517812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559227) (lf 123151745351732) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490593) (lf 101165136265224) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227913) (lf 8191093041535610290198) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3277119) (lf 7674638256163890004000) (lf 1089541)) (node (lf 125355869642914) (lf 1117018060974129252) (lf 125355869642914) (lf 125355869642914)) (node (lf 47834058006599) (lf 9150593972437638709312) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093924) (lf 1044943972181000200) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433745) (lf 3342703) (lf 936849888703545382) (lf 1433745)) (node (lf 130304007577771) (lf 94563771711528) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 15033172054) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 8191102043237306908684) (lf 1007733) (lf 1007733))) (node (node (lf 1237139) (lf 9328721960) (lf 999917876880851032) (lf 1237139)) (node (lf 11363716796102272647188) (lf 105564659515436) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005387) (lf 134702523793446) (lf 14967005387) (lf 14967005387)) (node (lf 2105589) (lf 7305658332095684329492) (lf 2105589) (lf 2105589))) (node (node (lf 10805829787) (lf 1053944576715079738) (lf 10805829787) (lf 10805829787)) (node (lf 12953575611) (lf 1053965465221333044) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 738678302235164680) (lf 15369789635) (lf 15369789635)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3162443) (lf 7969930276531855818784) (lf 319495)) (node (lf 26940786663461) (lf 774704900767809564) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745223) (lf 14227767368) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261412394) (lf 6051198665889813790732) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 3391869) (lf 8191327237512327004198) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1116994970222805032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 8486529217773582450784) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 999900281742016524) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 136348770959400) (lf 8781623065464292442182) (lf 1269787)) (node (lf 16577454231) (lf 1053936877918928940) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701903) (lf 693631310173929480) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204310388959) (lf 7453376399873705295892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 53330676293661) (lf 1144019866924613643) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 8265006138411358617658) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418583777316) (lf 855774093314916360) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3391773) (lf 6272613645666841002010) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614411) (lf 3408215) (lf 828759099465662500) (lf 614411)) (node (lf 90068884532267569981440010) (lf 8633850931400998748188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772246211) (lf 15435874376) (lf 15772246211) (lf 15772246211)) (node (lf 7315742765) (lf 7305586270103599759372) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812111379) (lf 9060401163) (lf 972878686393663536) (lf 1812111379)) (node (lf 16040468655) (lf 1035944469373550632) (lf 16040468655) (lf 16040468655)) (node (lf 14564368595) (lf 136354743648356) (lf 14564368595) (lf 14564368595)) (node (lf 8121147495) (lf 8560262104693537964044) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069845) (lf 11543863340) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751532957909018) (lf 128654404042796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051161) (lf 747678904554258440) (lf 53332690051161) (lf 53332690051161)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075))) (node (node (lf 12953329809) (lf 14228185172) (lf 12953329809) (lf 12953329809)) (node (lf 106115557105825) (lf 1026922976333447226) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608643271) (lf 1044926379994693640) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260711) (lf 7305676349792728727578) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 891813891624452122) (lf 155653)) (node (lf 1335331) (lf 1144030862041055243) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 9150593969139103825978) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805324288199) (lf 891806189405683720) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 3211615) (lf 7969786163542802956324) (lf 1155085)) (node (lf 129204227498147) (lf 8412553052910864777244) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027415693) (lf 17046683720) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 8559964867118130970636) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 774704900767711243) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 16040452263) (lf 123151745466408) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 9372063008604333998182) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 7305586274501646270484) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164980977407000588) (lf 105562176487476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 9372062976718496792620) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555735073) (lf 909808493555515400) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260675) (lf 6493974572352735019030) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138823) (lf 3473717) (lf 7674584212968361459744) (lf 1138823)) (node (lf 29139809902627) (lf 15033491552) (lf 29139809902627) (lf 29139809902627)) (node (lf 1745091) (lf 8265096213702441074752) (lf 1745091) (lf 1745091)) (node (lf 66527500755045) (lf 118759604551688) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 3457383) (lf 8781695104366632828964) (lf 647185)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 9371972926716181774420) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 828752500785184780) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670547) (lf 1116978478555529244) (lf 972886383511928902) (lf 117108525670547)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882121) (lf 666609718919331852) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360920) (lf 8191075026037589147668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 136348502523956) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1026937269984591924) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1044917583901540360) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195149) (lf 8191102048734865047574) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 972878685319921696) (lf 2483134469)) (node (lf 1368103) (lf 15436177510) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 126456722931776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16644907236) (lf 1044946171204288520) (lf 16644907236) (lf 16644907236))) (node (node (lf 1302663) (lf 3252619) (lf 7305766428382346068006) (lf 1302663)) (node (lf 103915728511141) (lf 1144008871808172072) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 15301640278) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007715) (lf 828759097855049740) (lf 1007715) (lf 1007715))) (node (node (lf 14563942551) (lf 123154362794024) (lf 7969885257028256448574) (lf 14563942551)) (node (lf 12819308711) (lf 11543314476) (lf 12819308711) (lf 12819308711)) (node (lf 14899888282) (lf 134705745166440) (lf 14899888282) (lf 14899888282)) (node (lf 1941693) (lf 7674611227969055965204) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 1144016569262653498) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 15301640244) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442819) (lf 891800691847462920) (lf 15772442819) (lf 15772442819)) (node (lf 3227927) (lf 7969885235038023893014) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40134925950981) (lf 3178833) (lf 6494001601647080685604) (lf 40134925950981)) (node (lf 57727112241161) (lf 1053928081825529884) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 128649974693960) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962059) (lf 7010429357724455305228) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 3539325) (lf 8560081977201117233194) (lf 5436088337)) (node (lf 4228259887) (lf 12885426216) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 126458870415456) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 8191210129628363997196) (lf 1728691) (lf 1728691))) (node (node (lf 10671595675) (lf 94561490010123) (lf 8560226109981379395658) (lf 10671595675)) (node (lf 1107986675349635222) (lf 123156845821996) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 105785658228184424395685918) (lf 792710503452475400) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153061708850118846) (lf 7674755343157132083220) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805829789) (lf 126452897726536) (lf 10805829789) (lf 10805829789)) (node (lf 175926222913568) (lf 1008908577555415098) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638241445) (lf 1044925280483049480) (lf 15638241445) (lf 15638241445)) (node (lf 3178785) (lf 6493992588950267789338) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 7453340374375221149722) (lf 155659)) (node (lf 6644097059) (lf 125351037157387) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933327044768) (lf 9371972912422530613306) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526567) (lf 101166881308680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 891813892295540772) (lf 9887652997285959254020)) (node (lf 129205167055019) (lf 864776896133988380) (lf 129205167055019) (lf 129205167055019)) (node (lf 1941713) (lf 1053958868151484500) (lf 1941713) (lf 1941713)) (node (lf 1957999) (lf 7010456379322219577356) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 864776894657298443) (lf 7674755358550294872112) (lf 12013723795)) (node (lf 35737416605737) (lf 1035951066443415592) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 139654620758136) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 6272586620770541846548) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638235) (lf 9328721972) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911211163) (lf 12482723892) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738332016672) (lf 1044916484389896200) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326211) (lf 8191075027137100775446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7674593220167616217120) (lf 1204363)) (node (lf 29139809902597) (lf 1117015862219309152) (lf 29139809902597) (lf 29139809902597)) (node (lf 1745029) (lf 1008911876090413120) (lf 1745029) (lf 1745029)) (node (lf 66527500754985) (lf 891817184522125320) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 3539307) (lf 7674638259462424887334) (lf 385055)) (node (lf 11068262641749675245580) (lf 128653330300956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 9371999948313946046548) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 8560027917512914272268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 3489988619) (lf 936859785516154954) (lf 117108525670533)) (node (lf 1532083) (lf 11543150636) (lf 1532083) (lf 1532083)) (node (lf 66526963769417) (lf 1103509461987557396) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 6493992585651732906004) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 864793387331960843) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 1117009263874179124) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214162190496) (lf 765696601867108360) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326221) (lf 7305703369191469744150) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3162439) (lf 8560145022098342395936) (lf 1155205)) (node (lf 10847144907794660253702) (lf 15704580202) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113263053914246) (lf 136352327729216) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030211084331) (lf 999917870841004040) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695903) (lf 3449251) (lf 7969885243834116915238) (lf 1695903)) (node (lf 130304007577741) (lf 426024) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076880) (lf 1144040757645852758) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 811059) (lf 7969786150348663422988) (lf 811059) (lf 811059))) (node (node (lf 14564139157) (lf 126453166161960) (lf 7969903275824812474438) (lf 14564139157)) (node (lf 16577405095) (lf 8412670155297269645356) (lf 16577405095) (lf 16577405095)) (node (lf 6510321749) (lf 972886379418288198) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 7674638249566820237332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966841503) (lf 1008911876090232843) (lf 14966841503) (lf 14966841503)) (node (lf 17114325179) (lf 15704342580) (lf 17114325179) (lf 17114325179)) (node (lf 57731139264549) (lf 999887084514967560) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162395) (lf 7969930271034297679894) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 7969741127546529169444) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 6862963500321660567580) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098593320968) (lf 1035951066443415624) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1071986469458690250) (lf 7969660049559096819724) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940557) (lf 3441023) (lf 1044936280029069354) (lf 14026940557)) (node (lf 7449468971) (lf 123151745351720) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 139653010145376) (lf 51132995624981) (lf 51132995624981)) (node (lf 958549) (lf 8191246158425383026700) (lf 958549) (lf 958549))) (node (node (lf 12550660251) (lf 94567060389932) (lf 8560289168072744091736) (lf 12550660251)) (node (lf 16711688377) (lf 8634103141776224976940) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 936825693675814920) (lf 15101321375) (lf 15101321375)) (node (lf 17249067233) (lf 8191291198819703324692) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100813471) (lf 1138760) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389105) (lf 8265096210403906191418) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 101166210138120) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326241) (lf 828753601236353050) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 8191264180520473935898) (lf 548883)) (node (lf 15235063971) (lf 1138774) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 136351925076026) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 936845484885409800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611021453) (lf 3514795) (lf 1071957877390688292) (lf 11611021453)) (node (lf 8633913991695816810634) (lf 10469572636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129756332376204) (lf 8412724220483030745172) (lf 129756332376204) (lf 129756332376204)) (node (lf 69826438324303) (lf 6272613637970259607564) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 85771235803164) (lf 8560262124484747264048) (lf 7748434236364146507923)) (node (lf 11215908654132681310224) (lf 15301640232) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511405016791359471638) (lf 81372115009544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988264583272) (lf 7674539170375017906196) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223348365) (lf 123154362794036) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844155546) (lf 1026926274868150324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025179297) (lf 747680004065902600) (lf 123710025179297) (lf 123710025179297)) (node (lf 3383707) (lf 7305649325995941199894) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3522875) (lf 8560054950105794822176) (lf 1597587)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 936857579513495560) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187979) (lf 3260783) (lf 855785095410728998) (lf 1187979)) (node (lf 97318390292645) (lf 837764092583575592) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1026943867054456918) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696787118) (lf 7453232280287582666764) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10256777031044682629126) (lf 105557411561483) (lf 999913478834339920) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 102266124582956) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 1103509462792863776) (lf 16711885013) (lf 16711885013)) (node (lf 1007709) (lf 8191093040436098662420) (lf 1007709) (lf 1007709))) (node (node (lf 4228112407) (lf 1026922978950807610) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 704564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 909811792090447880) (lf 7181492323) (lf 7181492323)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8560181050895361425440) (lf 1105927)) (node (lf 15503515811) (lf 16643981323) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852103) (lf 1008922871206674504) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 3187075) (lf 7969930279830390702118) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 1008908577555300392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329751184) (lf 16643981398) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007267) (lf 909828289194442764) (lf 2007267) (lf 2007267))) (node (node (lf 118759605059732) (lf 327691) (lf 8560226107782356140102) (lf 118759605059732)) (node (lf 12013854871) (lf 9150539918246993887276) (lf 12013854871) (lf 12013854871)) (node (lf 53332690001999) (lf 1103509466953613406) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358953183) (lf 1071957876316946452) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 53330676293663) (lf 12886007872) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 17046683700) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 765702099425329160) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293467) (lf 8560289131788860375062) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3490133) (lf 7305676355290286866468) (lf 106507)) (node (lf 58827831877675) (lf 774704903586414620) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 1144037459110920264) (lf 1695947) (lf 1695947)) (node (lf 1071985919098699946) (lf 5903633720499123699724) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 936845490254913676) (lf 9060024331) (lf 891813893100847152) (lf 936845490254913676)) (node (lf 11879702699) (lf 116554004594728) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623764) (lf 128658162139236) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007253) (lf 8560226075896518934540) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 1035922481624170540) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8634112148975479734316) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587295) (lf 675621309442588680) (lf 17114587295) (lf 17114587295)) (node (lf 17248821441) (lf 8560289130689348747284) (lf 17248821441) (lf 17248821441))) (node (node (lf 106113677893777) (lf 1008922874092453972) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 116560715481146) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798886) (lf 936839987327189000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 7969741122048971030554) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 6493992592248802672672) (lf 1138821)) (node (lf 12013887651) (lf 139646433148939) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1008911876090298432) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 104465953177608) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11611119757) (lf 3457381) (lf 8560181053094384680996) (lf 11611119757)) (node (lf 26941055131685) (lf 1026906483659030556) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8486529211176512684116) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 7453205258689818394636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 1053928083772227612) (lf 972881985465417790) (lf 46732801187861)) (node (lf 105564995961004) (lf 15704342568) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106603593) (lf 134704670638088) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456473) (lf 828750302298767380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 846764701413228692) (lf 126453166161972) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107373) (lf 589876) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 891795194289242120) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3309887) (lf 7969786161343779700768) (lf 872488965)) (node (lf 1026915284114751620) (lf 1117018061242564708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 9371954901322555981888) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 1071965570347876360) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 3482023) (lf 972878685722574886) (lf 1695889)) (node (lf 103915460059301) (lf 1008900880973791272) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 1117015860944044118) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 828755799320117260) (lf 1007735) (lf 1007735))) (node (node (lf 1302679) (lf 116557292929064) (lf 1044953873154637912) (lf 1302679)) (node (lf 1387172460461588500) (lf 9150449846254446313516) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005339) (lf 1103490771497566246) (lf 14967005339) (lf 14967005339)) (node (lf 2105581) (lf 7674593213570546450452) (lf 2105581) (lf 2105581))) (node (node (lf 10805829783) (lf 12482723851) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 15033172020) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 747685501624123400) (lf 15369789603) (lf 15369789603)) (node (lf 3227925) (lf 1044936278686892054) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3195211) (lf 8560226086891635212320) (lf 581639)) (node (lf 22542605918217) (lf 85765396955164) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 1117009263874179144) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 6124985642184786214924) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 3416479) (lf 8560262118987189125158) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 105557948629032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 8634103170363527299168) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 1044936278015803404) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 139647037456424) (lf 8560289158177139441734) (lf 85231410240267290920763402)) (node (lf 16577257623) (lf 11543429164) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701855) (lf 720652908340805640) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204310388927) (lf 7674737328758622568468) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53330676293649) (lf 116557292929096) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 105565599039546) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241507) (lf 891802890870751240) (lf 15638241507) (lf 15638241507)) (node (lf 3440925) (lf 828750302701420570) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155211) (lf 3424599) (lf 7010555471708161441828) (lf 1155211)) (node (lf 96218878664867) (lf 94568469331996) (lf 96218878664867) (lf 96218878664867)) (node (lf 1925323) (lf 15704342600) (lf 1925323) (lf 1925323)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422724115) (lf 123154362793995) (lf 1044936280431722544) (lf 3422724115)) (node (lf 11745452199) (lf 1053958868151468072) (lf 11745452199) (lf 11745452199)) (node (lf 14295916693) (lf 139653278580836) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 5903633724897170210836) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 1116987274648551468) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957843482) (lf 9150638997438796218412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018385) (lf 792714901499052040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195139) (lf 7305604289999667413014) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 14227767307) (lf 15100813457) (lf 15100813457)) (node (lf 106115288670369) (lf 12482953274) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643239) (lf 1071947978161569800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309863) (lf 7453250302382673575962) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 909828290133966874) (lf 286725)) (node (lf 2617548835) (lf 123154362794070) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 9371954898024021098554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805324288167) (lf 909820588183601160) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 8560081973902582349860) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 8633913981795782049820) (lf 129205167038635) (lf 129205167038635)) (node (lf 1941707) (lf 1144050653250650184) (lf 1941707) (lf 1941707)) (node (lf 1941733) (lf 6051225687487578062860) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 85770967089180) (lf 7969885249331675054128) (lf 12013707411)) (node (lf 16040583343) (lf 126450683002920) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 136355146301546) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7674521155976508391444) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164982626875768844) (lf 105557411659787) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 103916399583387) (lf 954865381221548084) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 936830091722391560) (lf 53332287299617) (lf 53332287299617)) (node (lf 3285391) (lf 7305631311597431685142) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3506485) (lf 6494001599448057430048) (lf 1204359)) (node (lf 55528894275619) (lf 15033171979) (lf 55528894275619) (lf 55528894275619)) (node (lf 1876163) (lf 8412670166292385923136) (lf 1876163) (lf 1876163)) (node (lf 57731273498697) (lf 122058139484168) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253963) (lf 3391851) (lf 828755801064947750) (lf 253963)) (node (lf 59926672416805) (lf 125354795368476) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 126458065109076) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 7305649320498383061004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537312389) (lf 1144000075715018763) (lf 999907981276201030) (lf 10537312389)) (node (lf 1466419) (lf 954857684640104492) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1103490769752735756) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854497302812360888) (lf 8560009907512451268628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214846491) (lf 136348770959412) (lf 2214846491) (lf 2214846491)) (node (lf 864795044787617948) (lf 1035944469373550644) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1013431976446263456) (lf 720660604922314760) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 7305676347593705472022) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 999900283084193824) (lf 2483200005)) (node (lf 25841275035683) (lf 1117019160485757030) (lf 25841275035683) (lf 25841275035683)) (node (lf 98531217821735768226848774) (lf 9371981922920320254016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 972891874627551240) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 3375481) (lf 7969849215037097885734) (lf 1433735)) (node (lf 97318390243469) (lf 105557411659816) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 1144039658134208598) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007699) (lf 7305703363693911605260) (lf 1007699) (lf 1007699))) (node (node (lf 14564139159) (lf 123151745089547) (lf 8560181067388035842110) (lf 14564139159)) (node (lf 12819308695) (lf 1116987273641525292) (lf 12819308695) (lf 12819308695)) (node (lf 14899822746) (lf 1103496271203270726) (lf 14899822746) (lf 14899822746)) (node (lf 140753864851644) (lf 828759098391920660) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14966579355) (lf 954868679756480523) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117023) (lf 1117018059967332404) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442787) (lf 909815090625380360) (lf 15772442787) (lf 15772442787)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 828753601907441700) (lf 40134926016521)) (node (lf 26940786647049) (lf 10469310492) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 704584) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962027) (lf 7305577262904345001996) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 3359103) (lf 891813892698193962) (lf 5436219409)) (node (lf 7449485359) (lf 1116998268757737512) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 128657893703776) (lf 1728659) (lf 1728659)) (node (lf 1108019663920054450) (lf 7453376395475658784780) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102814874558611) (lf 837764092583575563) (lf 8191327257303536304202) (lf 102814874558611)) (node (lf 1107989974287171734) (lf 9150593961442522431532) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12913288357382309134366) (lf 101164465094664) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 1153061708849987774) (lf 8191264177221939052564) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 106113677910173) (lf 589831) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421881) (lf 12482838586) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074085041039229092) (lf 1071946878649925640) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 7305649328194964455450) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 7453376403172240179226) (lf 286731)) (node (lf 11208532131) (lf 126452897726550) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 126456320278586) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008828350631) (lf 855780690384781320) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940485) (lf 3408225) (lf 936849888569327652) (lf 9731940485)) (node (lf 129205167022243) (lf 8412580074508629049372) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712269) (lf 14227783764) (lf 1712269) (lf 1712269)) (node (lf 69826438324327) (lf 7305604284502109274124) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 85770967253020) (lf 7969930285327948841008) (lf 14161207443)) (node (lf 35737416572945) (lf 1053965465221333032) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 134699569741832) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023655) (lf 828747003763834900) (lf 2023655) (lf 2023655))) (node (node (lf 86322065875085) (lf 116557292929076) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1116994970222805044) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944727638820388896) (lf 1071938082556772360) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3350935) (lf 8560009908611962896406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3440955) (lf 7969741125347505913888) (lf 1335435)) (node (lf 55528894308389) (lf 1144037459715145824) (lf 55528894308389) (lf 55528894308389)) (node (lf 1876101) (lf 1026926274868330560) (lf 1876101) (lf 1876101)) (node (lf 57731273269289) (lf 972881979022753800) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 3342701) (lf 7969786164642314584102) (lf 647199)) (node (lf 11068532859376786292772) (lf 136349911810076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448519) (lf 136353669906516) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983758) (lf 6272640659568023879692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954848892909928580) (lf 9328558120) (lf 972888582535184458) (lf 954848892909928580)) (node (lf 1466531) (lf 1116987273641361452) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438565960) (lf 1103490770423824406) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007723) (lf 828752501322055700) (lf 1007723) (lf 1007723))) (node (node (lf 2080595991) (lf 954865381221548043) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956091) (lf 1144030862041055284) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 792718200033984520) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 7674737335355692335136) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 15704342539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 139650862661696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 1044953867785797640) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 3473785) (lf 8191246172719034187814) (lf 1695919)) (node (lf 103915460010125) (lf 136347495333928) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 15704342614) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 8191147079233580695564) (lf 679987) (lf 679987))) (node (node (lf 14564139169) (lf 128652189450280) (lf 8191264204709729747014) (lf 14564139169)) (node (lf 16577405079) (lf 8486457131592242069548) (lf 16577405079) (lf 16577405079)) (node (lf 6510321693) (lf 1103509465343000646) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 8560081965106489327636) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 1026926274868150279) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 1117021358502264884) (lf 140200551866543) (lf 140200551866543)) (node (lf 59930162520101) (lf 1044923081459761160) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195163) (lf 8560226081394077073430) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 8560036937906308562980) (lf 9740205152082650513412)) (node (lf 10920940892388331929636) (lf 7084324429206577840156) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663051) (lf 1053965465221333064) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 8191020978444014092300) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879587985) (lf 3473791) (lf 7674737340853250474026) (lf 11879587985)) (node (lf 4228243495) (lf 126450682888232) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076821) (lf 9372063005305799114848) (lf 51133264076821) (lf 51133264076821)) (node (lf 958517) (lf 8560181039900245147660) (lf 958517) (lf 958517))) (node (node (lf 12550627475) (lf 1008900883591462956) (lf 8781695132953935151192) (lf 12550627475)) (node (lf 2039993) (lf 125355869110316) (lf 2039993) (lf 2039993)) (node (lf 140202833862863) (lf 972854491231649800) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249067201) (lf 8560226080294565445652) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805813393) (lf 136348770959432) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389089) (lf 8412670162993851039802) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 855775192826560520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 7305658335394219212826) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8560199061995336056858) (lf 548899)) (node (lf 11476983971) (lf 136348502523990) (lf 11476983971) (lf 11476983971)) (node (lf 1663171) (lf 139650460008506) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394310) (lf 972874282441244680) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293049477) (lf 3539297) (lf 7305766427282834440228) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 8412670146501176623132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 6493974566855176880140) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 1008892087498440732) (lf 8781695110963702595632) (lf 1220629)) (node (lf 106114751783085) (lf 1117018059967332392) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 134700240912392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693419988264583256) (lf 8559982885914686996500) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914654638221) (lf 125353386082356) (lf 103914654638221) (lf 103914654638221)) (node (lf 846779546229620890) (lf 12885426228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345490641) (lf 765694402843820040) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178761) (lf 7674584207470803320854) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3211583) (lf 828759099197227040) (lf 1597603)) (node (lf 125905692565637) (lf 15301640203) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 8634085138372831739968) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500509225) (lf 972886377069330440) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187975) (lf 3285391) (lf 891813892429758502) (lf 1187975)) (node (lf 103915728511147) (lf 864785690750451752) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 1035951066443415638) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712428351662) (lf 7674593209172499939340) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1252047977422446598) (lf 105562444922920) (lf 1044949475108126800) (lf 1252047977422446598)) (node (lf 1387172460461703204) (lf 8412580083304722071596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 101166076616740) (lf 16711950553) (lf 16711950553)) (node (lf 893021) (lf 6494001592850987663380) (lf 893021) (lf 893021))) (node (node (lf 6375596055) (lf 1035930178205564986) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719620923834398) (lf 139646433148980) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504023779) (lf 972862187813158920) (lf 15504023779) (lf 15504023779)) (node (lf 3293455) (lf 936849887629803542) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3342663) (lf 8781541979780278698016) (lf 73735)) (node (lf 15503581351) (lf 16644137080) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 1026937269984591944) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 5682263784414951669772) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 3219847) (lf 8191291208715307974694) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1053944574500093992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 17046683734) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 936849886958714892) (lf 2007251) (lf 2007251))) (node (node (lf 118759605141654) (lf 1138728) (lf 8191327255104513048646) (lf 118759605141654)) (node (lf 12819161239) (lf 9371900847131911159852) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701911) (lf 666609712007053320) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 7305766418486741418004) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342732817) (lf 12885426187) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588751483038) (lf 1144050653250650164) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604255219359170596) (lf 792723697592205320) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326235) (lf 8781695096670051434518) (lf 3326235) (lf 3326235)))) (node (node (node (lf 221195) (lf 3539285) (lf 7969759141945038684196) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8412490002516081475612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772278987) (lf 1053967664244621384) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 6124994649384040972300) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 94567060045835) (lf 909828291610361904) (lf 1204243)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879316) (lf 9150639028225121796196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 11543830572) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 126455380754476) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621381278) (lf 720657306387382280) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1157564758855778496) (lf 8781695095570539806740) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123705863938193) (lf 1035944471588290644) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 9150539925943575281722) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214755541699262988326) (lf 972868784883023880) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211559) (lf 6494019610548032061466) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 828752502127362080) (lf 1204357)) (node (lf 15235113123) (lf 1026943869403299936) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 12885491776) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266164902) (lf 108863999754248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 3506533) (lf 7969930278730879074340) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1053928081825906716) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 8634103163766457532500) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 7674566187574735667212) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 10470088732) (lf 1044939579503476798) (lf 10182981046450943836164)) (node (lf 97318457409680) (lf 1117021358502264872) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882133) (lf 134705744510984) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 7305631310497920057364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 846764701413228684) (lf 425991) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107357) (lf 136347495497780) (lf 12685107357) (lf 12685107357)) (node (lf 123709622460577) (lf 936831191234035720) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8560081971703559094304) (lf 1409359877)) (node (lf 125355399856260) (lf 1144039659006836836) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630687899719) (lf 8486529200181396406336) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249700) (lf 936859778536783880) (lf 15638249700) (lf 15638249700))) (node (node (lf 1302667) (lf 3359091) (lf 999900283486847014) (lf 1302667)) (node (lf 95119232770189) (lf 1053936877918584872) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1144037459110920278) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 116553870016523) (lf 1071975470918910040) (lf 10805764245)) (node (lf 12819308723) (lf 954857684640268332) (lf 12819308723) (lf 12819308723)) (node (lf 14966939803) (lf 108864000139334) (lf 14966939803) (lf 14966939803)) (node (lf 2105533) (lf 8191102047635353419796) (lf 2105533) (lf 2105533))) (node (node (lf 12819112095) (lf 12483387450) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117051) (lf 1117015860944044084) (lf 140200686117051) (lf 140200686117051)) (node (lf 15772475619) (lf 792721498568917000) (lf 15772475619) (lf 15772475619)) (node (lf 3277077) (lf 8560145016600784257046) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3244363) (lf 8191327234213792120864) (lf 1237127)) (node (lf 57727112241189) (lf 837755296490520604) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1144030862041055304) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176132714901618730) (lf 6272559594774731063308) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473609) (lf 3441021) (lf 828759099868315690) (lf 3288473609)) (node (lf 1433647) (lf 954868679756480552) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 125359358771296) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 1071957875780075532) (lf 2023603) (lf 2023603))) (node (node (lf 10404098780955983101962) (lf 139646432772107) (lf 8781650087062056714310) (lf 10404098780955983101962)) (node (lf 855785096216887446) (lf 1116987273641639980) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825364418591) (lf 738667307118723080) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204310257855) (lf 7969885233938512265236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10625612834976808796176) (lf 9060401224) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926223028256) (lf 9150449853951027707962) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 909817289648668680) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473693) (lf 7305631313796454940698) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1269899) (lf 3490135) (lf 7305703376888051138596) (lf 1269899)) (node (lf 102816082665643) (lf 9150359765465805717532) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 1117021358502264904) (lf 15772278987) (lf 15772278987)) (node (lf 1639370194860933164) (lf 7674521151578461880332) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1812127763) (lf 1105931) (lf 1071957878195994672) (lf 1812127763)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 14564368533) (lf 128658296356966) (lf 14564368533) (lf 14564368533)) (node (lf 8523800679) (lf 6051207677487115059220) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237020685) (lf 1144008871808172043) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104749883086422042) (lf 9371999926323713490988) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018337) (lf 101165002031112) (lf 53332690018337) (lf 53332690018337)) (node (lf 3219847) (lf 7969687076654419230742) (lf 3219847) (lf 3219847))) (node (node (lf 15101075617) (lf 14228217940) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695665) (lf 8412724206189379584058) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726957799) (lf 792726996127137800) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326247) (lf 7305703371390492999706) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3260715) (lf 936849887898239002) (lf 548869)) (node (lf 2885984291) (lf 123151745466379) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 8634103149472806371386) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608413863) (lf 999892582073188360) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 8781442902787499622436) (lf 9887580933094851559428)) (node (lf 102816082649251) (lf 102265050841116) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663117) (lf 1008922871206690900) (lf 1663117) (lf 1663117)) (node (lf 15906676909) (lf 6272586616372495335436) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 85765396856843) (lf 8191246178216592326704) (lf 14161191059)) (node (lf 1450033) (lf 704552) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 139653681234026) (lf 52232641470535) (lf 52232641470535)) (node (lf 2040055) (lf 7969669061156398088212) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397525) (lf 105562444922932) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 1008908577555300404) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 972858889278226440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 7674566193072293806102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3522869) (lf 828753601639006240) (lf 1335431)) (node (lf 29140078370853) (lf 15033524320) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674947) (lf 8634031095177303195712) (lf 15369674947) (lf 15369674947)) (node (lf 57731273498665) (lf 127555697704968) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385035) (lf 3441003) (lf 828759099599880230) (lf 385035)) (node (lf 59926672416781) (lf 9371972895929856196636) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 128657088397396) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 7674584201973245181964) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474325) (lf 94567060045864) (lf 1044943977549987910) (lf 14295474325)) (node (lf 3959857203) (lf 94563771777068) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1103509461450686476) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812229816) (lf 8781370836397368541204) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214846487) (lf 139646432870411) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1053958868151468084) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 738675003700232200) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260685) (lf 7674611229068567592982) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 1044936279357980704) (lf 10000375941)) (node (lf 10846892702916925472774) (lf 1117019160754192486) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768159698950) (lf 128655746220096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084387) (lf 999913472794427400) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1695879) (lf 3408249) (lf 7453376409769309945894) (lf 1695879)) (node (lf 130304007577765) (lf 116553870114856) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502259728) (lf 15435874390) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007667) (lf 7453277316283856453644) (lf 1007667) (lf 1007667))) (node (node (lf 12416458901) (lf 125353654517800) (lf 7969930293024530235454) (lf 12416458901)) (node (lf 16577454265) (lf 954857684774584364) (lf 16577454265) (lf 16577454265)) (node (lf 14094516378) (lf 972886379015635014) (lf 14094516378) (lf 14094516378)) (node (lf 2089087) (lf 7305703368091958116372) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 105562176667712) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 1144039658134208564) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 936836688792256520) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293463) (lf 8560181045397803286550) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 7305658340891777351716) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 1116978477548240924) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098593321030) (lf 136347495612488) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407411765419) (lf 7453151215494289850380) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 3383707) (lf 936849888971980842) (lf 10805715085)) (node (lf 3154468903) (lf 116553870278696) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9371999954911015813216) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 7674737324360576057356) (lf 991349) (lf 991349))) (node (node (lf 10537361555) (lf 94567328710700) (lf 8191327260602071187536) (lf 10537361555)) (node (lf 1107989973884518550) (lf 9371954890327439704108) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101321423) (lf 891789696731021320) (lf 15101321423) (lf 15101321423)) (node (lf 1148553160883421374) (lf 8560199058696801173524) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863954589) (lf 1105992) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 1116994970222919738) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 765703198936973320) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 7453223280784909303834) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 7674737332057157451802) (lf 548875)) (node (lf 11476967587) (lf 1106006) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 128655343566906) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 891809487940616200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3440993) (lf 972878685588357156) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 105563585773596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906513037) (lf 1117009263874195540) (lf 15906513037) (lf 15906513037)) (node (lf 61030076833871) (lf 7453178237092054122508) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 954848891969896476) (lf 8560226095687728234544) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 15033172008) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 81371712356360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186389) (lf 116553870114827) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221098) (lf 954868679756480564) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025179345) (lf 720658405899026440) (lf 123710025179345) (lf 123710025179345)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3473723) (lf 8560036935707285307424) (lf 1597579)) (node (lf 55528894341157) (lf 1144037459110920203) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674885) (lf 12885606464) (lf 15369674885) (lf 15369674885)) (node (lf 66527500738633) (lf 1044939574134423560) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 3162479) (lf 8560081975002093977638) (lf 647215)) (node (lf 11068532857727317475340) (lf 139648446742556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 139652204838996) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983726) (lf 828753600296828940) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 102263909990440) (lf 1044946176573243466) (lf 1237015)) (node (lf 1466515) (lf 1144008871808237612) (lf 1466515) (lf 1466515)) (node (lf 136904298930389) (lf 1103490770692259866) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007675) (lf 7305649324896429572116) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 102260353220619) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 123151745466420) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 101165404733448) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 7969786155846221561878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3227975) (lf 7969885240535582031904) (lf 1220741)) (node (lf 11745419427) (lf 15704612970) (lf 11745419427) (lf 11745419427)) (node (lf 126457193447558) (lf 9372062987713613070400) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076801099) (lf 1044957166320730120) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7600842271574581133446) (lf 3506553) (lf 8560181054193896308774) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 864793387331960872) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1117021358502264918) (lf 15101206735) (lf 15101206735)) (node (lf 111830139851395718072385586) (lf 8560081960708442816524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165808402580) (lf 327687) (lf 8560199086184591867974) (lf 101165808402580)) (node (lf 12819259559) (lf 8634031084182186917932) (lf 12819259559) (lf 12819259559)) (node (lf 6241820701) (lf 1103509466014089296) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902398014) (lf 891813891221798932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 35736342749213) (lf 1026926277485690944) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551866527) (lf 1144042956669141044) (lf 140200551866527) (lf 140200551866527)) (node (lf 59930430971941) (lf 1071944679626637320) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244315) (lf 8191327228716233981974) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205152083120300038) (lf 3424597) (lf 6494019616045590200356) (lf 9740205152083120300038)) (node (lf 10920940892388331913224) (lf 774704902646890524) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1486230763019452426) (lf 15033172040) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1071986469458493610) (lf 8559955859918876213260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027071633) (lf 3506559) (lf 7969885246033140170794) (lf 14027071633)) (node (lf 7449468967) (lf 128649974579240) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262711230546) (lf 126459138850916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2040053) (lf 8191264172823892541452) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 1026915282369413164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 999876089398525960) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249018081) (lf 8191327227616722354196) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329821) (lf 116557292945492) (lf 12953329821) (lf 12953329821)) (node (lf 106115691323553) (lf 8486457139288823463994) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 891803990382395400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227941) (lf 7453232287984164061210) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 6125057710773940551712) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 136348770959446) (lf 12013854883) (lf 12013854883)) (node (lf 1728707) (lf 9372062984415078187066) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 1044931877552914440) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10537246853) (lf 3391845) (lf 7674737337554715590692) (lf 10537246853)) (node (lf 8633913991695749628042) (lf 116558702215196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 9150593983432754987092) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 828750301761896460) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004465171) (lf 1026906483658555399) (lf 891817192172601406) (lf 29139004465171)) (node (lf 106114751766673) (lf 15435874344) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 16443179016) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 8781343814799604269076) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 103914386137229) (lf 125351036878859) (lf 103914386137229) (lf 103914386137229)) (node (lf 855786745484361882) (lf 116553870278708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025113761) (lf 792716001010696200) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211529) (lf 7969732112650693017622) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7305703374689027883040) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 15301959780) (lf 94569074278532) (lf 94569074278532)) (node (lf 56629748359235) (lf 123158187999296) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835916005) (lf 999907975236206600) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 3309935) (lf 909828290939273254) (lf 1302673)) (node (lf 97318390292621) (lf 954857684640038952) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1053965465221333078) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 7969741114352389636108) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256777031044682629126) (lf 9060286504) (lf 1071971072872398928) (lf 10256777031044682629126)) (node (lf 1387172460461703188) (lf 8633941012189639344172) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354476007636) (lf 1044925281758674980) (lf 136354476007636) (lf 136354476007636)) (node (lf 1711434936395595868) (lf 828753600833699860) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6375858207) (lf 1053944574500093963) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070832476190) (lf 1026943867054456884) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772459235) (lf 1044919782924828680) (lf 15772459235) (lf 15772459235)) (node (lf 3326223) (lf 972878684648833046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3457353) (lf 7674755349754201849888) (lf 188423)) (node (lf 1035923583015338118) (lf 17046683659) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1053958868151468104) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 5903624713299868942348) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 3375485) (lf 8560226090190170095654) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 12482723880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1144050653250650198) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 972878683977744396) (lf 2007219) (lf 2007219))) (node (node (lf 118759605141652) (lf 136348502523944) (lf 8560262136579375169606) (lf 118759605141652)) (node (lf 16577454247) (lf 1026915279752052780) (lf 16577454247) (lf 16577454247)) (node (lf 53332690001951) (lf 675616911396012040) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 8560145015501272629268) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53328528777233) (lf 1116998269764829248) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 101166075904008) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375389) (lf 6051252716781923729434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 352267) (lf 3359063) (lf 8560054952304818077732) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8486276978811053899804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 15301640264) (lf 1663171) (lf 1663171)) (node (lf 7315742821) (lf 6493929530858903093260) (lf 7315742821) (lf 7315742821))) (node (node (lf 1543675923) (lf 105562176487435) (lf 936849889374634032) (lf 1543675923)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262711230484) (lf 9371999957110039068772) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523817079) (lf 8191327223218675843084) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 11543085067) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909034) (lf 9371981911925203976236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 738671705165299720) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6272586621870053474326) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454621) (lf 14227767303) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 9371900854828492554298) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777123) (lf 999890383049900040) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227943) (lf 828755800259641370) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 7010501426313609642016) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 1116998268757803072) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 111063023042568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 3539301) (lf 8560226089090658467876) (lf 253969)) (node (lf 24741897609229) (lf 10469687324) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 8191075021639542636556) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537312403) (lf 10469212171) (lf 909835988728627270) (lf 10537312403)) (node (lf 864788446912544912) (lf 16643981352) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 666609718516678668) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185273) (lf 7453205263087864905748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 846763051944411276) (lf 425995) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 116554004594740) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 972859988789870600) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 891813892027105312) (lf 2483101701)) (node (lf 1026915284114751620) (lf 15436144742) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 125357211287616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 972888576092618760) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 3391859) (lf 1044936279760633894) (lf 1433739)) (node (lf 130303739125925) (lf 11543085096) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 1035953265466703958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 7969759128750899150860) (lf 974931) (lf 974931))) (node (node (lf 14563860629) (lf 9060401192) (lf 1044957171689521246) (lf 14563860629)) (node (lf 12416606375) (lf 94563771940908) (lf 12416606375) (lf 12416606375)) (node (lf 14161633435) (lf 108864000188486) (lf 14161633435) (lf 14161633435)) (node (lf 2007277) (lf 8560036929110215540756) (lf 2007277) (lf 2007277))) (node (node (lf 14966595743) (lf 1116994971498381370) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 1144037459110920244) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 101165807435784) (lf 15504007363) (lf 15504007363)) (node (lf 3162391) (lf 7453376400973216923670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3260747) (lf 8560262115688654241824) (lf 1368199)) (node (lf 26940786663433) (lf 864776894657396764) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 123151745466440) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407546245347) (lf 6493920523659648335884) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5435957257) (lf 3473789) (lf 7305703380186586021930) (lf 5435957257)) (node (lf 3288719403) (lf 105558888153128) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 9150612004428334268512) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 7305766414088694906892) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845061103626) (lf 139647305891880) (lf 8781695123058330501190) (lf 10404224882845061103626)) (node (lf 1107989974287270054) (lf 8412724198492798189612) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12913153249393488019486) (lf 747674506507681800) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140203773386943) (lf 8191246162823429537812) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756950164884652048) (lf 123154362794056) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1441187619047604256) (lf 954865381221662778) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789605) (lf 936838887815544840) (lf 15369789605) (lf 15369789605)) (node (lf 3490077) (lf 7453205266386399789082) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1400971) (lf 3178841) (lf 7453277329477995986980) (lf 1400971)) (node (lf 129204361732267) (lf 1026906483658752028) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772246211) (lf 1144042956669141064) (lf 15772246211) (lf 15772246211)) (node (lf 15906726117) (lf 7969669056758351577100) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570224147) (lf 85770966990876) (lf 7305766433879904206896) (lf 5570224147)) (node (lf 16040452267) (lf 1117009263874179112) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109332) (lf 136354877866086) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800663) (lf 6124994653782087483412) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164982626875818004) (lf 1144008872681259052) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105016045559979) (lf 136350985551916) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689952801) (lf 855765297221763080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 1117009264881107028) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 8486511182484352008250) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 101166478606344) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457321) (lf 7453277323980437848090) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p40245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb618286b2a5d70bfc35952e98f6249a403552e78b3a134a972c00700d11ede3db80b0a5c7015409952e1816e032418e52df8ca611c296ed26910cd4b6e135845d24a7015492952d981621ecc45a883907654b5e2858136a5ab1eb405852d386e60eda968d22304914b3e06486b2917f236c45f86cea59b015412d803f00cd4b2e9348818a5931f4403752c781b6097c170922ca58b0f6418952c3834602dc0648749076a0f5c190522d80aa492c44387fb048e0044002922ca49701543ce87c724954b063a483b4a57f22d441c52bd85320c6295dc7c30f9d1df600b80b10efa1dea404c88710114ae606684d2a33315fc24d919890ab20f442a52b787d60c8295ac83b0fa7221c3e9523fa47e02c2959c049057a4ac610782368f5f1ebc0585199816213348cc87aca55f03a418c52ada4d60772955c05501a6021403492a9a4d21e92953c0fd026109d61b98274a52f032494b52a580ee09d2941c6e725054a8e18583e2a5430eb41ed529f822a145c0a8529d91d220ae46d882aa537015406d81a703ba04c494cc7c30fcd4a5e05b8320a51703a4945529581da0c82949c869107a1eaa225c061095a104c225529185ea0c82947c6072321497603d80e9058a4972946c8c910851e263c488688f0f221c3c3528b858a0c72944c713250f1cdc46388db11b11ffe45d87fe8f231e444395285a3ae1622941c6f70e25232646588c8a5031ed405851fd90fa224c477486d91b621b28e6c6ed064e0cda400c801239a0c3a414d1fd10511d3e37f85550e9d49fe1938334a4fb12c435948e591ce2394906527b81fa04da93cc4b1019d499e3769266a4ef02ec3595267864e499a93ac5e3047549ce02c87b30ff202c434b824ca4e309dc401c0b10efa200a937c8d3100149b610485ef04991fde46187f6a4d71f9c934c8c30f31498602c825f24c1490602b8130826f015c0589241026d499e19a91f306f149964738828a4c71bb419a920b0e25205e40188170621498601e80668f4723543d14815902a0c428c1c6cf0e6e460c45e47938f261d3a92fc6e70f26483292ec04901391e0605887b10f021fdc125524f80ee0164104924f04ee1fd492dc8d51005496602c924ea4af06940ba80b1010e48fe3d688d30f411fce06b82a306211e3642a878981621e343db47798fe61fec3bc87890f2a214c91f52558f6202c2929c0b10f5a1ec43bc87810f2a213c91fd23f00d54946461884ea49f0824124524d881e142c223524b80ce000c09852498f46205e46a8816a48f020425580cea48b490405852438f0a02c23e1c8c30f8549063e188c30f611e163c287b290371e2440d523f800e11023dfc8d30f7d48f61168b2aa477015c01f80db243b019c3e8c0b1243a1e523e2c8b50fa11e163c287c5026148a691487f2a47306b4098523791a61fca3e6c8d50f99212e469884a8efb23543d7400982ba1f343e8877d0f0a1ebc42f80b1001211ba91ac3ef07a948ce3f181dea46302c490e87e2a45f1f1445a87f8a45b04c4033922b8f7e48a646987948f7323543dc424180fe0902913c7890ff5489647488a591b62292911c7fb01621e243da424185fa0a4a11cc239003e0902910c209048d487e18788158162205490ec8d30f59486e02f8301041a095a90cc6f70e9a485e8b98710a42b0184209844ea427008401a82368f2723943c988d791ae1cda8bac6f722e9484606583d4a3e747cc414520f842e086437247918f22233a906c6f7104147b68f68828a417231c40fc8db103d48263bc88630991481e380843d0a1d48160e583d5240703342ba52018e0e1bbc3b8836b0e4d47fe8db8036a3fb1e4c41f51fb8b121bac26b888f10de13c28fcc58710da236c44651f783b20f72410c72b0e9d1e3e41083dd0f1e210a8fac8e523e7239c40e51f1866e46e639b91b910411c563738714a2b3147c21e915890df232c43751ef8e061d8a8f6c8e7118947ae435887791ce21da8f4c39107260cc414851e5a3ca1b928f3c8cb1041479601880330b8d478e04881f50339478610e82ff0521477e3699184a3bb0bf414751db85f60a428ecc58723af2324465888ea3ab1da439251d38dd6146c26b84eea3a308441078394a39f0e441ca807f041e0bf4148445f88be391422a8e3488bf117c72484591c6547364698814a3970e6c1ca51c98eda471e1cf874488bf117c2298e38a38b018422551c390a2470645a87c48c0717e430186e4a37f03040638036a37b1ba42ec91bb8e6e22648dcc8cb11b946de10882130dc946d603084b3089546ce5bf839b182546c625e80cea35f1c1439451ad892e132a8d5c033025946a605a80c30401469e37787030e4d46962cb91a3895e134a8d0c321233f0324100519d81da466e1fd8320a333234c431519785f21ad28cac5a10e89464e2ca8744a32312b4226c061082611328c7c4ad0895463639b83db11b2236c420518b8d121b548c4c3a30e89461e36a918587421d128c1c8e711ad1986330918185fe0a4a8bfc215051d45f637387130ba645ee463889791b6225a8bcc6d50d121d128bbc1070222066a8bac7130e9a45ce462917191ce2392270c4e1192a45be28e8cb889c314842938c8c89bf137c270803698631b9c38a86c10669306e33c8b1a9833306429085231835306660c852b1855307e6188c390a3e307a388c6e70e21) (ReplayFast.packedGroup 6 0x8f29bcc84107b54dde91b9220a6eb17fc2285373826648bc1264783826647043c153718bc61c8432142cf859e0b343a2536f8bce19029b6c41323894dae44987b70f2a21540358007087d4da62858132a467224c9195367860a1ad29b2c58f09a54d8e8e88236a6c305c4096535f804e08da9aec81b06254d6e934806aa6b312ec22652ab81ba118495553578f2a48dc1235355860a0b5625d80ce85a30b543a182d0a6a7012407382cd032a02729a8c75f0ae94d3e3408744a69b46ec2eb53238bc610c2988c7bf24714c163d287c324814bf604292f98f4a49a403352f3882610c2971c80904ed4b7e34182d6900301dc14d820710014b6e39b92d5908e0f72968c419082e1b92963c29901394b16033922b24714aae24e84c8a34f1da48d352738f2a49b63df9240902f0b7c14d8207102e09da41ac8d91122161a1b2d25b10690d761ae86dd06c91eb607287ac801301e4004480185be200291fc073247d499e02c92d08f0301643c047938e561e4a92fc2ef24e5495e06a9256a357013c8d5524f80f24b6a926c49f26211de602d8778a477069c91d427580ee09d290cc2e32589468603c92dea2eb12a49824c1f85da4bf260cc05b24d9239e250924c91c71cac92f48e180e64aaa46fc72b22e9117e310845e91bb03b48d048db9832307a098c1a702612356030932291a7069c97148cb834e4b1a461c49925e5230603992f891770b9c92748b98e5e499a45bc04d046d22be395921880d70154035406780aa019a036c05500d901a602a806880df0154037465d8e5a197232cc72d0cb1196e396865a8caf1cb432b46558e5a19522eac6e90ba9175e37485d682b701d40ad424780b2091a044c0730111022e039808a84ef01dc13b415d80ea05720afc07502bd110e02d84428883016c220408580e6021221fc05b087d111e02d8446888b016c222424d80b20932124c0590491092e02c824a8267015c099413580ae04d2237c07908dd021e039808686731bb419c43378dda0cda19dc6ed067513ce37584f289ef1bac27b44f58dd613d2278c6eb09e10cd6376833484f301dc13c447180f211c2389c6e70e251d2e395874a86ef1cbc1bb437d8e5e0df21bdc72f06f50de639783788e2f1b9c38b44ef8dd613ba3a6c72b0e991d4639587508bb31ba42ec45d18dd217422e9c6e90ba5228646588a090f7232c43d489991962262454c8db1181202e46d880a8fb3236c3ec477f91861dfa3f7c8c30fdd1eee46187ba9127234c96a477791a61dda42cc8d3115d21264698858908f21244234833909220ca413c849104d204e42488128fc321243f048919126224243ec89310f921ce44988728fbf224c3ef48a3917622a244dc8bb1145215e45d8856907b22ec44d478b91ce1e2a33ec83d0cf922d641e88b8911320f44444869907a21a2443c887116d1fc644387f0910b22d44424881916a22023f4c8b50fd11dee46a877a8fdb23543f6473791c61cda46cc8e10e6d230646c8736917b237c39b48ad91ba1cda367c8c10d9d1e2e45e86ce8cfb22b433e40178f16005a3c1c783002d1dfe3bf80168ef71dec00b47778eee005a956c0db00aa4ab29a5c373035e0ba41d9522180b2488291cc0fd00ae48e293fc6ed24fd1d3e395874ea3c301fc8f051db80fe476a8eec07f23b9475637791d4a35f1bbc8d7518f80c2463a8d2c0ef2349179637885e484af017c12b429780fe0a5a147c07f051d0a4603f8290852701fc149517f80fe45fa14ac07f05291c8e377872289ff1bcc27f466180fe198204ec07b01391c9637787248e531bbc39447278dde1c9a0b7c07d02dd113e030844ea36b106c8da53498ed61d12400c80104ed4d1e3428744a55b4ab40335345853208da9a1c5c3006d2066411880f9176203a3ccc79911862064962526181ba49829a0c68905a53c7e78f817502e6399a78fce9b02ee3c7a993c2e301c20f6418752a7835e016495347ada64e126c2bf87ad11a64cfe43184ca88a30184228533d8b2620ee0df85748ff7492c3e9c8871075102e3e987fa8807102c39e840290c320f443047cb91a61f2a99dd22304994ce603980d70546010c0424787802e1e1c3fd413181ee04c299bc2d9266b03a4190533386d20c82998c07d038a4c82997c22d22f94cb60dd80cea657083411e53298272044a401c80304f146061b48406907301fc8c047b38972187a058c0b10f6622d441c83b4a59f032c967532781ca126c05853258f6602c2991c0f1095a033a990c0f1263f12bc067523fa47e022298ec2f906411ef645a87bca63707bc206478580aa02c402a8784a6330a64188531787b2077298ac25f2459482605892090f594b5e07a92d6a627212c3ca531180aa01e43c692f0a61f03f40d692d68f6b02c43da8887116e1d2434d5299a532078296fc40f25bd48861739220a61b03c4984530b909a216e46a885aa61301fc17980cea60f015405887ad11a61e54035800525a14c163a48564a5cb0154972484f80aa4c123d8c0b10f5a1ec446988c30f2a213c982c069000e10fa981c0e925fd4c0658b8b1b0d1a2c8297fc05f05ea033a97ec1af00ea49ea97dc0bb019a0c7297cc03b01114bde05887b5110e22dc34d52f581760c82402d26910094b6e06e849f25b54bc624b8055081e4bc2979c05525e3115c22052e9a5d202c2977c4b70d65)) (q (ReplayFast.packedGroup 6 0x42dc32990c0aa6b1c14a99c7710e4954c63b885330e4d54be45486c509e14f569ea806aaa5b1b9c295854d281154ae3428430aa5314d4393552785463aeaa92c2290bb1548e040807d0a89526ea4d8588aa435164a35551f83fa1032a8ec6cf2a3721cc27755198d161d32786cf1b1e1a05d47305517918e207c8e65515866e209c4688714aa2701ec00d807f005a08f416c551180f601fc16b82d10d0e53b2a87c5d32a1b20f44115505874201ec03e9504aa1704540cf5509a3ce49faa83c62b0c6228c28dcd1b924fd2666463881f24fd251e4cc8227045e251a4ccc92d0452266278cc5b10ba53c2e040807d0ad21512749c07f1e163a4c0ba81771e313a4e785807b00fe39740b98e92aa0b07dc0ce550384e61962a80c08100fa53e2a7fc4f129fb0cdca7dc82710e953e626e8546a9ef006c0168236a9eb1db43b245f78bee1b929f4c39f00f6006c03f802d23924fa416c54f3917a20f42e84f0b80f601fc03e8e871fb205ec78554f185ae53be05f80b306414fc624f93f0a9db006c016823ca9d71cbc4544a37946e19dc52754e9858e0c72a73c4d30925539619391f0a9c700ec03492a9118153860f78406a9bf07c40ce54dd817e02cc18e5435a86a22b2a6dd45909dd536617d821504ad535e17a94caa9ab1af4364850e85531bb440f88a905520ceaa69c21b043a1b92a68c73d0e720cc4a67c6e5043a0e52a66c07705be4a02a65c20d04ad4c2e24f840f088e4c2c23854c980b208143bb54c78946103c2f78446a98b01e42508892a98709ac85f54c185da06dc92a54bf81ae03846ad54bd8afa161472354bb83860e2c0b754b98c8a0a42a5bc6fd0e9952d607694b3837a033aa58c3fb063552be07694ad837e033aa55c2f3063952a617982b31863083c14743758e5e0dd445f484387ba2104421881f119230c2472c8e5118945ee8bd8712a94f16c42eb54a580a24e52a51d499019e01f41ca53e5a7ca10faa50c0ef01ce39a2a4fc03b010d3ab616f82e11d59056e0d680fd02b54b7696e84c8a93b0a7493092a90109526e44888d8a75f034c01d93af02e2021aa4cc07f05fa033aa4bc6810cd9525607b80fd1ca9524e3bd8796a57703dc0bb81ad02b64aec0994805900a4a92a48c29d04124a92a47c051291b178c11e548b80a200daa44c207053e4a92a43c76b0ec152162df94838e1a1b92a40c0bb01721d7c359547f85be081c14d8276a8fb129c2f48440a8b712cca2d5245834e491409a547b87164772a3cc54b0b0e223443684f6a8ef195c1d38271071d0c8e1ea8389276d0c6e19180b9063551d68f38842a8e70ee4195838ea8e3026c0d0546f97a22b2c3188bc2a8070e9ca01546d8b5e174aa35c4d70a3213c2a32c4d728c951a62aa874f0b12519e44888eea8cb14643a784f110de23aaa31c7710e895186081816ea8bf14bca2b545d897a1ad2a2dc41b08a1516643988d8a8af137427f54558cee502aa29c3ad06f5514604d944f82d2067aa25c6f70b6e11ec2a0944b0cd551362aa85210b11512e34585510e95512645e88a30cb5511e41691e72399511614291caa8731474a1c84f0a88716dc335544188f61502a1fc86d0aaa22342c3543d82d2150aa1dc5bb006d50e64399437919e1c52a1ac86f09e150ce37b8714a8630bf41ea542f8de24d1a2dcc5bb0b7200daa03c54d280d50b629384eea85713742a054298db61502a13c39b0e89509694683dc83eb07d40f380cea847049c27f54218236060aa0fc813055d50761d383dca83749943eb5419850a19b2a0bc7370d761c52a0ac8d7064e49941be5413a50e1c42a08c285071d503e193837ca81b083c148540b80f201dc9ff5409a50e1c52a03c07500e650160ec8180a8070734203540191921c529ffc5b10cb54ff602c885324a2489c9fdd255001a09229fcc0790946224a9fbc07b01ce033a9fac01d046d4fce026823ca75f03bc9d753f1881e11749f7c441262601aa98fc1bf01de4c7a8e1c0570a16239c8e18132a7db05ec04253eb85c60f641d953e98de208f29f3c5bd0cd54b6617183d925b14f9698980689d374f946e280d31d354f9606d80d51ad14f8e0e0810902dd4f8617b831ca72f02149cb81dea7bf0f640d492aca7bb06cc92053db820606e40c3816ea71b19fc9c653d982de04442a047878f0e09229ebc0f106394d0e2e293428c1f12bc2ba46098c12183c372441f85921d1220ec41f083a1b92401c07705d20dcc40153d5a45209229e9d2a7245e091a9e8c2f707d64f129e7c40107f21d129e6c4ad08a14f2e1f3831ea7930bdc07683ef06314f1e102935725994f160788320a78703b49d653c18bc6190a9dfc3f50e894ef69548086a77721a426653b98d0219c29dbc3d527530e749d453b585f20c629d9c2f906394cb602e932ca7630bdc94a53af8b2e08029d6c3ef06414eae1b981af02b54ea61958394a74f0fac17b8320a74b0bdc0e59320a363072c8d853a38d6a1acc9d0c5bd0ce14e7e2c284c6a73b1a0c16c539b83be4e6604393978f461f929cad2d108614e1625e9384a7270d641a886e4a72312e4228469985c217ac34c51b1860a46c29c7c4b908994e362db8670a7171eec3d253898f720472935d26b03bd4e1e20984b923894e163af9366a70700ec0335381864e0dda9bfc1df0fce1f0c098537da4fe47cc1bb537b806a) (q (ReplayFast.packedGroup 6 0xa400c8d492b8e455c7e190cb1eba05442ba803d01ee515c21895cb0bc6426496687950f2e1efc3d193dd22860fb43ab91a90e8a05c40ca80871dd1160e0a38e4f08c6118451f84c3098a0c8c030805f00ba014c01480190296455c7e190cb209e160c4b0890511f25784aef914308620f9409389c703b224424b0c0c70186393c230814b2b8e28fc030846322ae15d48278d49022a0c8c014801912c210c452581270e8a1db448e81d913a5258606380c30aea018402f942f0bb610a43a9875513f2187c4ee490580c2017c0a590cb1a96351c02e8fc3022a241443c88c70e2e268c4b08337104a209c439873723a627fc0938429124628e40ec867b13ae0e7c4bd49618d9a1b042874905834e045440f886d1152474c482833b066e4b341949272920b26340938429120a26540ec867b13060e7c4b04a4b8cea292c5288a330b62552c38b55e991e6224aaf3c6f70e95579623d866aabc70b2418c55e185da4912aefc05d00c23f0c0d3805f2196178c84c92cd2bbb1e543df81349c9f0c8c72795db8a56147c50a4e4f947e018471b88fd00ba366c26184c5018e030c0298e35029605346c08dc301ee069c2ba924300be01846f782ef05da38ec3af8e2a947f0c8c229845514a21c5c463886d147e27e42a591d3141d28fe51f8e2f864610a43214a3f88aa114c22b84c3098a393c7138e4d240e052c6c580f708aa017c22b8df9240e114c72688fd018e030c030814d141e15d48fd843d034e28fcaeb87090c3a0bb471755d9864614da717c75f1c5d575e0299242abab0eb490655d389f214daae8c40f08dd573e06180250a8e124c0c8816eab9b231cad8c81f066956be116927eaa2f545c38b5595ab2a356c0bb8da4ab2b05ec0b98d58a71708bc33d85d8a3ab021c9c5811c929301cc03c8d65090e387a486c8f9026d0c8e4a48323121a475439089e70a66031405a806100be565485a89510642563aacac0c5016a017c014801908ae37ac21889510bc60c84aca55a380c2387422a8e26ab0b01846c584551b0154962a58588a7df005400293eea40f018402e8da308aa366a8fdc0611b9a11546e151eb80c218b421e8e3894971a0452551d586da56bc89fc70323a9278e0e6814e93130e74ad1490d86de0c8c29987711292243439287051312393c4f195b100be44fc85e490d93ce47ac31b890d022a27e4191851713b947ae01480190861277e33d952493b7135c903490d921a0c8c28b80290032276c218863713f227765118a3f141e152c26b920723d651aa4edc90d0646145c02e89df13b6053c2a589dd039a47ea486d5cd00ba053c0f7894900c256144869124ab0b031c0619584921b115c48689daab9b031c0618e252b0b56142ba55cb805200642f08430a27f17b489f55338e0e0daca994e4f80c2393c8ad84631c6d393e22b84551c9d57263438744ab8f0184725845722a9571626b84ee8647480438380c50186017c02e836d0e4e05541ae83630ed246a41ea83870645570e1908e0eab83018402f8def20ce099485455bf80c2017c22984611bdd41a602f8df320d2099485555bd93ce149451155bb84b2096c70a55b9aa1a0cd2adbc25f12a156d6190910c9313031c061898892930db44a45111a78a4442883d3c5220d5626030805d1c9636842828e3692932524ac4913900c2449402e8fb92b6714145075589818e030cac487690ae9562606380c30e4e26263818574929326244a480c3018e15d4390958893130db44a495ae921b243408d8988ab63018489255af818a030c02f805d06ba1c1c1b1953306560f52ad6c3d72b3556ae1ed95a9908e23c2ad3c2591c2d569600c80270d0a1a2411f5471874651c2ad1c169033556868f3888eab3f10f449f559d84c23752acdc0c5016a0c828fcc4d723f213baaccc51123d613baacbc05f2b2e566483482631bbd566602f825d04d237caacbc05f1c92435c12d909eab2b375c12c8e0aab27017c6f590a704ca4192ac8c25f04b641e24a4c53306da2522ac6c5b50c35252606387690e061bbc05a8061005200648ea958d09a64484ac88431129224fc21e8936ab23388406280b504be096c87b908d06420c741cf82c70e89563e0308e1d04be43caac6c0c7016a017c26990b8ab170064013823c929318dc4a45589a266561e06380b509a5561602f805d07820d72427c79b10a2115c42753eb83524faaac1c2e124cd1de63bc8248ab031b7c371821eaaff0cacabec39b072155ee102957985de09229adc4c726b6219aabbd1bf08a155d625d8450aae740a422b902aaae31a842de8614aadf1d7c35b556d81da0fbc100859302a555ae3858762aad30274ab3c39d0e8955960d680fd0265558e02b81b52501558607381890139557e05a80b3082a013c01b555d85ce0932aadc1b302655096a128716aab3063ca30555783fe13442d455558ed61be437d86f5141e284c66385690eca1d841e883d30d52033c26881fb0b51554e2368544aaa307d42d45473873251caaa7c05d03fa0542aa6c05f04ae00b4067554b918e225c2e8554987321d12aa3c7090ec1471e3b991c6aa8b1b2c19c55438b62174235fc6bf0d8253faa7ac70b078253d2aa0c1bd293154fe37b8710a8cb152ca32553d87461a2404d82d6aa7719ec114830b056154e62989456a743020403f93a0a3731bb48dc5537a14a) (ReplayFast.packedGroup 6 0x164c2c88f1d034e14c44e995cb08623cbc3a285c9007e081412d92cd0f2e1e6c3f687e90462077c0f0829902e20f5c1d2809d1cca05d414f8f0f070a3d0226dc6fb0e22231c462889710ee535428785d509b2136c01f820529264b32506c06104163d7c02e8d0f2b0d082e06380b50416115c22e845b141a3dc47b693651ee52836105861d141a561c6894d7784be250a689c4571a261ef47984d1380be3cec688c25b1285283610589ff08b6115c30e80b500be01740148019141a34447828f3b1ed2164c2c88f2101b6069c29889d32b9610c479887450b9200fc102825b259a1e5c3cd87ed0fd208c40ef81e1053205c41eb809d074a39a40ba829f1e260e147a14d1180ba343e2c78a458b2e0542506c05f1ede3dac79e859d1e46036c2408f65093e103c2a0846f09f221744e99269259a3cca4cac175132927d602f8d79018a02d417682e11afe4adc6bd49318bde0bbc92a9251088e004c09b45099b0e114c6c2420b9b1201746b98d7d0c3a082c6ba814d1b0e114c2828d850b2e2812105c05f1af2362402e8d7300c200a400c81cd02a2145c105858f0a6a14c46c2958508aa10c42ed89311b1a17bc284870d0c3d24c6688805d039a05442c8858f1b0a14c4ac295cb0e8a274c6bb8029003210c42ed80e308aa126429a85171ae635f406380c5016a009c4fa843d0a1224c429c856909264e8c1609569051d27d6345805f1af201746b98d0f00a623e450a95e11afe237c3af8a188a1329144fa8a0d0a1214342798a218f221c42498c05f1af2344406280b50bfa1b941b4833d064235fc6bd83d904b224c2105c51700ba35cc0d38d1300be35e46c48d0f1a22187406380c300c2014c19188fb140a15d45148537087a1424286843909ba287c38495871b0a561422a80e30e22231c44b8a210dca187c192875f117e35fc10582ed267528862d685db0b7a287451086770ba1187606380b50aee160c30e93232adb134c6c2547990a249448e09255001604ca991c5770646576c2c1861d018e02d499184d31c414c8e0a5861d018e02d42c184d31c89495e2da85e49fbb010c92b4d4bab4e37e2525c0c5016a190c343831c92c310ec124493b80ea495a30ec61d1276052c4b0493b9276188430e8583004e292c22d8d4b0e2e233c448858b0b0e15346a38fdca3ab216c3fa4e8d81b6017c02e8fcb21a642740d3803f255a3a341ed905185da48b27eec0c7018a02d402f805d09a63f2c869909d034e00fc12d92ad07ae56d4746c05f21a60174717c8cb1f95352e525845b127618742c18323018e02d402f802709a6434c6a3909d04b6255a6a3c5e327e5292e19195db0b06031c05a80611a8d24ee30e89610b06031c05a80611276292c232814b1a8f134c8a84a4b8646576c030814b22ad24ee22d845d0c3a25842c180c7016a052c26991688c3b160c06380b51276187422e8a3989a63db2519c81f067518762c180c7016a018451946198c3a1b6430c493b8b06031c05a8061127628ce2698f5a9277160c717845b2b0e017c79d89d31e62096c49d49ff8052006437986f10861277601d921c92c3160c06380b512c2134c7a8496192c205242c180c7016a277419195da93f327e4232845b224d27e6891845d2275258602e896102a92776269913092c30c8c4b049d38052006499149c7ab22564a49dd4791275260e0cb809c920b009400c818f0259160e1918061147e160c70e8461224624147a7896189fa14da482c58300c228fc70e84612246118c892805d1f66130c26283230186045401e80f7120a1e543cb879d0f7e1e8c3dc881b27ba445c4b08ed11306053cab68171131b04742738536930701740308fb3022a017c85a80b500a60064879958f05c20c4414c809d090e447c03c8893035a053c0c4900292c3018470e803d022a030c02e8027010e23040b8817b02ee0a6481f900328f655b4872829d21e524160308e1d224e017c85a92cd21161ef62f1958a8b0728fc26184c509820c8c030805f00ba00640138e4f08c2118c2c189051f8e3c0c7ce8fc50f7a004c07c8f7b0a7a3efc237885d24d24b349308f931f56178c11d82c51319241619184c5147e393c2c189050a6e053423184610986130406380c300c225847af8f611e3a15d44c189d30026000c07e8f0f0a7a3d64237885d10c249a43d589c7010e39924e9c0611e3a069c02f8f390032009c4ca8e6513a64b344e38f2f00c6178c11d947111fd274e0d39272938f017c0308f390032009c03392cd04be3cbc7a389a38bc60b1411d499580764c1404349838de601840b881d9130639940ba8f0f0a7a10a44c6ca4b0925260e05a8019013a12448e489d292c30c8c2628a3f1c9e160c482853709ce0534030803d01ee1ef482884f912323bac2438540923305ec8ea47bd9c9e0c8c2628a3f0b06241429b86f309ce053423184610982031c061857509ba258421487bd149624643a28083090e1db42a38a51123a274c0ac87170a9a076446387d903011ef601e80610032009c0b8811d0f7a1e6c03394710476190c51989750452426a4b0c74309ba02d400c842912c22464243809d0736573a48cc061092614f423d89191237246c7ee81771d31246e0bd81731d1924664918919123625ee38b85b10cee552a4b0c743073a573c29e8487033124162318461018e030c030805f00ba)))) (q (q (ReplayFast.packedGroup 6 0x432c30e80c5004e351c84c92cd0f361fa40f083d7278a3cce465910492e33444105877711ea256c2cb805d02aa23d42328d1104161ddc4ad859700c225c4829805d00c23f1c02f90cf1196442406280b526653b6612d93c692e33444105877711ea256c2cb8595004e27fc6a3848b091a25c471789509d5b38bc06e806100be419c758803f1c870a8c97c88c09c5f0c1c12f95c092e31d14061806100be01744b8954907ea55648548fab206e3b1483e8ffd01b600ec6efc25b258925c6030805f2b3642a481b8ec520fa036c01d92cd0f2e1e8c460808705320a7c0b8817521be0e941c28ffc92b7165403091250b43051c2d34595818a01843b985a112b625c42ca910692e30184acd910308c244124adc773018a115c22d88f70b2a566c88648f7a222459a2d0c05f00ba014c01380dd11ee115c22e845b12b6097c4b891671f9e45ac6a385a121424174246803f034e10ec77b497180ba16642ca8e2f20b1256e86c859521a523de030805f11ee43342ca8a1c91ef0b8412f897101ba01844ad88cb11ed256e232895b1a5306cc916495b8ede1dac4ad8e1712ad25c6030805d1f863f1423085951f8123de8aa8599209d23d63bb8d110416018401388f508be36dc47b8a1d1c72351c6ed8e0d0ee6566c4b88e0e91ef36dc030845f1a52009c47b8e451c9a12646a38de11c1a017c6fa820500ba367c02987730b32566c6e48e15034e038c1708259048e1fdc47e925491ef36dc030845f1a52017c02e802708a637cc6ce8e490a0a351c6ef8e0d0ee61dac3b785992b36371c709825912b6255c07080530dee4a0c46291710e96208425383d911ee578270bc8e5250538360a385aa9b6f018470e8e2308a6388247acd110eee34a402e859711ea05526d6cdb11aff0e6c0b7443b85c20814151843a930702d400c8982887748fc044843b0f4a1fdc124497587ea4f124b8c25912a125ae12c958291eb344410587771a52122c4ff919311ea009400c8027116e4fcc1d18429025923d630e820b1a221ddc6948481091a122c4ff8d7f11ea031405a896b064201846d6496b841634443bb8d290902123424589ff1afe464c2cb80c7018a018402f8025003225d41ce839b025a36dc2b4838527463cf44b58619124e47ac4b84975891a3b6410580c313fe122c68887771a52464caac8d7f0902165c01280191b6e04b41d189749bbb1c0c3914db780be52fc02981271bba36dc6fa8dc91c7e35b46f08db505c201e424f8fdc9bbb018402f8def1b86359c6ed8db104b205d447f4db780be017422c8da31bf237347218db70a0a0b840d38079093e49ea47ac5970b2a55246ee88f5004e471c45b4ddd80c2464c1fa8dad9c2e383c22c8e149aff27fc245848d0902344410587771a52165c2ca861d0186018402f805d004e351c6bf954911ea464c1f283f52ab238347078de91c2a36f46cb8e111ac636b4282849f01aa307a47ac3d7060e23d41cf82da91eb3b64a5f80c500c201740298027051e23d47568f231e82376c6c88db91bba069c799849f24613d0602f805d008602243d387a90fd2206c18782591b76364c799c1a703c13c8e02f82e105be379a756d4bf00c2017c02e80531ace356c6ae8d691abe355c75681a704b2127c90f4ed9818a009c14c828f1db2357414d8d609aff009c1058d4713fe122c24684811a221ddc6948597018a018402e93c5232635fc1cd8f2312ea283c79982a31bb636442828de09e47018402f805d00a6383c6f48e151b7a365c7088d63034e141403c849f01aa5784706838106fe36b46fe82e724f535fe10589ff091634443bb8d29232603149e280271a8e123401280191e4610a409683a3051e25d46bf8f3d941e3b64799c06100ba35b46b385051aad3c8e1b686429db30a741518dd29aff358c6ea829f1bf934a6ac48a0e8eef344410587771a52163c6bf4d298eee082c6948d7f82963892694c20b1a221ddc6948ed90c3a031405a805f00ba164c2c88d7f029614c46f58d991a2e36fc6c38745120a36bc07e8f2305ce0bb41708dff1c36382c15a93ca9e47252402f8deb1c4e274c6eb820501c601746cc81a70932031405a8053112604dc3f1843d03c2499c1eb82590642382a790c0c5016a0c726bfc20b0eee35fa789c16906560e4276cc4551aff052c7104d298eee082c030814b1c391dde688820b0c3a018402f805d00a600a400c8d290b1e164c2c88d7f01b6052c29884311b0e1bc43a289051b1244847da90072172117403a80fd226a274c846803f040a4b343ca87bf0eee10d44694d898032036c030805f00ba009422b84631f66449c85a81a713a6422c966879b0fd24d840ef4d8780520064a954d7f80c2052c6bdd04108ae40fa694cd29029605248224d2980c234a40a591249a53115c694859b0a62036c02e8029003210c43788685091a1d140a5890520123ee476c80fd035a2652694c14b2265344e12d908c9a2318745114d0f8d820cda50ec06100be432cadf90c8941b4264230909689b7136c230846322ad136e8a8846522a5082e30e820b00c236045068f5b08c63d847a784611eba1c846878a2911f6037c02f8f3900a634442148a0509b62872688c0611b02118c7b0805f1e72274c6888f2e9a1f082c0308d81141a3d6c2318f6108c23d7406f8d291ebe0174781805f1e72187405a80290032) (q (ReplayFast.packedGroup 6 0xec02f8f3b00a60064013825f05c210ec91f8f3112c30a6493a4931818e02d451c48f9818e02d4ab648f584161ddc25285a1028e115c47c857f11e923e63d689f500ba35cc0da80530f12038c47ac14d1ae91e263c484ca8f5b01cc03c8d55090e360a3bbc5a1028e082c030877711ea3d6c3d6857f029a3c723d6c0611b02118c7b0814d1e3a018402e8f031b0223e40da80df00be3ce42a880530f5a39942438f590a82531426e879513a64b3479747ad80c201747818d8111f206d424d80df00a601cc99287e90f5a0784ad68f46920b081412348f980be018479c82e105da3d1c7aa83eb2b3523d62d0814b028d1e463c887168eef16840a3820b2b0e052c03089ff0916166c3a2859d1e3a01846c0805d1e06036c0da85770aa2030c240848d1eb2399403c84a100760fd4787877727b205c49cd477780c2360406d80c5016a014c1b8839907360e0418f8f5525b23d1a1fac0db07e9168647a85a10eee051c10585512b0e120424589ff0b361d14482854491eb16840a380c7016a0174269859d029d1dde2d08147018e02d427e877725ce3c6a3bbc05d13c516860a380610b4213f46be8f4f08ae3d422d0c1470416017c02e85a10eee3d447108fb5217211740da850b226a274c0a4908d208200fc12d80db2bba019a3bbc20b0b4212940a3855100be017422b84552b4635f46f58d99129205240da850b1b7e038c2bf87770b521c743b5851700a6578450a893114311dde02e895b1b3116860a3820b00c23d3c8908149207e15fc0308e1d1b1240fa284c6fb0e290fd607e8994828f082c02f805d004e0fd42d085950a121ddc4b884a508be051c70a8e451b3e37d407282e10a1623e46a395631bc2489c1028259048d051e4b8855108a614044b08a05028e23d24b8c0610aa201747198e351b3615ec281896114091dde2ca806100ba1ddc50e897108c23f048818503130525c603084db143a154402e802722a244147e1849b04be0b846a38a0d12c2051c827857f11f648ea4b0c1470b491dde02f805d08b6115c8698fcb141e44322d0c3f50416154402e8053004e1ddc4b8958712c2117422d89ff1b6e38347838faf1fa2168406e825f0916351c8ca8f971f1200fc24681ab087639fa706c20b116e25826dbc05f00ba22dc7d049618416018402f805d1b6e432c4b08f9c9b6f082c1fa877712e2561c2a8806100ba014c0138db71a5a3f0c7818fab08ca168406e825f05c23f1c2458d47232a3e4c7c28481007e06ac7df8067298a1e526dbc20b07ea01846db8961220936de170877704be037410581b524593526389920b066d344606e825f05c2224c09b87950006019a4b8c77700c20fd4105805f00ba25c48918fb7217643e4507c50b1307097c49f497180c2082c02f805d08b63ecc85a958f0a0624fa3bbc20b00c201743bb8e35116e367a498c931115d1dde105806100ba1ddc6cd89618a06283a3bbc501141d168639e85a087eb0fd4284861d818a02d44ff9587278a122c8e3831c8a130184284861d1eba11847ad461d88b6115c7b4450980c214246c043f5841618743bb83f50b2923d62be8dc687eb0fd4acd47778e821cf43a18551018e031405a84d30b4e4f3c9e2461d8eee165406380b509a6165402e89ff091646540aa459580c236dc2ca845b08ae44c22cad12308c2448222fc0610b2a117c30e84531c911dde105877707fa566a45bc50b141d1dde4ff85510e8a051c2d387772b35165622d85948eef561c1f588b711ea2584229836f14961dda4b0c05d1b9239146cf857f12b7142c50248f5894a017c02e805308ae116c82c90d31f96451c06d850b11f2578245bd58700c222dc26d836f149522de2a8806100ba370c71a94bd1b36140c502477788b2116c724461d80c2117c726459588ae11748b4420b818a082c688877711ea165445b845708b618744ad9131233a16aa4adc45b13fe165402e848b0e8a38340aa80c512e9187647a88b708b6115c1058d110eee165430e895a924f0824933461d841634443bb88f5116e116c706845d00be017430e905f21b63f4446591128c3b082c688877711ea22dc22d89711c1a017c02e80270c3a3e247d78fa11a8e097c1708f9712c2260c73f82a3124d258602e845b00be3e8410280db0186014c1cd95591efa01d40d292cd0f2a48dc4b088928c3b082c688877711ea22dc22d8e0d0c3a030c02f80271a9242b481d8d4701b6069c84192cd0f2a1e6c93787e903be07841eb8eb7073655648008175091a3b2a75bc17100be42b44c183a51d960dc40ba9001070a438417394889a93082c688877711ea22dc22d8e0d0c3a017c01380dd1a9240b46a381a720d600fc13280670f361fa40ef81e107b24314799839b0702260c7f981751d6d3cce061805f2ab24b147f94e0d8b2e051c89c45d9aa1a17626a4d5b711e925c64ff859512e2122c3a2497188b6115c4adce0d226122de1058d110eee23d42ca8061116e256c2308e0d2241256e0308e0d224522de1058d110eee23d44ad859500c2017c02e859712e2448c7e190cb209e352406d8f3d22ae122c3a28f3300c2009c1fa88b7213200fc030805f2196098c06280b500ce1e543cb92370fda0c7c1028299056a08c487786251e830b9c92c48b7858622da79ec77700ba01844b88fc31a22082c47a895b0b2e413c0d380db00be) (ReplayFast.packedGroup 6 0x9e40d0815b02a2145c29a891112461bec31a8711119a215c23342798116051c06d803d0fce49a43f287a304f2021c24748f980324d7a444c0c5016a1eb61fe8318891f1d043a18061018a017c7688eb124c21eb47624279818a030c05a806100be00940b8817b12363ac40b7926107320e6c13c43818aee022c0a380db018a030c05a8061004a077c0f0817102f60f5c246891b02de056c1cd83811dbe0f6413cc3191d89056e0a3848d02f60454245805d00c234943a2859b02a1022e0308147018a02d402e8d191c3a366c07b815b011638d413c8dc3034e04cc3e187e711f2222471989e301aa03846b38e0f1262123c1fe95e293c715dc030805d1b36069c68c81df141e05ec4988d66911315dc030805d1b36069c07b81330f861f9c3e488891a3202d400c80e303be283c0b8817b1ace027434487450b2238dc24d855e91f3018402e8d9b028e38740ad82791b86069c07b81330f861f9cac38e3301c623f40ef817102f623e46b348fd8afe160a47cc06100ba366c0d380f702661f1c40d80b50032027414c88fd11f2380a47ec0e300c201746cd81a701ee04cc3e187e70f82496c02f8def0186009403b82e7041204dc95284c306e2077c0b781731b6123e605a8019013a0a6402f80611bde1adc15b8ddb1c1e096417080e106210fde0bd83f68d6f02d400c82bd013911a603b82090ef50ffe02083f781aa021a13cc0610116053471a408b88d2139c29489e311fa361c0308d1901161d141ff91a90ede2852045c06100ba366c07b805f1bde031c06280c3004a0fdc6b981330f821f1c92d87d3244e022c6d8816f1a8e0dc41c28e2b1c060bb41db820904f209343a3868d0c8a179c35b8e3a8117018402e8d9b01ee04cc3e087a30032017c6f780b500ea022c6b38487091a02747188e3305820b2424b8e0f11f2039493d408b80824aec0bb808b06e20a641d249e388d2139c030852500ba366c07b89e313de01846b381151b86068406a8a0e93df07c4ade49e38032361c02f80611bde01746cd8d19090e123404d8e311c6601e424b89831c1e0b840728137034e06b46e195611b6111a608a846891fb017494f44698a2e515c4f7415b828e018402e8d9b01ee387468c8115018602d4012801913c611a447e8e350a06146c71b8a190b5629443a1815b1c564f743e087b91aea35e46d8816f0a7a0e6cab484929af3018402e8d9b01ee017c6f793dd0f821ee46ba925b05da02d400c8d791ace4d4c04e82c11bb60a64701820504e935e60208177023935d6030805d1b3603dc0b88195023a01046b3415b87ee018406280c31a8e36c40ad856907a9056e3a1806100ba366c07b8d19016a00641b8839b2ad2359c020817702b604743dd87ce9a8f030c0128d469ae7018402e8d9b018600940d981ad1c5636c46a3c18b070205ba528c0611a3204543a28a39a8ae361a50cc05d0b32054247ec0611c3a053450c80611c3a278c234814d1c66370c2c88e370936278c3b9806100ba366c0d384691c6615dc02f8def018a02d4ae180e305c2014c47e87889433051c03089e30aee370c2348e3301c6283c68c80b500321d1450c817102f6359c344809c9433051c03084691c66038c02e8d9b034e278c2bb805326fd283e030805d1b36069c029937f00c205ec6b380c3016a0184012801902e205cc6d6809c93eb05ec9cd49518032009c167823688d3278c0a3811508d227d429a80611c72294431a895093eb27d402e815088d3051c02e89e313ea045423481509233010406a891888d3188403084c11c3a145c390846910ae233438b8a5093eb018402e8d9b0b2e167471b85031c69278e06380b509a601847198e1d00ba366c4b08e35029a370c4b8c9710afe288a4b8c58314452586281851f0a460c8c51449318b36123c3a248f985c20b9c6fe48f5a38204d23d6c3fd27891dde93580668b430a8c04445638b3a561a105c55f11121f220a3c5a1028e052c105443b80ba06ac0da8d8e87eb017c6f980e31b75082e1058777094a16844ff81470aa2031406180b500be014c47a88f9087606d428589310ac611747b68f3f09161204246859d0b363d9c7378f250e8a01e406983f51a22578478a8f4d1eae0e041fe831f28e24f622b1c50b036a15dc25280c7018a017c0298d851af21eb46c58481091a16742f68d831aaa35d4473840f01aa2134428925110b6221492a84710ac60bbc32287470d663632498c20b0eee051c2d088f511f210ec28585170c421c84498846b10ae233438b8a149263051c2d0872104161ddc47a88f90876142c0da84a513fe017c4ca893112c212342438f3b1e9627d47b1496180be014c7348e5b1cbe120473380791a2124c64ff84a5087606d439089951262120406980730a1606d425286430c82178c2f3896100be014c6888f2904ca24fa4b0c05f00a63cd47a48f2b11ce4c4c966493192e23d2a21dc4a513fe031402e8f05091612342ce859b1ca63bec3a281ab087625d4780443b80ba35cc069803b08ba3c2402f8eff00a60064013825f05c210ec91f89611df923e647a87770416017447c850b2b0e3c1247cc8f504161ddc25285a113fe051c02f805d11f2117449895871e0a3cec0da89e31cd2121c2488f6313063d2c4fac07900a634424f1c9ff2b0e1c844b88f4b132b292c4c1d59b07fb0ff49df497181a6))) (q (ReplayFast.packedGroup 6 0x123c01e806113de287493087950f2e1efc3d187bd0f523b9c2308ee893df27bc3de827893df120406e803d00ce1e543cb87bf0f461ef475682e10f5246944f747a980c2009c043808902ee168414c829d0f523f94a3d907293df01840298eeb1dca25b60da94c492c3037401e806100be017400c80271f3a3f0c12f846108ca3f040338fc70f2e1e8c2468e7901120a6415192751f25246e0a6815a92230a8c04247a980c201747c9909501ee4f722a9c0dd00c2017c02e8fc32196450c12f82e11a51123e1fd959a8767123426d4195832a1d120adc08b028e01840ad903f091e40dc1d98f210596018469889828767018401e8e9901a60ecc2a987a5010d154e1d980611d32034c02e8f8501ee017c814803d24d21eec03392cd023a098c81084e713a6414a1d9c0611d32034c02e8f8501ee017c81480c5018602d40128171123605bc1b887a9209206cc17693dd245a1f1c12d87d320420ecc1eb831905320acc2a990308f530094061816f06e2031405a806107d652ec81892bd0aa7017c030902904120b9c06992a510121ea4460448f828e018402e815b1f0a03dc02f90290116030c012926105c21e5493787bf27ba412424781710aa63a6448d94bb02de40c41b894908aa7051c045815b00c2123c0b8805f205249843ce881b05c2097c06e80b500324c6404e448f80c201747c280f7022a017c81492610f2a1efc9ee90490f2e1fb43dc87a301ba00f408e84e7091e4134030848d010e3a62247c05f00c240a412f80dd018a02d40148019004e118c82989d3086240842e48205010e08c474c829905360274818828f28f60e740cd415b828e022c030805f00ba036c0ad848f1222154c05681a71f3a3f047d588fd24c21e7c4a8c8690995154e045814701b600f4030805f00ba25448648fc1220603dc930825f05c21e543bb87bf0aee234c4b0915111e6154a4a8c08b028e036c01e806100be017423188fd03be1f9c93487bb00ce09e44b692611f3a2544867496d80c201748848fab12a3274c07b84e70239248e030805f2b1e42d2488c911120123f62bb88fc9223051c045848f1246118c230891100c201746968fc3100a3f1a491c48f02b6022c0a3806100ba3f04488c0f72b360f5c94d490f8f2a1efc09848058e4226522a9c1a701ee036c01e80530f2a1e5c3cd87bf11261ee43f488d3023a077c27385770aa65762247c15b0116051c06d80c3016a018402f805d004a00640b8817b02e6123c8648fc11dce403c0d3809d02de0a641b8890f24ba0adc84b90ed259a08141738804921f01740308fc100be432488189152629123e0a3817b02e2022c06d8061016a017c02e805300321184231890f091e34b47d98f9d1cf23f0c7e3809d0e42121c14c89951f7e3eac48a8079092e498412f87950f3a224c40d81cf061d123e01281710186051c0458463121e05bc0bd848f02b6018405a805f0032244450e8d3b216a3ac48678721013a265424384912152431c03c849712461adc1c5827920ce430c171923a9247018402f8d3b0e4226549e082d29223051c0b8808b08c6243c230817b00c224447688eed1a4a3ba4390899511963b12488c48f0116051c08a80b500ba006404e86891222053c4ff89829223121c48a80b50032027434481a708c2036c03089ff0e8a248c488849b0986125c8a6914b0b22288a491c079262a440248ac061004a0b8417682e721fe52ec86f4911834e03dc06d95d6921f05cc06d806100be01740298d2f12363fb48018f7b034e121c248900d130601e424b8ffd10fb498417087d0891f056c045814700c202d402f805d00321d0c39e8741091e16a4487887d02e205cc48a891112363fb404e848705820b34806900313063fe47f28079092e3dec13c82e7247524560308ee713c6403a43ec08b028e123c0ad873d0b5616a42a8887d0aee036c01e806100ba244448a80670f361fa40ef81a7034a3dea48ac3a10746031405a89ee92231d0c4f188fe921f056c39e848f0b5215442d58743028e0454041817b10fa066447fc53d092521f628b85310a6a243c488892309ae1bec287887d286d123e0ad808b028e00f408a8901091e2454041817b12da066450788fd00be018486488ff1432097c47c82c3220524560ad8901091e051c08a806112a2066448d8ee711fa24524a8c48f0e821cf43a1808b028e254450c88fd128609e41c0c3fd0701286606d803d00c2017c02e90c91f82403c6ef9096891f022c030805f13c6123c7738eb111fa28646bb8ec49433017c0308eb10e821d0c06280b507fa250c18c825b05863a92480c147022a01740a7448f828e05ec4f1896d0e86022c01e80c300c2009450788fd143205bc1cd83851202123c8764a1980be018486480c5016a009c1ce83a307420a3c8768a190632440a50cc17b01b600f4a4e4a0f834e036c06280b5272e24543bb8299074227be18c88f904f125b60a3806100ba3ecc7e08e7911fa25b24f1c0c3016a009400c81911afe02724b6c743018a018402e802702f624541ce83a3051e25b47d2848f853a0a7c247415b82b6069c02e806103563f140a381152b0e24c62c7815082b7031c05a815b09a51f969549260891f1d0403088f9111241f21c0c0c5016a578a13cce2f00c2570412d907c82b70e04246808b028e036c01e87e724d2019c260811500ba) (q (ReplayFast.packedGroup 6 0x2d402f8029003240e488790ab01b6069c21889d30b92420412d92cd040a1ddc3cb817102f61fb476492c704610916298845d08ae0914183805f04be435c4e99068848b117422b814d00be091486b88cb20b50916298814d0f7a27fc07b80dd007a019c3ca87bf02b61e5c3d1857708ae018402f8d87048a55cc86a81a70eee0fdc2c881731d6a1d144f18ff0848b037422b82e111964f1c8114151828e022c08a805f048a116c22b83b302a2117c869954f2b36443406e825f05c21ef49e3909c82a3051c08a805d02a2051c08a83b32a9e165c2bb808b048a03dc240848d07c2022c22e8457028e00f422d80c500be45ac86c8ef722ca23dc039840f24c21e54a6487bd21410ece045815307660fb4285836d14290fb604583b307da091422d89ff028e115c07b8153022a017c02e832302a207342c58895108e561c22f90d307f2275c4ca910d24c21e543df93dd07b90fe602f90d307f6443412f895687db28a44ad83228767031c05a84d30116091422b845b00be434c22f845d028e04541d9850b0a1a1c4446788d128ae224442389d3213a096c4a1805f21a6427412d858b0b0e153474643b3828e0914045845d08ae00f422d80f7022a0174502871702a2233c0e688910b1616340ad854b0a9a4e243e04245848a56cc0454245828e045402e815102a6022c0a383ed1c8a126426d83b307f206cc1228e2c87f303dc029924300e601e46b684871c7d0ece06280e5091d09161d98147022a06b46da8d47147209121d9c15301160fb422f8e45028e03dc24c836908d204541d980c3016a08041fc84db039a346c02f8df500a6490c0da8e4f0646272451489951326250c70a82591085136e02f8df5018a0b84247d19d1c2911a668d80d901ca35b470a849113050ece06180b506d208041fc8d1b00be37d402983a705da06cc1d9924301ca260c70a43f980e601d46b681891b690fb60458147018e02d426980f70aee165c72583e1836a1294285820b02b50ece02f805d1b0e13fc36d86e306cd09160458d1b0e8a166445b8e4a82a7022c0a3805d0032009c1228d9901ee054c71084992b460ecc0da850b07da382c1f08041008a35944d18dd687c30fe4122814700ba366407b81530b2a38840458499076606d428583ed1c160f843e087b90f462404ad1805f1bd6345c06280b500a611a46c389d31bae08143bd840f1c3e121c9e78d6501b24af4044446980ba366407b805f018602d4273811d02e214c410083ef06b90fe6122894887db01746cc805f1bd60b84072890c87672404122808b02a6388422a859500be37ac030805d1c4a164c51f832314520d741d383b287c32404122808b02a6388422a8595028e01746cc80f700be37ac03093dd1c36056c7128593147e0c8c51483b39c2e28b43af875d1c5217bc50f861f0dc20d8a13cc04101ee069c98283f6848b091406e80d30116115c13c90f7091a3b0a13cc24501b6034c045845b018e02d413c84d3091a3a5c2ce8ed684f301840458457048a034c76a80db1af6350406280b506420c7420083f905961d12122c08b08ba115c02f8279048a42e489a92cd0f7a4232122c147007a09e403382450c3a1ef44e34245811611741228481225d0916045845d04f2051c02f90bf24c243ec966909100ba3eec07b806113f200f4033805300f2127c20782450f82158c0989046848b01747dd805f217e031405a80530ef611a412290eb24860acc0d381b30632411c1f7911c84f3022c22e8457028e00f4062805f00ba014c01387950f2e21243d18279217e3eec89a80f7090212348978edb093e103c238808908d2191414c829121d509e63ca87bf0f2e022c22b814700ba24040a985951f6a03dc9ee911904f20ecc2c9815b22650ece0a3808b08ae27fc3d1803d0186009424284871daa021c0b881772352401c1f983ec84f3051c045845700ba3ed407b805f21721e5c3dc8795007a014c8958079081e5324234908d21ce274c273811d02e21adcad2849282a7240406380b525ce051c08a805d02a5056e0da936881170ecc045806104f2056c06380b507c2449c23192e722410fb6aa4816e87c30ecc03082790116017c85a815b0032009c2b1912101be0f843ca92cd291a422a1f0c279028e01740308fb301ee056c1d983e10b2644940da926c87c3022c13c8061028e056c02e8fb30766158c89080df00be42d402983e1224a06d424d83ed21e6248c17092612bd21e521f6c27902b60fb406280b527590fb602e805f06b90f8613c806102b601741d985632242188428b805f0aa20c8c2c18a2907da0f841d3835c87c3018487981cd222e0fbc4e483e1251a1c5a1f6c08b00c209e40ad83b30ac644842a8858300be35dc85a43b3828e017413c811502a509e60ad808b028e0184247891b07664414230846522064424030848d1d8a034c02f90a904f21e5c96687bd20f909e6069806100be42a401e87a3010e1ef40b8817704f241f47fe8915278d0ece48d815b028e022c03080dd07da0ecc2468a1d04be0b843de93c714190ece03083b287db258407b80dd0186018402f80530f52136c4f784810aa61194867914f05c249843ca87970f7e1e8c9ee914507da4ebc4b6915a8aa70374061806100be014c865855322960b8493083ed0f2a1e5c3d193af12da45524f7ceed08ca3ba23d4c96101ba) (ReplayFast.packedGroup 6 0x27d2098c20512d5005e0a3808b02a2054c0a6824507da0b2400b813101b2020c0398499098227fc402838107fe36f413c81b5091d0e066c3849284f3051c045815302a209141f682c90a62393c511413184f247ea00bc08b028e054c0a8824507da0b2422a8499098227fc0a6805f002e0fd46dd8df11abe37e447e80790e4204c44ca8de88263017c0a68dbb034e03dc0128131026604dc3e182e31e461f9c6f681df02e205cca5d8da88263017c0a68dbb13fe031c06280c30a1637dc09882e305ca37b46fd875f0aea14c42c88d870e8a117c1f283d48263069c07b95d6802f051c045815302a209141f682c913fe053407b8053070214c46c381311b8a47ec00b8079081e274c4c1843d1b7236f4022820504b20b843c341318116051c0a88153048a0fb4164838100a60f843e4813087c3022c07185770932254200bcd87093227fc07b80c7018a014c6e291fb00f2103c4e989831b7236f4022820501ca0b8400b813710aa21840da81b3298e111c2388dcb1b82373c2f386452add0e06045814702a6054412283ed0592288c45b8582859327fc0a6802900320b2421885310702136c2348e3d1b8e35ac24883e101c2154a1f0c0f707c2154e4c18e1287c3069c207849f00f2014c1f04469829a0b240148019086214c41c084db01ee014c2468d6908d2356a26dc05f1be612346af4381818e02d413c84d31b8d0b260a68381059209e46e342c9870227fc0a684290592010402f84db1b7637c41fb849f081e1e84286c84908dd136e04182791b7a3714a5f82e1093e136c0da8dcb0b1e576226dc05300e603dc9214381829a03dc02f8053070212346b48d5b1abe11a603c849f081e069c2348d6301c20f8617082c507c111a64ff82c8870327fc0a680f700be38f46f98dc71ad6127c20781a708d2384c1c081330f92215422385ed100a39221c0c50b1c8e0e0419184290a6d0e064ff85310b22361c1c0874488d3069c71e849f00f2017c6f980f700a6038423443ed93fe054c2428983090e0544240824502a60534045805f07da01cc6b58d5b1abe358c22a88fd1ae223ec29889d31aba096447943ed890e0544240824502a60534045814707da371c6de8d5b093247ec072848f036a06b46e5853d1b49123e020805f1b760b84029923f05461ef46dc43ed890e0544240824502a605340a380f70116017c02981a707fe35ac6af8d630932038c47e82e108720fb428581df1ade14f4aca43ff834e09140a380f70116017c029804102f603541ff89f50f4623f41f08df305c2384a241c43709a511a6170924288bf1d0439e8743016a00641cd95688873069c0708136886f166c3a2443580ea01cc03b80c50186009401384351ab235841c2828f074605ba21ac07500f2278c2418db287c31f041f087ae87f34a9440494cc87db1f9c3f187c311260f8621c81328593053406380b509a63c842cd8689018a030c05a802507fa1d1418f83a305920e6c0b7959512390ece06380c5016a1c849e28a4b09a6190c18e86f1238d0916122848d07c20914045845d028e00f40a88153029a017c1d9902f1d221ef406990170c3a40941328e42876709140a983b313fe122c4c143b387c209140a88153029a022c0a383b301a6037474a43b3829a03dc06380b5076649843ca87bf02b60fb49b28e9e87db49843cb87a3007a0fb404443b388ba00f407b80531d2a40f41d987bd20350fb614c80f724c21e543df93dd0f2e1e8c22e803d00a6009401383b3010e0a740b8817707da1ef47f0904b28f640ca1f6d01f203252ec7eb43e1848a022c22e814702a2054c06380b500a60f8421b84d3034e036c01e80f70aee163c298848d13ea0fb40ad93dd1dc64f4476643ed81b6031405a87c323821f9c3cd81e1259a0f5c1908ecf13a63a821f0c0db048a051c01e9587091a05442c78577034e051c07b808b00be12044fa8eb31d72127c207815b0f820b1642d846e848b022c22e8457028e00f40a88153029a017c4ff824507c2036c1f682c521ae1c841fc8067132a1ef483443f988ae017c07b87950f7e212446984350872121c23790d0858b036c22b89ff00a610dc162845f0e4211a496683f888d3014c21b845713fe00f407b87950f7e234c21a8491090e260c885908100f2532222fc0db08ba115c01e80f700a6565c84f8067040a1e543cb87bf090e234c8b1843500f21dea162c053086e115c4ff845d0f7a124488782c5111110de0d380db01ee498412f82e10f2a49a43df923711a610f421c93fa87db115c22e83ed086e1ef4779443782f6036c01e80530032009c09887c10f464d1404243ed81b6117422b803d01ee017c029843707da435c1d9909e886f036c22b80c70186017c75a8ea704b64b343ca87bf246e056c46993dd1de210f477085752af61d7c77a43ed8e42036c22b89ff007a03dc0bd83ed086e019c3cb87b9131910de4ca906887db1c8406d845713fe00f407b805307660fb493083f9932a42021f6c053121d0ece03983b287c3115c4ff845d007a03dc02f80532056416c1f08e9d00e6034c3de9023076708141d992cd086a524a1f0c3e10f7a408a1f0c05f205600f402982050922121c4c19057207201e4207949324c10ece102825b00e6034c96687950f7e48dca648133086e02ac12442458a6215dc22b845d029a09141b4959b007a))))) (q (q (q (ReplayFast.packedGroup 6 0x36960b0819c9b470f2c6d14d7b918e21b4a1648bf8e5a16cc37c88bf1af5368e38587669b4347cc9c04d9f8e5e367637694e49b370eb494191ed2701365e8e6920b25053646384861e9b1f087410785e497132e244754d8d8a3a14a46314d8b8a3a14a46324d898a4e45ba6c3c51d1765361638a8a0d918e207c4368a0c9b0753ec2784d8181de134a6bfd5cd0e2d29a63958a689af7231c3894d0f915222b446391e71a1e1c4a6b9c6370b6a35ca6bcc1d9030935dea2c84f49aeb1c846df4d738e0a18526b8c68d18f135be3468ce29adb1a346524d6b8d1a2f22628c5210a5631426b4ca33118d358e8b8874e9ac3014411e4d5da8ea0f8a6adc631265d340e26b8d028043008411e46d18da21d126acc4d718cd355e29384f69a8f0c5c16d4d418dde518a69dd40f23e649fa698c8e50e2934be2d9868d0cb934b61d68bfa9a5315542c44d1baa7e1c445dac6fb176934663a794672a490b2628c811b03b20b244874d17818a00da68ac12f0a21340e08d8c678df650e260cc827066d0916122874e97632f3c3a78bb091db228c476874c971323249414a7f955a046c6564a75a3ce0cda534c8a9118e4a0a530c057248922e61d688b894b71bdc8be4a5985e60c82528c11b09ee53ec19d4a4b8dd227e2522c6ed13f105fe0ec817e947f085417d82969473046c0ec8f1a945b1c0c3b24a29820604b2511c1d91895287e29285270a32319a50cca19155528760dc8200943319dc5524a1581ca2052507c68d22b127e6396867713f128362788a058d9a0cda4ffc72f282927e62d8944893eb1cac37b940893df4a1c38b49e38e5e1cb45c449d78a4a149c5ce49d38e561cb45e749c98a4250224e3cbc30cee2f2a4d1c0df26b52656340944a900706bc40144db81be136a029c62300a5054606a8150909f037c427499380b253024c6c0db03bd25c60da91c292db0ba4969496b85da4f4a4b0c0df2499168602185a092b706c40af49578cee550a4a8c2f72969252602093ec92870e74a28427585d209d249fc0e12431248e24f91a0923b06dc8ba491b85d63062473c05b11cd238601d88e091bf1b9c46f446980a211a21fbc04107ed245633b94a692230dbca98490f8a9651aa460c0d311811ea63b687a8921b19fca2149018ed2377247ec66523c123ee3b491ee91f30bec8bf47b98f72267a47bc5ef0c3922de0b48544915705a4444c5430dc60e5243ec07500ee503a402c4bd05fe033a3f7c30708111fb611782ae8fcb07dc2d447bd82d211623dcc685146a19d403980770d121a045268977281608bca0f88aa8f630cac1af47ad877a1d8a3d4c3c12ad51e1e018801d04791dee3d88001001e4f923bcc5b70cfe17923bbc0dd0c391ade37183628d5f0a6c99346ad896e0bfc33386b08c3b4fbc3bc459b841255722cac76b0ec9162e026812c8b071c0437d86ff1a05154e1ca82b3239d143608d9464876700ec1d944db88c24e7a247c20505da091a234c2b30bc6117e107823a88b313742a1443b838a518221ac6e525a20ffe2e0803687eb1bdc90b874a87cb17fcaba42bf842a476a15dc5e300a208ec32182bb057e1c743a243b381a64bf20a9c6810b8611e43354147828e054c534822d14e9054e113822914fd051e52c8a61045e296a098c6ad019a1aba063c1ef07421db4203408b80960272029c6f90b5e552c38940298b5e188c38988c7112e22fc39885d0803317bcabc40178032005c045814700ba017c029845b1f4211747e887bd1f2e081422b8fcb0c3a3ebc170825f24c200a43ca405380ba017c6cf8d9308a611646ce8da30c3a365cac380531b4214043de8d9104b224fa029c05d022a291200cc05d002e054c045801900a6031c0a68d8e818f031c05a84d308ae01740a68f8680a7006402e801702a6022c0a3805f00a600f422b845d13fe04c4ac38f9f1f9a39f4390899507ee1f947d64131818e02d426989ff08ae017402f8f9f0922121c4c18fc91f5a127c20792610a1a1e52029c01700ba0064ac389711b39006600b81530116051c00c813108ba163c2ce805f00ba014c055809f07ea06ac7e98fa307661ef47d883e51f310fd604f80ab00ba017c7c08f8d07661ef47c18f7f07cb097c9e3405388ba00f42c7859d00ba017c02983e51f023e347c5848d076612947398f8300e6034c12f82e124390fb63ca806687cb11742c780db07ca017402f8053091a12047418e751d0239ec1d984a500f221f473b43e581b600f42bb89f48263006402e80171a2a122c21b848d086a355c02e80170032022c0a9848b0b3a163c6d0843b094a363c2bb8147008203540bd83e51b4604c414c93968263005c02e805f1b26022c2f684a51a2a054c06280b511f2364409887ad1b2d0f9602e805f1b26014c1d98d9705c21ebc3d18911010a364414c88f887c31e943f782308033017400b80191b3a054c045920713fe15dc02e814d0a62363c6c389d31b220f844c18d9687c3017402f8d93040a126417082590052038c99f4029a46e567c12440198116005c4ff805d02a6051c062805f00520064013803d08ae11747e68f9f0e4205347c380db0a6210c44e985c91f2a096c10292cd0f2a1e5c42487a30fda0fdc1188e7d053226542438fad1f920a6c24f840f08e252e47d3438189aa13ba164c86d111a163213cc74b048b45cc38a41518082) (q (ReplayFast.packedGroup 6 0x195c11385b315f13b365d084290ea63e1c38f8ca70e3a0c6c5bc8c47163631ec185852521f12e865d087530ed23e1a635c3cb1e912e86675839d0d0a05a45d0832b1f812e86216875302d21bb46358ce50e5a3e4c45488e90c6e35bc2128ba1074e52dc6714c6b8ea605a46728fd118a61544675839d18d63e1a65ac685085a31447664c6b8d0a1cd45d5832b0e0e2d541ca83911f82135413882bf074e18dc38f83631ade04bc3a888e911d6229443d86570d7a16cc65a8c6b0a3614427f0c0bb0ae93426395872d1a113f762a58587111a21b4a974a218df628848e94fd7841e3eb27e8c42919293f262148ba89f832eac8e785e49f631bc42da94829f133ec441383350d8e1b04a044ecd873a2eac34285e5084a47447e04c97994e19e45a84c87993214ac62e47918f2213ca5d5c6e10b763cea5d0c39d07220e4c0118331190d2e5e18583da93af275c5ce8bbd0a4a2eaa4ebcba113ae14ac5cb4ba1973214a45d047539f0e0e740b48c53192e1d5c1c883930dc60ccc03f8547085a1d4a62dc0bd1f11314e76688b698a301ec04080b30182539a011c07d00463f1250fcc53143e314462d4d578a96355a6c7cfbf071d31c6013821f050e033a629cc5322de31c264bc6851fa210b4212839d065651cc64782bf1e421c3464386411b1d321e7e48fc098a7321c64b852318a53f4e8e286189fa31dd47c34c8f80fa00b479d4c7198e2146c65d4c5b991e147c62d4fcf8dce22a27e6c4b5096e3a9a7e5c4b50ae93f2606282909f8f06f40cd49ef8dce27ba7e2c391072601fc7df4fc380fa01fc1c94fc1873a3efc01b81651e75279e00b89e69f7f0cc419980369f7701f403d819e9f6b16ec10f4fb38dda47c27d8c8d1282d3ebe07584d29f5b0bcc1484fab85fe1d8a3a9c169073a3e1c23b87530eae534468b91e89f4f0e3c47e86e49f4b1db41de87649f471bc419885bb0dc93e86683867917013e7e2d9868d28ee52da7cecd050cf22dfa7ccc6370e513e5ead5874c9e430ee47904f95844e0cd27c9c67916c53e3630d86171f1712ec8e24f898192072c8f44f878de21a14ab343f58aaa14841fa4f498e0e0cac1ce8f489edf1bb47b74f8582d23dea7c1c19f033611cc9fb4f81810212cc75a80ce9eff1bb445688bd23ce203c19c82af0106542a7bec115039a066a7bdc32b07960e427b9c32b07960e3a7b7c8a91edb21041f14f49871e0afc7a44f6b845e46f2759d47307723aca7b3c2a306753a9e3b48ea69ecb33cc3178c7a9ec733cc33d8b7894eb29d435d86c72a293d869418f5fa2fa231c36595b09ebb1b04adc409d808e02727adcb7d0cf633da7acc6cb0bad3d5e08a8f558a66515a7a6c6ed0fb61f848f387370d8e0cda0bfc54d02fd3d2e290852b18c53d261b687b09e8f08bc1168aba9e87479caa24f3f8e1a17043724f3d845e08b45604f338dbe1b6c7994f3b872a0e4417e829094eb1b9c53a4f398dce502279ac6f90df6332a799c2530c3d3cc637394129e5f1b841c74a759c9222b43608a749e5716cc2f84cb38a4632ca794c22716113b8e77189149e4f543c19d4f2586560f1c1c744358e1a10d2791c68d0caa4894a5b4b558dde0cac38386e4969b2d545a48b3d169a283c5a34f2186d21ec278ed1d92a7d3c6e19583969e2f19dc8bd95429d630c1c7584f058caa48947824f158cf622a244ed5432a36227255ac22f045a2ad2787d1bb2a853c260f781a09e03209c7804f0780a210c2782c68d0dfa1d2a781c22922f93c0636083349dff147465e40e781ce027277ece651df7142c7364ef7844e2bda77ad4fd09ed171e08d854f0b8e2452561c22d15853bce1e494989de315543a54eed8e0e0dac1af45f1887a18a429185f09dd705ac1e785430db61d926c1c4d71b0517c638a88cd113617c2774c1cd2839358e1c88715074e358c4624ee78bca10b4a1d4c939b6a324a771d50d06753b8639586f71c913b7e43995c49daf15543c94ecd873a11cc0b488ab0a861b8c1c882fd090e0a440ce8eb5004e5502764c5250a3231a268cc5551a310e061c086e49d8b14fc3724eb98dd6536a75bc715118e225c48a4eb5812207b40ce4eb3857e1ec2758c1cd07c53ab631789569d4f1c0c3b04e778df239da455c39d11553a961cc8d409d3f14742938cb28cab16cc34686549d3b1b543a24e9987320cac1dc83909d2b149c748c11b1b093a360ec92da8b8f227444f882710e6171c19c4e838a4e361635f8d8487bf1f8442381d90736472c1c78159074e50141ef8083060e0b5a2e3c6cd09e9108621085c69d0314dc85d4e7f9e2e3c9c0ba8e709cfb13940b685429cf3020c16d4e778c461c4a57dc22d15f539d6412882710e61cdc36284f49ce70f2c727c70b0ec9392e08d8a05940a13d2724c6ed2811391ea2c84f69c8b0caca424e438aaa526a71fd20d25aa23c271ec677115138ee1e4838e9c6f1bfc3c94e358e5a16c433b8e33a376174a522c99f148a28d2718c7050c3d35a66b487149c5f35ac4574e2d8c5e2e6a715c121265138562c491d70e21384e37b94009c1b0e7c6a04df9a7b6169a65bc52b0a4632da6f9c7691459272637d89c89bbf0bcc14b4ddd85fa070c1ea4dcf82b2503a6e5c5271af61c5a6e2c1cd07b93706377876f0e8936de18383e29b6b14846444db18cee4ffa0f1c1e3019d36b608a8159033d) (ReplayFast.packedGroup 6 0x159c01394988c5f190c30a45cf8c5e18c45784323864613ce122877303ee0e741dc918089db0e9c3f7432386563d8c279839d02d20c8c1c88f3b072a2d5c1d3821d04e20afc041884311da13b4a1988c70b9e202c5e587ed16f113b65e98b811a0e335411786fb09d923b65cf8ee117961bdc2e788ed1a361a2c6b58621174b1c3430b4b9f8dd22f4c7c48b80908730a46578b51175208bc37b884296cf1cac3968caa89e70cac2794b6196fe08bc5e84b57848a0e74a6f44f396ae13ca0b0c39d02c2316a279cd05195a09141ce816907220e5413882fd163a15ac0f3943d116e066c26a846d022a36c4453886f09e52d661148afc966f0e740b48b3707212d5e7a48b37878e0f2458ec39d191e09140b48f3b23c6009c06784730ace22da586c3cd1f560e3a4fcc4d1099e033a191c2450ed60e7464781690ad20e4479d8eeb079a009c8f18e35019d09161229031048a31ac19189f919ea2cdc586854b163a327259bc52119812c365868b1d865638da586c32b13f209141918c9d1982135c8148cf718d633d41ce816907220e9c68c8f7d18cd27e6195902913f22c7471b854b048a0c8c1ce8b0d194632240b486f71ac52c7671b8323048a27e45869029073a05a41c883a7163a19e45a58b7116ae51947be8d18963b0e740b48f3b004e0e441e483c7074e40a47fc84d5064609144fc8b0d0dce1cb446c8ed710e613c408a819b1f06073478188b6961b3a7c6da49c98dce27224fcc323205e091619582448ea33d742e942459c6e09121ffc5bf07fd09164fc82450ea22d84117867b163a40a467386f71ec218c45864751989240a42d88677163a27e4122839d02d20e441ca83a704e21d4459b86f71ab62bd428e8b02966f3bfc64c4751966e1bdc3a84b3796ce30ec65e822f0df6210a4fcc245177209145948b3716b21bdc4fc8ac896b309148148bbe966f09146358bbc964f47f42884add8cf63d624fcc5b10cee2f3a471c6f71a610916624824491331d3c70988ea8f67152c5d447518e2a173e46388c5114a45c46d8920d08da15e62a88544848b38dc4fc875119921bdc3a3839d02d23fe41c88f3b072a1b6c36f83a7078e0f240138271057e15e42c082450a963b8433b8b59166e155442185cf1c2d09162c086f7048a2d1a2c0c5210a4e2d1a2bcc1690dee0e7433d822f0f66152c44c85210b0215e471f8c209133210c61385b11ab62b72421c8431efa35a23d9c22f0cf605a437b872b0dd20e747bf88ad11521e4c365889911d215442aa85d30e9a1514311868b1f02187c66347519c6e27e43a38cc9073a05a47fc83910db61b7c1d383c707921d445938b250a4234647be8ffc8ea30e740b48395057e09c479d802707220e9c33d88e30a962e9c5cf8eb50aaa528c3a884730d161a342a287b31749238e3a3872b0dd222a445e88e311d2228c2a88bb12aa636c248ad5b9122927e671b89f89eb31ba41178ec911593c0e2a8949a9d9322648f38f59066933260b48cc9163938de0b48cc9873a0e4437984dd0f7a3fe43ae900e979f18c478149f9963a1b9c8148323195e152c29389f916fa3d6c7c48bce93f32c748148caf0a4e152c1ce8169072a09c4373872d0cee22b44fc886f08da151c45b84d50aa23b2258ecc6b064633e46358ce9163a31260b48e98963b31ac81490330a962dec3748d09073a05a46248391163a0e9c5c188a911d21d3c5ae4c49a0521b8c7fc4b1d98d640a468486e916f640cc2a58737102605a41ce839504e233245e68c4920422c72664d0330a9631ac8148b7b073a323c0b48391072a09c479d80271a16087415f83a7239e1ba475a83c918e211cc2a388b70aa246c425c87511e661a3471b8cc896f719ec33b8b7aa06731ac656503186463372817cc6b19f140b607284c89f1308bc7c44ee390921e821fcc2df07f13ade138868b0cad13b675b84ed1dc540ae01e825f27bd40a61ce8f84a04753ec27a455fa64a22142af4097812e068280cc6a90c7935be6b78cea958708bc5614b2f82b2066a561cac3165d1d4680c92250ea14086117830b05593d8e7b186790cee2db27bfc22f1efd407e093853309fd23b647690198b62195a807d4cf1e7531ae0b48c6b06460e747fc86e309ba138c79d801f0861400e1b687269daf328c64486ff1dad40062a58b509e1f1cb47874ffd965e51945934ff982d20e742a3943d08e6316c2ba4ff3845e3c66adc8f189fe351d419b4fc98ed223ec25e8a2c9c6b15c4239854485ab018416a4cb58c4a51b2629c16929f1283e20e84508ea71ba471a471f80a208da191c323141e3f22191ca0f1776283c5e58169141e1d4c7c38c530ed215441918cb50e3e18dc38e8131173614945e98d6b22793fb638a91730e9927d637389f49fcb1494a1f91d2941f1d4c50787711f0d3f462928fc18a323192507c75318d6283a766c551074e37ca507ca0f02d21d4c6298551064632d2764c4f11efa526a630c36d0e492eae1a1838e97430db43944b4d9f96151a507cecd0ea618dc0988ba11f0e1c746298b4d271e3e8433c8b4316b6283c5ba4b4d873a05a462d855117563e1c38e86850e5a18dc098842906562d541ca839109aa14e413883a7271e15d4257849301062d34657854b1d923ae25a6c72d0dda2d342a58eb90f26149428c86fd18c12d365a68d6d0ea223a440588a5055e))) (q (ReplayFast.packedGroup 6 0x188e3119243163d491658a8acd045e2b025e2c22704522f12311d2451626188c58b52458c5618c4677524399f2189c67f52358c6633e2918d50712a90f8602182a307c216828f8c03f23e1489601f8068a43f095c1a5920ea43300ec042521787420672905d4d3051d481e0e1838b27b147f629186fb0c6a1c449058f94a3f7116c22e8f70a3eb178c8b951f3a9a647728f8c26500cd47be282852ca3db00ec03451eb8a620da40ab51e988da15028f0c1c502dd476e29885aaa3b301dc03a8e86a3af177c8b948019cbe39644008e5ca3a3069c94c9240a38705d40218086a37716d431b85e4a3534ff422091a1801e0054933518185f24bd48cb517f895212742c351178cfe445a8bec4a90d3945ee23d85469ebf15a42a14ce1994614c46704f398a9e3ce23a8cf5f0d7a1d427afcf5f0e2545d608d854f1b0945ce028823ea2df094c11b516b8a9a526a44cc521113145a637c868d0e95459e3408d40a2cb11fc2a05163904e49fa8acc05117d5455628e90d32865454e02e8fc5021200da8a8c5ef0bd6449a3bbc2e10eed4536145827d0489452e0de9234a28f015497451458c0e11328a1c33f0696283a899c07f05f6033a895c49f081e10fa88dc0f9034a05724c6c293051e087433543f38afa06ac4c643e987e60fa43a251198cce4baa88bc5b70cd943b68768840a22314cc8d3510fa39a4436a7d890ea217037403545898aa21622883c54b2b8944162de90c8a20705a437183909d07152c7415101ab523c0a87fc4d70a1e434443c50ef82d20e741c850ed90560de2875c0ff01ee13c21bcc32706f1438626b850ea1bf20ac1bb44f78a9e13da86cc6e10db20d8a86bc72f064e1e2a86ac50b109d434e46390d190da5712866c39b2821432e86482851e5d43263419418a18f184c6b1496d835e25b23f2c7730fc9168606b85a0929303544a44a2d8ed228b2818c687206130463958c10a18b1c1c3b7836d2a51430e17892c280531ba401450ab80ae490a850c1a925b13db602b94789ecf069c7ae48d38ff21e6c03380050491213e42784572382234c009800327c90aa61548f669abb35748e642a98e620a9c1548f6c9ecf22a4456884123ce3d9c1f14f158dd23c5284fc58728ce2082723c6eb1c8d427618b8315019d419e3b59066945b1c0c3b0830514591aae38486ab0ec5426608d91cca12f03bc93c509584fa0e4a840c53109fd41d62398540a0e70be4a575069878a0f0c06750678ad216a27f8cff11e0541760ec854d0b112396472953ea0b70b6c16c8315052d351e0478d46a0af012c0278198a09b02e493b504980fa02042a34fe58a963f92658c13906c5008e1ce807d00fe02f405f93b70045321666b8c850a3632c268bc0bf1a2d411637086d906c1410e3e68796a07b1844372503b874207dc0d050398e1a186a81bd431037a070c0ce5033824e3eea818c5bb04661792817c107033d4086859825b1c352ec601b81651f89160e2c18bb0a01f09cca294ffd84e60ab27bfc3271efd3fe609395389fdb14c48ab422b845649fa779c2271de53046397872d18213f7614d93809f5709c49c04f8980fa01fc1ca4f838e7a06827c0c3ad172d3b2e86e952720e12fae0408bea9d7f072c1c84b018a962c02754cea921c23b2c14f90829d533aa414d82a31d7d3aa6754829d20e93dfe1d683789efb02cc05f8318977b059c5de4f618aea15126c6c2f305f219b238fc5b70bca01446c6421184221c7a709c03127e92fae20a803697c7384c5f1852917d5384e2938e129ebb03dc0994f5b85fa0a5a5c6cb8d165909de32982768f1f1e3c19a4f599c4643e412f90ba9e930d7c0a283669e6b0c0412b4f2781f24eac95a896c9e070eb41ee4effa3ea49fa779cb9728ea49fa775d11b22721d2489e4ee18db63e3276bc70d19961b9275ac03d00d138fe1138d3a98ff31fc6eb959120c938de113830b055538d6113826c9c2714ac5ef4db5844e49fa5e6c363021a1b925c6cb8d04e62f326d8c45508c6387259ecb410a4e2cf26c6c5b70ce24ac42f24d698dda0c9ca8e4ccb865a35a25a9cb4516ca14945a948bf8dce22fa63fcccb18fd35a61978036926f005c49b4d638606095a698c6f71fd909e637b82789a2301646884d1b875a208494e837a9997099412c8dea991f389c87d825f217d048e26f8037024613fa643c551171131ce6478c73190d33265fb927f175932f604d849299331b8c1af49ff8dda27fa647cc85196214946764c738a52149c6394be18a522f82645d11b21f20f648214c89875a0dda63fd0a72b22382a3bdc05b0ef531ae08281070dc9078e0f681e298cf06f41ea4ba7974e429c1318e0a98b71bac7ee4c5786da0d7a61dc99925052f3e047819c977b13942a14bb98e264a0c79a4bb18df2332a5d3c26104d637aa444c3a30b6e1a0c142866d163a05a44448393060a1d7c0e593b697132e24af34b1d850a51ca267cbb30a462e6a191c22f1e4d079e1918517065609141ce816903ce478c1ca8f3b0722133c0138ef283cf0e740b483951e76079c1438b1c968f31fc2918cd0967f2d1c294851d167d2d1e5a3852316792e7e6c68c570a46322a0f3c245073a316c0f385a48bb3176419a4b578dee23b637d8cd4908708bc7b047ef82d2151a3dec2a307650c8e191832b048a0e740b487bd07223cec1ca91e302c2) (q (ReplayFast.packedGroup 6 0x2b82509cd4b04ce09a412e8de8941309846e849f38e0e31824f8c36d06b926e6218899b806a45ca326c01f006a10c22e5c5cb230508fe06080b3010201ec015801b00fe01f4326899b2a0204b494e85470dbe19c424984d300fa02042a386df0db608fc06080bf005e188478591c50d6618544f58629148519364cd864c936b1cbc39689b8936726cc28e8527141126ce4f8852113e5266e03e80810a8a540403d802f00364694a958492930f135c28e84f08c9b540411f864d136626d44fe898700f601f40cc86e7018202fc4d08a4f1242046c3968e931336153c509464daa0201ec03e8199047e1b9c06080bf26f62684527892113fa1cb4749899b0236153c3268a138ca639fc3598f0b144e548450949d1810201fc03e8397139f1b8c2a349c382364ba24dac9b30d024e824d9d231047d266e040807b00fa3c7c4cd8fdf02f63a3a4cdc08100f601f478f8f10930f19d49d08a3692e7030405e808100fa3d824b7c2e9215508fe060802f238a08fa4b6c3991f11257e34193a0928f1a248c449358dba1b8430a492d8a9a3a323c6d3a30cdd0c661938ff0847f08fc05f80b314aa24b44a383190642544218cc955125a02cc05f831904d209ac02a808100f601c400d807f005a01f411b893520f241fc7f1907d1d4241bc12b83490686127c207845d01a6179c7c7907b088206b4174878c928f1c1c310873d18c124d605f80b3003600b418c8237125124b631095329253098c135826920c508fe11f8a55218a220e3428c508c4f0cac7c4456580fe01f419591ca86cb18841b6913e858b01fc03e8364847f01fc03e823f058a0d961e58f1a858b08fc4c38d670aca4efc2f485ed0e8e02fc03d801b00fe00b403e8621227e095c11e8dd11bce36a46af8dfb040e0a7c1628ded12da0d9413a42c58e8e0d143af8d93058a37da2b2c0bf003601fc016807d0c4228c452389b52a66274412b894b047a266c116927f1b4e374c6e8881f06e609849bc423f930e02fc05e8621047e15945238a49136a54cc1ea89d1075a02fc00d802d04ae252c11e8ded04ba37622b2c23f130e359c31085ed0aca189c4ac80bf017a00b4a9983d504ae257c49789351bd9159605f80bd005a28ec51e89b32a660f544e783ad04ae37b211fc9871ace02fc00d807f005a01f419591cb047e15942f6888312de251c12b8dd09107359c2f6801b005a08fc4c38627017e00b412b892d125208bc6e84565803600b403f807d0656472c11f9473017e02cc518899b12e608bc12b894b063256746e842c580fa36a40d680811be2103c24f850b0aca0b1444149879b2a261c040807d0c42151c36d86df0c2a186c1a180c1017e020403f862127461cec3928a54937b05d40ef49a989fa10c24c3cd9514aa1c1406080bf017a02cc040807b003601fc016807d0c4254cc78d836d0e4a1cec39e876f27424e8c2ba832105ae08ec4de8e011c0e38243a489a8926b006c016823d00fe01f41d689cf130e36cc49a49a9803600b411e807f00fa28f44e1895f135236ce1168da706e6374a6cacd951b6629526fec07f00fa0e6c1c94db38c4244fc1b586211bb602fc059807b003601fc016807d047a0c841688f1b137a374c6fe894704ce24a26cacd950c4244fc52a4d959ace29541b5862100fe36cc702807d1b56179c1a183450c3236543af80fd12e2381a702c6210ed2376c05f80b3003600b41a186190ebe0c84739823d137b01ec03f82d112f2293c13989bc9b6718844808e9b068601fc0408e0500fa36cc2f380bf016601c43108df10c320b9c104875f1c8206c4252926704c24adc7084e9b810201ec0a68e9a9bb71c242de92c29acf295403d80bf0166006c03f802d0c4254cc11e8ddb1ace380e19082d09acf01ec6b3807f1c060a7c7be892904ce383a9dfca3b0c4e2562773c6851dcd30664ab8f17113e1b0460c53bb8066138c9dbc547275f47842a053ad8e6a4af631892bca75715342a58a94a73f07bc9cbc12728e14e261cd937f0502363a9bfc03702da3f129bdc07f01024e321c6c38d0dc94d961948117066d4d862a688a8a5530c1433648c1a55223029afc4750cd54d6e0a18360a6a7225c9a2d5b10d96175299fc06927761e7a5dbcac9176e08a45944f4780a24dec2184f299e8e3ca45af533b8d960cd2997c6f10dde190a43fc84b10fd4ca6989912aa50f4a1c73b52d58cf64b52991c1ab02a14c563d18086a60b16bca794f0f8cee3c3a97ec6f10de64bca97cc32704e60df2976c6830b7a19b2975c22d18753e9e1c6853b1f4d4ba62a78fb2a5b31bcc8c452d5845e1d42969c6e5069e187a963c28123954b0e34f8614a57b08b43a852bb8d3e1ea295ac6870bc941ce25e9072a54b1374a20529f8d3e3a9a836c47b116d3afe25e84b527cd378e0e28ebe886b332c21a4d4ba0da352c6f1506da0da097c12d9084a0db41b413290aea53b1d0c0ce4e2b89ba0cac0b68e2a90871bdc33d8842a5371bcc3a252999d4e4e9447d4b2789ae1bfc3a785550a322c9a15cc2b9063549de43b850e9d8b3b141ca4fdb897a4bb274bd2771fb63a5a93dc07f05fe425a93bc17b1d2d49d6176824a99331b6c64c48f7894e23da935c1a901c61eda930c1310d6212f43b2525985fe0a5a926c76d20d21d92921c6eb0a9e22a2696cc2f1a5a335274bce9702e63a227edc1771fb5) (ReplayFast.packedGroup 6 0xed29f2c0c90c26532a3bdc0db034602dc064845d0a1612943bd82e305d2397c72e93df85660c729eed2e91aaa4f7473284a726a94f769748d5526aa128c733841b019647129aac0fd00ea068c3c252e99aaa028417582f105ca39747318e5f038e070c7298e551b4e396401f82692589369e1e494a88d33018411f80cf29320b7418082f71cba396c72f807704124d5412480dd2b061ff46d388b508c61a64734923b8ca638422adc2ef04c6125425c84ad09661a6c7368e691cce118c06f8ded0ab61332750c2151cba083472c802d004e4ba4309923b1d423992974c2151cba083472c8035005a009caba8e650a1614147368e6b097a46c43af81cb25d24cf456f80f2a7b708fc9e993d59d1a398a9e9c2e305e2397c73880f109624bfa9e5c505248239ac0d3814d1cad4cce9998e60a78f535c7f18e58a783002c9205355847e17b42f58e6526aa39c29dfc3d903c14e8e1b9815ea74306cc02b937324aa04dc3fb801104994dce005800d26e54d2e1ec88930fc64a043e9834927d64d2c72983711caa42ac64780f522e54de60d39378a47735543098e650c0239bc068803f08ba09a403587950f3a48ec40d8e5f06230b7c14d8310a47703c4734923b0932127473286131ce148ee0768e5701e239a406887bf1096179c03b930d1cca230c009923b01560ba473183552482394a91dc0552476224c9bcce5303520d54731530d81764db2974c0f11cd24c1c0688d5525d2396c05c93791cca4c3412b537981da395c6aa81a700ee01540788e6901a2115c427850b244a39b43ca9269112641ec1758e63270a39c2986c03501761142983c49709324bf6733945b1cc94ba61738ed8920b06ac72b89051aa94b963338546a58714ec69094d90e1a0d3c30686e4802b004c00a8133245e092294ec85110a6470491381330022092247ac8f510a148c672b8adb00aa03440ab834906d20d1472d8e6305da06a44498ed900ee3964914ce5d24130acc18d518988ae116c734858f1cd541fe736907f0a02418c735518386e245ce0b8816ea0ff39b46ca884b15b6034421f800f000e39840348349068a49a472d89931cc541f60d482e3112541ee03b82e924a92b6e8318adb20df05047305063828a3982125d22904952b9617082e71cbe4c3472e4adf89621d7c2c7857495b712546908d5502ae0d241a68341068a396c7318adf15b6098c7348e6f093212747328e710bfe283a56fcd55014612547358d2102ae0d341a083451cc62b6c734849908c239940378a0f0f2a179c8374adb9cae39ac83180f11cbe35540ab83d906920da41b68e5b04be2b9456f852315b5418e09d805d1cd634846aa815706920d341a08e5b20c6399420e918ea0df48dc93a5063814602bc24a845b093e129c7338e710102033c17f82f91cba397c104825f205b091c7f8d22900dd3f8e12d8f8f9cc20d2472d4f89a5a2522a6b3c05f1a4247c40338e59007208346b34f7d8692394a788c3551cb524164588e5f01ca099401f806b0f2a48dc7888e5b05c22412788c8b11cbe0394132803f00d61e7c434879d10361e544258f110bce3c7c73884bd096e39b4733912b0a1614047298f61828639aa78fce5f04ca039417294d906220a6c72e4f11892a03949788e67096e39c42abc55709993c36a508d551162099401f8e9a9df70fac7304ea1a3623bea74dc0df00d522c622b8d5490b3381c72d80e510b2218c4589251110e129c02d8457099a155c2f394d92996397418094cd1cc606cc6eace531ba30d24730455788ae129c46192f1088a374473385571baa39b2749c13b06c13a361a18e609cff28fc1c58e41a4723952493c077124d1d760288d21034606ac0d481a7034a39b47318e531caa12bc2c7805d00fa04242ba875d0a760d448db8d6687db092c3c0923700020fb2708c4811ccd382612f8d549c0f38146aa40198bde129c92887f70882005400c4e0581ca0bbc12f8e0188ae23da6fbc53d1ccd369e04f85eb04c23d043fe88b51bee194c6d38e669bef1a646ecc4a7093a128c7328e691cce106c8c74da784c212042f580ad034639a46d48e6500c212cc6ec8e631bee526472e8f411b4e1ff26ecc1b7035e37647364df79cd236a473284b300c218841708df71caa06940d68e571ca6516c0a0814303f646bc73594571bf7138458f4df78bd602b429e8e6d036a06ac7298e57021237dca5d8e5d1e821ff443488b5099a156c34d4df7817208fc0f14df1800200349ea4ded80f2125c9834de9a36a399a6f3d22d1ca5376629e8e549bab14f472a81af035a374e73183551ca5374600782e501ca126402d92089b67536472e4da99b5209ac6aa4da98bd2115424c8da9088249446d94da988aa12646d48db390ce40b26d4c00701ca1154934806b1aa9369e434902c9b2b39846c9c1451aaa116c7354d67a5a200da2fec37f074647722fbc5fd0bed357e1d1808f0341352e74b8f0c991f036c0ee4c618976431c309803508a125be03b896e974f4b944614ae181a6538a562c0470259293e027812c949306b43e2815c948f037c230933e94875364a6b82d8947b012c97e4a3b826e3db451bc013087d097612e9091217e096c713425d946e098c12e8dd6946f41941348dea946307ac2d34a13974e323a504c973019d24a66a58a13125228246a58a1312523752513cac5156a)))) (q (q (ReplayFast.packedGroup 6 0x16c1758077264a224c3db91c10f2a2154241848f0bde396ca6b8e59007e01ac9e38e530a16140e51b815a891f01dc17584a700b6068c3db885511261e5422b8ba68907016c0d187b710aa224c3ca84570bce2e9a13bc2eb04ed110e2f384431cb60bd4190831d073e290c343863b06d63982221c5e70932068c02d800f0bde39c425e82f90d62465c9c286450e8e398c10b9309019e397403e82091006395210bc2ed00ba394c0d9959b07ae0ed441b92bf0f864f0499241e9a9b2396a0e3c077053620520dcc5ff0899003e0078a5d1cc9068e06f8d54818701a40038440801f003c72d81a31ca6071c73182ed018639a40dd8e5701c6355422b84990372085c2f781e91ce1085e30e825b04c6396473093711cdd07a60d18e53001e396c0e381c9019603242f385ed0d6a39bc6f986408373030c73481a31ca606ec72b81c91cda15fc73585a508a6140462f41a3818639a424c800f1cb6068c0dc8e5701c607a42858e6d039607147318e55292a0bb49ee41e9818639a40dc8e570932038c0dec84f1aa906e60618e690932003c72d81b9037e06f46aa8e551cda398c06f850b183d030e0618d54826b129409a8e648187030c2258e64826b12a42508e71091e399a061c0c31cc6070c72a8075037a395c06d81cb1cda071c7299495001e396c0d180c9094a142c0ad8d11261e470472f82e70f36397496682171cb1030e0f48e6f001e396c0d180cb016e032417680c31ca607040e481bb1caa39b472b807501b604d472f84830a061f8c2214503801e396c02c81a3298a224c73384a9094a39c4732848f88360f92241c3d7278904d60618e530376395c06d800f1cb6068c06580b704be0f6409a844383c215dc26941358186394c0dd8e5701b6070472a8075039239b40078e5b05da01640d187e30fd2224c46984a50bce110c73240c3801e396c17681a3019602dc0648d21091e4a9c06181351caa395c0e280db119639b476c8e5f0a06398472c93d712ea39ac1638482891f003c72d82ed0346032c06487c723821f4c913848f04b6097c72c8e5f1cc24f5c9e2919d05660f5c72b8e5d076a036c03b82090b361d1c92f85e7232e39c2247c00f1cb6068c0649051091e488406e8e591cba397c10bc2b327ad07a60078e5b04c6085c06d8e57037606e40de8e531caa398c061896b0f8e470400292270f3607a42f39274842f18340078e5b04c6068c52e8e650bda11748d482ed1cc6085c915806e94bb032c9b64801a9a60a5a306c00f1cb6098c051860d1cda128470846af8f2a01ba306c00f1cb6068c0e481cb1ca6414473144438942516c733439781ba355210bc1a3038e070c0e58e53292a4da473641eb81ba47c20f4c06700da037c22e8e6923223992061c1bb03723904729400f9ba2394c6aa860d1cae06f473181bf1cda06e472a800f0186110c738923909520bc43e393550fa6037486140c39cae06f473181b91caa003c06580c9018602f468f8d23042e083410a8e591cba0e5c1b981eb03c607a45698a5d159e15340c287e10fbe1cdc42282a1156636dc168460d9aaa003c06d88011ce2110c10682151cb2397401f80670f2a1e743df881b1b4e398c30686af2739369e0d181c31d42525409948019aaa036c0d18dd91eda0004001803f2156396417282eb1002397c6d38e5c9edb003c06d81a31eda019c00592729edb015400781a301b64b1490e8e5505e2070c731400f834603246aa800f2996536472c93e51cba09947f18e7100ee0bac72f8e531cc24fcc1a193c51eda39a472b930701be06e4a4a90aa801f466c7378d5500aa068c2f386010c0e39c473284a7001e394c0e381c1039206ec7318e551cda395c178874900ea036c97b400fa33639bc3008e710c0e39942538d55001e39b40e581bf27dd4fce6aa8e6104ca397c1fd83eb27df3db472b400f9cca142c73885e7034604d43e48855088a111c032800f002642ac17893d4a337355405b80c904d6398472f83490686394c306919b1cad110e06482570c02431c7328e6f0276394c221850b1cda072c0df860d1cad110e064813b1ca639bc12b85e7034604d43e491c110aa1e6c6aa845d00da001c22153e59cb209a4132939d9cde4e7472f5143910a2142861d0c31cbd111628584449edb18347378d5501b6398c0658d21100239641328e5f1cc24e747388f6d1cca181c8a1539d819602dc064860127660c8435894d9073e4e727b6c1a305e2129c7b6850b1cda071472a949527bb01d48554f6d9eda298403b9327801e397422385e729b120063068e6f0ef70834a47460d9aaa030c05e8d210c1a39c4400877b04d23964730820d29ae0d2c19f860b0dca13947c4477b9aaa036c0d180cb0ef6396401f92c500ce39543ca81c50f7e39b409a850b25d34db4732477b8c1a39c46aa80db1cc64f94732845d0ef601bc7368795038a1efc72048018c1a39c46aa80db1cc6068c06580c91cbe0b8c1ec826b0ff6492c3a387d310364fac9938371053223e435a86b31cba184c32283731cca200472a877b038a39b2306cd5501b6398c0d192e927ba39540e28e6d0e9218343fd8e5ea7db47c472c460d9aaa036c9ee8e55038a39b473180c3017a34849f682691cb23984106877b29ae0d2c19f8e650c1a1b940888f88a7db398c73680db0346492c3e990c28ff7036c1ec826b0ff6) (q (ReplayFast.packedGroup 6 0x16605480191ce20c0c72d82ff1cba082417c8e5f060a398c0848e55021a042c0538d210bce17dc73782610eb2102c12440198d3202a40848e5500ea043408580a71a42006472f82f305ea397472d815f0fea154c2f38f411aaa098c73780590c06399202cce5b00b2129c3d781a301b639a41618e568aa7057c05480191cbe0bd472d80590212395434c8075014e154c3d78e611aaa036c3e3415f8212395405480191cbe0bdc73182f31cba0dcc34c80f50f9a057a00ccf8f1c120e5c3bf8e6d095200623bfc77f094e1f3e9c38e648eff0e5c00cc69900b2042472a8075014e495405480cd006647147328d9500311a6605480cd0172042472a810d0216029c01980250056027c05681b1034a06bc7368e571cc646c44a883011ce2355472f8e5b04be1a6473288f71c0a46242698e688d33003c69086991cde180c228475ba7a23982054c0a90ac3398c1a28e6084eb098c03740a98ac21f1413a81091caa0e9c086810b00621d640548e5c8eb306bc07a93a28d3b098c6aa40a9a5ca02a2304d5751cc9158613a837f021239540d78dd11cb6016403a810d0216029c69093250ac2126424b8e651cce1824a2d45618066042c0868275021239540d78075014e374472d805906fe4c940158025001e125434e8e6d0ff20e9c0188d211cd24c8472f8d5504be1584732849f1cce1d642f38f411cba199c05447598d621ad433187590dc9158669085608d3b34842528e650ac31824aba437f804a00ac00780d10346033c2588e6884eb042472a81af074e374472d810b014e03d4012802b0062003c738827501a2068c0678e69095a12bc2558e651cda399c2f7874906fe140473585611166217c8be89230c8a02a472e4561834639a42578e6d01461f14442815d0ac2075c0a18e5686ff531c8a1891c84eb39c41bf81091caa01d405381af1ba2396c02c85532502221c019869d1cda09d42f7844f1cc909d63a480a722fa191413a469d8aa600cc9c88e651cc2374472d85ef00b2042472a8075014e06bc92a926924a2364c0618d548aa7129c25192fc86ff39c46e88e5b00b2042401985e706fe1b6438482750eb619142f38e711caa06bc1d38075014e00cc00e802500624a0499288870f8a1fa434e87491cda154c25a8ebf0ce61d0c3418fc5051d154e0d780f5004a00ac00780cf0aea15dc0fd815f1cae0eb40f04275821239540d783a71ba2396c08580a7006202a472e820906e6154c13a82991aaa1dfc493825b1c2639621bfce71021239540d783a71ba2396c02c8075021a042c05380f50062348437285bd015239741b9877f06fe4c923bfc0330eb712742538e69231e39922a9c0f5100e0dfe3e2815e81530a5cabe8290814f0dfc73880a71a420cbc2a984e50151154e05382dd0062095a15cd3e70d060ae41dc828e86ff0bc47318e8d014d0c5e4b88e528153182c81e40a785ba00cc00e80250056003c72d82ef05da0b841738e711cc6397c72e8ae51cd2029c4a880cf1cae35540548fbf07160dfc18b85531cb25204358803f04b639b42bf84e5015e34843048e6508ae268a18bce5b05ce39741768e6301520e2c1778e7109ca4b92054ce5b05c2397c007802b05ba029c6aa82ed1cc600944a88e57019e2b9473482e71cba0bbc73880af014200cc0188d21052e477418b9431065e1d7c3ad869f1cda0434aba8e5321aa3992053c0251cb62b9473482e71cba0b8472f82ed1cc60bbc73880a105ba03d4018800f1a4212f47368d1f014e452c1ea8297065e395c1eb83eb0cca15fc5e6835923a2394a053c2ef1ce212dc73384bb1cca103c25e8e6d004a0b9c72e82e11cbe0bb473180af0152029c07a8033003a00ac1b88fbf07160dfc72a895b0f9e1f5443084710c8a154c72c82050efd347e1778e71096e399c25d8e65081e12f473682e71cba0b8472f82ed1cc602a405382dd01ea00c43528291052e0acc1b8838b1cb23954102895b0f9e1dfe3bf803f1aa92b961778e71001e12c4572475b8eb619943724c61836e0d147314c5f836a06ac7298c1fa0de395a5d3c035089d22d60da81b71ba51ff60d591988ab717ac177826304921ff443488b50ab52b3e10180350bce094c72d82ef049a355491b8795231e39a40d192cd1cb247148da80cd017653a42494ab3865a3ccc79f4a5d80ae01647888e52946f127425384a31cd23994733808111a91fee17c80cf064212f4a7a43b58e8e395c0d380d10166397c181800f01e639841a18e6327a60f643fd83b51cde20dc300926912eb532c9f6496b834e03d4001949522e64ab2009c1b324d2015c0d1907b1cba1e54425800b0026224c1768e5b1aaa53642f3861311863992469c1b300ae068c45d88d30f2a49a442587bf2482002c009884f1ce231847328499118641ec2f38db291a7068c69092d100d2115c2318e651cde181c22748bb8366015c0d18001000e000c01f92411cb21f243e194d710aa179c4618e650c2639c4427c49d05e2495240ac0591cba01dc3ca88931cc2200e73181b31ca606a43e3c1411cad183612f910a8b4b0be493c448f81b601a2161cd5501e2348472d848f04b6398472c919d29620b1c16180cd232a134a247ce5b0bce39848ce94b105e60a6472e923b117501b63fe923710aa1e54220800700d9120e24181b70356398c72b8efb2761120e22b81a3094e) (ReplayFast.packedGroup 6 0x382472d40178962003c0778d55002e097c1abce5b058f0c0c300954c802f0dfc73580ef072e12c400b83571cba1e5493793771cb60c0c163437f81de12c497343579aaa12c403781b988b606e473240179aaa03bc258800f00fe0bfc93d932d00c2005c7298e650ac639ac282806f262644ac70842c7801e017c300913329961ac472e8e590c8a51fa161c41307c90ae669082f91cc203c49e283fd0d120c720f0ce6307ae4b02099c0db183d028e2808f60802b08fc1cb8e5f034639a4007806d11aa399406d8e571ca600542828e6b029a398200ace53047e0e5c72f81a31cd2003c03688d51cca1174051809f014204cc736932100be396c34e85ed002a4a7422041339ca608fc1cb8e5f034639a4007806d11aa399422e80a3013e23d4099844500be17b472d406d9aaa0e5c72f80a305f20bd41798e711cb639742f582631e820784732845d00d907860d1844b1cd104ce00780d1034639a411f83971cbe169473888d5019e399425580a7081e399a07ac3010266397407a8e65037b181c5d3825682670c043df84a30d1611b410a81331cbe53641aa82b91cfe394a099c21500fe0c0403c8019060e0e5c09994cb06aa29747298893035a3954a5d838b28f617f414b868305b504ce180805f109601e42f386071cca016c207889308820d5472988e7034e39b472b88b1263e39a207ac8491245029e22e947c80af03c42d240259cae355402b80251cbe028c057805f1cb6398406280b51a423b6472c831d058e260a02bc059001e015c17c932080b30064016801b005e020411f8e671cde127c73285ff2aed009602f802480af395c6aa8e5f00ae028c0568495001e033c4658e5b00b2398c1ec83b5014e15dc2c791d103c21ad400187e70c2618049348e6523f6123a053c495001e15d202cc495001e1d7c2ba812f1261015e18180259196396a00cc2c31cca182472a8019094a127c6fb8e6c8033182472a80191ca6029c07a80250056003c02c8e6d06fe04cc0de8e710f8e12f406780571cd252849988e570872397a02bc0570aa6395a02bc2c31cca1a6472d88b1005600940de8e7100b239b48398e5f0b2635543bb85e70032394c053805706fe04cc1ab87c726d606cc9c28e628b2706f473886991cb6016473680250056154c72b90731aaa097c72f4553826606f473887c700b239b41ab837f0032394c05380f5034e04da0dec0591cda04cc1ab837f0c1239541618e650032394c01285531cbe4cc47348593037a395a2c9c13300b239b42a98e5f06fe006472986991cb60d5c05382c31cca17bc3ea45538586399434c8e5b0bde0164736813306ae0dfc00c8e53014e00940158e090f02069c72b931f1aaa3814734413386fe016473686091caa006472980a701ea14f473380790266154c73883051cc606cc09b45538266182472a80591cda14f4733837f0d32396c1618e650032394c05385ef27424c2c731865305fa3972099c37f00b239b400c8e5301ea027c1cb8e5f05f20bcc0998e711cba1f0442d878486ff1a6472d80591cda0b0c732837f072e0d5c72f82f905e639c472e85ef0b3647543c2437f8586399400c8e530a0a39ac34c8e5b00b239b43048e5501ea0094015837f034e06cc72b8e630f32355429e8e711cce17bc2078553263e39a4461885123824f2c73045538b2602e4066933d0786059c50e437f80b239b43048e5506fe00642a98e528f6f488c2cd469980b239b434c82fb1cba0c0c7388077014e0bd472f83970032394c02b83011cc606cc3db88610f0b182472a82c31cca14f44918e668d33355400c8e5300b239b41ab80a701ea1a643c281b327a91e6625e875f26791a6602c8e6d0c1239541bfc0791bed0d5e012802b001e03440d180cf095e39a202cc0591cb60dfc18080191ca606d41618e650a16182472a8111021e029c07a8d210d3204dc03b80791cba399c1c58a3f0cd20d5c372469980621a621bfc0591cb600c41bf83971cbe0bd434cc6990bce095a1bfce6306fe0b0c73280f50032394c0ad87c300b2396c0da850b0c1239540878057014e04dc83d8e5d05f61f1c73883610e161d2450d437f8586399407a80191ca6056c3e488550f86016472d81b50a16015c053837f026e41ec993437f8c1239540888d21072e397c17a921f0bce1a6202cc7991cbe0b0c732837f1ce217bc02c80191ca606d428580a701ea1a649b9813680b30b0c73280191ca603d41798e5d00b2056a3ead3a11cc639841f5929486ff1e6472f80191ca606d41618e650a16029c07a82f906fe04dc3e3c6091caa00c403b80791cba1f1c73347998f3235523e6c5ef1c121e023ccc3970032394c0da82c31cca142c3048e55014e00c412f87810bde39c43cc807700f2397473382ff0f8f199c0b682968f33006472980a7036a0b0c96b8e648f034ff48d084468eff4e147364759800a487234cc2c31cca006472980f5004a00ac00780d10346033c73484af095639b44b88e668c13056400c832f0bef1394089455381ea029c855440b87163972161c2c3097239b400c8e53092a06d42568e69034603d405384b31cce01e485542c3806647120afd1451cdd042e0358005048d02a61318df10f010166917859a803300cc00c8e7100b2182405480191ce20be472f83031cb638241828e63072e029c7308d551b26050403787991cad))) (q (ReplayFast.packedGroup 6 0x399400a8027002e39c425382d500da355420780a701b6395c10b8441109a496c190831b05e60a6472e820904ed085e6aa845b09a6167473540a780f2005401380171ce20bbc73284a71aaa01543ad832106363984179829910063974940865304124b8a013c2d51cca01b40078e69004e399c1638e5d00fe4c2497f8e5b042e01747298d55014e258417682b8814f069c0d980a6858f39940368d551cd2009c73392f110a6489c163859b1cb50b1e732806d1aaa39a40138e6725e2213442d82d5002a39bc00782c7124639c213ad2911cb5009e7328e69093235540d182d500aa003c04092ff1cb6009c10b8e5d06424c7473082f71ce2398c401907b0fee246a10bc00f2b364c22013c2d5001e020497f8e5b1cca12640d1806d1aaa015413a8e7105f2033c01383ef1cba199c88c82970e8e0ef410b8e6287df12646aa81a300aa39841f58e6310060ed683d87f70b3509d624c8d5508ae068c036805505de09d412d8e591cc20fec1f58e571cc606a42a98e5d102a41ec92880c285ab033499942b99df6398a13acd5503463802118c2b91aa9078669083fd1cc104ce22b8e9a814f0fbc731406d814e4c74738806d1cb617bc73285e72429029e0368e5b0bce029c9d9831d1ce203342f780c5889a3992053c01500da396c18a80c51cd20a642f38e6f1aaa190431e85c9014e39942f78457088639c40998e5905663bec6f99197026212dc9c6413384b6081401f8e9b016308c43f8879c814f00542f3806d1cb60314734800f28b6029c25c80b1097639c2058ce6d1cce125c03c81a307ae355402a82ef1df6398c3a481b70161029e03080a7019d03162f3800f002e39c42f78e65095a2354053c02f08a101b62f380151cde0bd4a6b94d900da39a49e2831d073e0b64343863c80db179c00a8e6f29b23974007806d1ce248547328d550906110c736406d85ea5534060805f27661fec190839f14861a0c09840159aaa08fc00a85e70bfa01b472d83b529ae04cc72c803f242a39942f4845d1ce201ac25b84bd0f2a399c736884b225639842858f7c80db005411f800f0bd617b47388e6505f20b5200ace6100da005406292b6802b355402f8e5b04c6017400a8e6305da06e2036c23f1aaa0064690806d04c609a472d8e591cc208341a585a480db09d4738823f0c42003c30480a71cb618642ad9309019e397403682f700ee3d0473187f7270e37644c98e6c814f182413a8e71047e188400792ff092a11247328935088a39a425584af27b6399c7368d55081e029c42892bf00f2117417a88b524a6036c00a8e5706aa078494a4445847e006469081a3088a3964106870d1f11112624a801908921a6401c8253237d1a666aa82f5047e003c46a8e6908c6068c96e8e9a8c1308fc6aa86091cb60ed4a6b8e590266111490a8e648c23483c12b44459aaa117401f849527e201ac7338795096a212c73684451ba9182613a8e71047e355400782ef0ab6033c036844d1cca129c18b455b85de08fc6aa800f019a125409983171cca235425c84b31cd239b473384631bda156c0d881b7041239547318e5d071652a41028e58862f117430e41339aaa04cc00a4275847e3554007805705f239a406781a308c612ec25b8e651cce4bc442a879f062e17f49f8803f1cb2535c13a8e5a8bfb355413182691cb6535c72c4317801e08fc02b8e691aaa12dc73384bb1cca4bc442a879f097a39b423181a304ea396c30880691aaa00646908003007e39641068f8906a60c5a13ac2751aa90fbe1f78e568b4b0cfc7c44593a6a2398a2b1ce5f1cb2154e17993de88730c7414c8276821705bc72a40a39cca396c170805b034612547038e71096e12f47338e6d00f222c405192811126489c3ca810b1aa9028e0d581b51cae394c0518d55225621543cf806e838f0c1c73884bd1cda016c0d18495041a085472c8e5d05be24140e343b5801e0ed497f43e59cc20f9472f82f505d201dc9bc80db00be003c1a4824b1ca639a421c8a6112de525403e933111aa3bf221cc0f105ea003c24a8a3725fe016473843e585d209c403b937901b6017c02a8019001e0c1c1ad826b04ca39847378e592696083424a805117d64514733849f1cc90d6e9bc8e5f072e00640078e8d1cc60f641f2835b1cc20d241a5833f1ca6359c4b5927287cb398c72e807d1caa3c6c1b9892e86b74de41cb801906e20cac9f588370fa649a49258d6706b6394a1dac0f106af39a415cce6104970d241a1834b067e394c4698e6283d3097c1cb926900dd06e672981b31bcd04d62538e6b05ca0e5c22d81351cba01dc0dc8e5b1c1223da0dcce6b08b60d0c73183491ca614140d98a3a826b0b941cb813529b20f9209ac45b11ee07a200bc1351aaa0ae472f8e6f0962398400b83571cb6097c1708397076a179c0dc8e6b0e42190c2f18e59040a092491b879523e106e673785e7026a355415c8e5f0962398400b83571cb6097c17083970372092c03743b59cde39841b6864086af02e430086b506920ed47294135896239bc00783570572397c1708e6f0872398400b8e57072e12c42a98e6b0e42134c320858f0bce17fc7368e65026a06ac3c0850b028a394a2a9ce6f0572397c21c8d55002e395c1cb84b1037201bc3cd87e9072e12c400784d3127224dc2bb80cf060a398c0d493be887312c400782c707cb) (q (ReplayFast.packedGroup 6 0x2b6c00a80d10176355402a824304be0b8403685ef002e39c473480f308ae07ec0f6814100de07a43ca923720fe091c2ba800d0ebe1c2c92a8e630f6206bc085406d80ba397c1708d5504be009c7328adb002a03446ca861c80bb158400a80271cca2b6c0688d551ba2396c1768ed91cb201742f385ed1cde01ae2f1863c80bb00540688d5505da3b6472c80ed1cae06a40788e6908ae01540548e6f08d20ed472e4027a0c62b6c00a80d10176355469080271cd252840788e5702ae397c1a48345069a0d0472d8e63141e097c17081a90bce0fb2013ce6b15b6005406880bb1aaa3484230805d1ce2009c72f80ed1cae055c1258345069a0d0472d8e63141e0bb40d485e70bfe02a473740618a42149c610405d80ba009c72f405d9aaa39ac2308019002a034405d80b5016634840768157069a0d049188a0f083a1e545678037007201a2013c4c1002a0c1c83780f2802b01747328015004e12e462f8e6c80b3179c226402780ba4ba200ac05d1cca104c02e8e65238a017473284b31cce01e422785e700b200540138e5b05c2355412f839700aa01b202cc05d1cca016473884a31bd101660358e6d002a009c72d82e1072e355412f8adb0372398c02e8e6500c201648d8406b802a009c72d82e1072e355412f8adb0372398c02e8e6500c2003c24d84a9094239a47388e67060a491a02ec05d015a2b6c035405d804e396c02e8e69002e355400a825f05c2029c1cb861d08b639ac76c8e590eba395c0a18e53036a469473640a7804e396c02e8e69002e00541708d5504be0e5c1f640178bde17b400b8e7080d701747348015004e396c1708d5504be0e5c0078e531cc201ac2f380a71ce2005c258845d062e129473680250b2e03d42c9825f24ea1fe491b91c10f2a556c001860c81eb14140a68e6a814f355400a80271cb6394c02e8e6905c2097c1cb88f7094e1f3422d850b1cd639b4051c58f234501ae00a80271cb60b846aa825f072e01540358e710bde129c520806d8eb2499a035c05d1cd200540138e5b05c2355412f8397002e17b422e924f1cce1ab472e8ff11e8101762198015004e396c1708d5504be0e5c0078e050146115c24c8e710c3a179c0358e5d00fe0bfc067805d1ca6029c479806c814f06cc73181b50efd01b602a92c880d7009c72d82091aaa115c00a80271cb60b8412f83972059009e00a83971aaa009c18182fb1ce239740368e6901ea399422b8da900d6029c73740f5804e03348a2801500da39a46aa8e6f04d6118c578406b807e0994035879d10360c42036c02705f639741818e71002a0e5c6aa806d1cde09ac07a8e592476205a07ac06d1cde017c00c820d22b2083400a8d5504d6009c17d8e5d060639c405f805f0032399c3298051006e104c20c8e650ce61174577406d80da4a3c73240a78ef63962036cd5500da009c1818e7105f639741808e63002a0f9472b8e61029a04d2036c02706060bec00a85fb04a238447388e5d060e11b4329867300da523c72c82d105362af2036cd5504ca523c72c402780be00541cb8d5500aa003c69080271cd2491c7338079014e3994036849f081e09ac1328e6f002e39647308e7129960d0c1a4833f06960b942f385fb1cc6394c37281b324aa494422088e708b639b473591890e42574a053c0271cd2017c00784ad019e00bc11f8e6f0c0e4f32036c0271cd2017c007806d1cda12bc06784af1aaa134c8c4893880db009c73480151aaa01b422e845b002e39ac73880a7035606d472b81431ca5029e172849f00f20e5c6aa805524aa494405388e71ba9029e17283971aaa01549fc87950bce25d2036c49f00f2009c734805f002a0e5c6aa806d1cde005c73882e5014e494c8a385e7007e532c72c40a79aaa06dc73180f50d5d01b600a8d55001e08fc06784b11ce217a41728c5f249d009e0138d551cde118c00a826b15e1009e00a8d551a4206f47328499004e179c30086050bf639c4172806d014e099472c8e6110b20d0c1a4869b1cc60cfc72987490dca06cc73689610a72399a053c3971aaa04cc01c8007007e230c72c88530bc6083440d9319047501b624c8d5508ae0e5c3ca879f109621a42ab4027837a399400a83071aaa003ca658e59007e0994099879d10363c7c12b81c72a99005672f80151cde009c0368e5b0c0e4852036c0a71cd2397c0138061001e085c036849d092e39c473382f90102033a036c27503c2397417380771aaa029c73481a31cbe01b402a87b684eb398472f93a71005085e0f08e5d04120b9c6aa8e61014e39a40d18e5f004e01540668495097212cc25d8e6d1cce39c410b8c61036a394a10bc0772502202421c41e19aaa078412d856283c3029c73481a31cbe009c030806d001e398410b930903c2125425c84b3097639647368e671ce2081403c957b05de489c13b9266842f39840538e690346397c013806100da00547378d5500aa003c72e807705ce3d043fb922704ea085c067849509724a04736827798c2558c72942179cba02044a582171ccd09d672e80770346355402a82f905ee39c47318803109d085e2fc85ff0ce639c4329894c83c3154c72f40a79cbe003c00a8e6f004e12b40538e5b03c201849848e5d0412005c738806d06360a642cd87f524b609dc6f440a785ea181caa64027804e029c0f0c48b03c1029e13a80271c22) (ReplayFast.packedGroup 6 0x3c9a3dbc4e31dc11ed633c8ff28f3319ec3f640238036008a2c1c6f70b051e161968f3e8f03153c74a477f8ee6555a105c20b1eb91dee8da844b09251dde02691fe8ebb03544de475b853a4862228cfd308a10fc60e1949887cf0f9c1f887448eb30bfc333940c8d6f1b6c35b46c3836e1ed2357c6af04891af629990028d5f1a24ab346ad9f9a1ac216ac76d05a91a7694285088d37083c92c46998df6149c2a590d30e29187626a8d15016918662a58ede84930e841244617a9b20e3a309c253043d183637f83ad254256a441046098d124b622ffc115165d17f63738a688bf31a24a1345d98de257222d2c4b10021164e84e84088ac70f44ab545618c6e54ca27bc11b09ed0ce62e9950d0671156e67f868d1a09155e039805501a627722a9c4b109a5120e0d581a911c911be23d873b0ce219bc36f87550a8111a637486eb18a91126338866b05fe1ad2222c07724e1110e02789a88883384c2c5443f851a087a19cc327067110e61b083630602184220dc5e10c791066381891088171baca1a42d585aa1d921fdc6812acd0fbe373928887db0ef416a8fa487cb08b41cb43b58a3234621cbc6ed117a1cdc41e88272676174a1adc5ad0d7a5464336435780321b7c8bd434d933250ca1a5c0130c2d0d26290850886830eb43a7431782d20f52188c1a703bd0bee19385d885cf14ac26185591e390b86384856d0d521d8216ac76d080e10148398762858f1c04a6a85f48573020c14e8eca84ef10748e24275806200d4773843084a3153c528424d80964e52125c7732a9109261b494e0848f12942858446847712942be8501087e21fc29642318e121d9210bc4a108dd08260ce8047033508160268049033d07a645686c30ba107863418e0c838f107422741bd8d0257920dcc035051e0a5417f8152826708b4099833a8367149c79841a3834606cc6de825b204906ce13282591b75068e80d8db904be405a0afc683050a0e6c16c4157845a0c9c93141358dda4632099d50d0ba9042e04084b52959003e0078ecf1d560a6c76040f58e761d0c20240c58732101a05ac6db0dc60d8202fcd630cd9017602f805c815f0c9c33b822f25f209cc3f68177067102b640c833481570cac053c39d014d02a608f9470814f50f43f78de31f9502960e5857480db1a0c142867080b3108c013c037004b1714146801988f64ee200bc423006d00563448cbc80271b8436c835e80230c14a59400f801e438c14f9084801f0a8c14e9076801b04c435a84b70ce1002e07482b72955001623a80038d024f9a000c003000a396c9ea801501e239a40028e5b001600347298d55000202bc05580d105e222ec73880670f2a004c93640059cc200347298d55000a0054068800f1cb200fc00082ed1cc60b8472f83eb05ce3974005801906360ad49628e55034252ea007c00105da398c1708e5f07d60b9c914400b800235540058e5b05c20bb4173825b1cbe398c72e8e591cc20fac904400b800200540598d55001e3a3473182e327a60d5c72f4005802a03b4001ce5f00020b8c73182e10005000600080051cca02b40068e53002a034405d8d550016396c008849d092e39c4733841b245a1a749ba8e6e8023003472980151aaa39a4a5080f11cae232c72f400b800a3994056800d1ca600540688d55001639640088e69294203c472b8e5f04ca029c925835b292a206c10a8017218e39c200bc015002239a40788e5f2942395c0028e65095224fc73692c31cc500460028e65093612747368e710c264e3a005c01501720014732820d04ae184c6ec8e70800b003472980150932129c2528e69294239c40128e6c8003002c00080039d1a396a000c003000a3964102935700010016001801501a2004472f801707ae00049ae879c8003000c00a80d11aaa019c01380010009005e0088e5f0006002c0068e53002a02e46aa800f002e00140d681b5034e39547368e572942009c3ca923700b239947028e710ebe0f54910840a80b3005400180bb016a02cc00c8051082600dc10180590491009e00a800d1ca6069c72b94a1036a39b40688d5500de22c43e740058022397c001800d1ca6005406880bb1aaa01544499255243a34443ca87f7000a01bc124843d004d005e0068e53002a03446aa80a524590046001800d1ca600540688d5501da395c0d3922c80070034729801501a2355402a825f0d3a096c72f8e6f1cb203c40768e691cae069c00b88930f2a004400190aa8023005406880bb1aaa01a422b92e8801700347298e630366005406880b51aaa00640088e5b00da01dc03c800b1cba399c10a91591cb2031473480f10151031600c80771cba085403c8e67002a02d48ac8e590016003472981b301a2355411880a99cbe029e920922b23e101b60068e53036600540688d5500aa224c92a87e30f8601b40068e53036600540688d5500aa00640078e69294203c472b8e5f24720f648508e552306323a036c00d1ca606cc6aa8055002a03444498795017602d405980191a4213041188e5f01e6398419f834b00ba396401f82651e1a451c732846302bd01761068f88802300347298e630366005406880bb1aaa01548288ed904c6097c72c8e6f1cbe03c473480171126495485587950fee000c0088069049a115c013c5e70189005e03b84691cb900367c7805d1cbe009c7328019001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31bc3f2cb430cf6152c1c48acf1735164e01487030a6a1692014c029190115ce34491c8805331dc62c80290eda1f942a885690ae215cc6378d8918ca152c37d83c11aaa279c4f583891e62385433d81cd16860e7c2c947e5a9ea00a662c80290ad2319426b86fb1aaa31bc2a58d891af61c42014c8bb1aaa31645f28c770fca31bc2a58d8907123cc433a867718f611eca20895b09aa00a463c4e0d87b609c452ec3072a791f9671889e72aaa1dac60e89eb07121c2c6fb8595074e0c141e989f920ce0734a12862305c237b4aa88c7b152619dc79c477f8d1238321e2c9e70e0615a45168df30efe0f1492689f91f9a29743f293d8852f0a5c92c82fd0ec5394e1d091669c831a044ad4e318a3a3192708c1f128e13826344809b05b100a65cd832700510ce6117811b0671381e3528ea69beb0a14797806c80b3279c21580589be30e7488187ee9acf363495743898e560e246414c6998d20e2c8bd4c698d0211ec00c866f0b7a4e12631d44120da1b7c63a4a598a3a31a2391c4bd0ae90e266f88a590a2e1c8c1c48c6f1f8231621c1c9e726f616dc1c1934e94b30e2462c8c632052296263ac47b0032481c2a24c638e661b1c3628a931736046ca7f4383803210b4146838319792b964f38c8f22ca00da391c5690b4a1b6ca2046638ad21b7c36c85410cc637da35cc39d289d0e2626e950114b20e242158423004f279c8bd816d004d11be142846f284d168e101949287130e2426e908128ae14cc3968c7d18c631b41a484290e5a31d439987310d72231c46488971ace07a21c4ca590b4637c44f387030ed214cc26e8723025254043798ae508f61b942a38fbf0712109c6fa88fa9c0b1c0c29785a494eb279c9a145a394ea15a43b58531285612042d14a7593ce540408a8a7515ca296426e86f30e160cac3724a758e661cb43988bcb18fa31b4631852114e916964f385691e1616946fb4e0183f6419a6fbc569290d37d634f863c9be31cb463d4ded8d3e551a063c3c1018d169e2b4876b0b4d37a6341874494b31cbc5f248ab8502026c20b89e7073a1fdc01b838b205d0dde4f388ab287a0a0464742318e1208c43b083a70d160ddc365865681db03b452c4ba584a62e926f3c5bd0d0619cc47c8e309bb3448c85d85ef227937566df8e250afe38826e9c6f326913746858825b1c3136f61ce8f129b77148434e4db98746026c6dbc68905b5027e04f80689b57153c6d54d918b7a1a7c6c84db3837a1b7ca204dab8a3a57126d4c2651be92f3e0f98bce9b4f0a341ca4d9d9e424f8a1f6c399077a3f0c1f64d958cd619c417f920a8daf0bf436b4d77a9b21ec23e7c7cf066e1b1c3668d768d7b1c1c35e4d938b7608342f24bb79e522eda6b7c65321e9359e7b28d049aab35542e7c5cf18ee18d45894d55990248d458f4d47893a12a425191609a470a6c7514d2188621a1492b4d0fa7b21512265cd0f0995347e03980791d1d34665c0830b189934561cd838e9a230c2c5bf4d0fa52602223fec0e30ff933d63b586aa997b1b94647c4e509c600da581c51d0a4e2c0a638d3c5019a2872630c5b7126b24d422445a58ed616542d385a50b45317e3a1873b0cea0f2c7b98eb70ec5315603684b721913086024823c982f1cac3978c16983f3374661855519f52fc66758d0b17a61e046574bcd983a2a4c0ec8c6e9763200c8218a428417142c1054ba78d061714141866c96f70e6c14292de968335bc6724b2f91f209041af480580fe2012577c0b70196134a572c5c30b8a22d24ccc9990e212b7e1cc838e95b714a42938b40959f08bc8dc4a69a282454485f4a61a36a187a493c63f124d29762b3854494a31d8c8398764948700f406d806694770c6c87b4a3780a24caa511c07705be495250ec0f109a5156e2ad8d0a887714ec21d84fe941f022c24949dd96f62dbc33c8cf4937b0e8c55649a98e1615a42ca49a387a21aaa4c9c2770c3d260e0ac893e92eb0a0c2e2821e92e31ba478742c18582121c9dc496f8a521c5a3f9c2e30b4249243f9496b8dce343a4b0c7651122154482e495b8d3e4f9a4a6c6f90c561c4a4a5c3ad126d24fe87683dc92730c141ea493787ba4a3494149358d464f9a498c22d05f524be02885e325e5249e311913a9247034c9c1491d83b23c0a21cc6e108711f56193822d0fa9246e2a7811b1b392446657854b19d5232e7fa8fd91fd23ddc4658daa920b23dc5f948f591ea2f2a47bca8702362e2a47aca8502362fc2479cd070cee33ea176c677188d0ba617682e92149239e6748a23155922e611088b891c705cc78148d5972a2f4c469c3ad11c51b765528bc3193e3a4467c46d78dba1b5c371880091771bec63248b5824204a401b4435827210d23aec1a50eb9169607785a48d5f0fec35746198a361862459c1cb15bd22c637f8ef0913b11dc9dd48878cf23ff2442c63125d521fe06a91c290bf07f48f548598742351a3dbc6df0f6d079e2e481e690a7153ca10484f84be530a41bc49f2ba1154e0788552902f03c49da48158ebe3f6a404c07b2605084e10991d6900f034c8f6480382e6446a011c02f0045160e387858285c31dac17047fb80e6476215dc20f05751fe61988c708fef0e745d847f1865e2f323f6c39f20b51f5633b8f188f9f1bac73a47cd8cee22722f8c6fb0be10b262a782c880531be401447c7835e) (q (ReplayFast.packedGroup 6 0x185a611c13b07920d72030c061185614746114f7d8dc23df2108c6e104213df636c8f7c842308442f24b059fca2c127bec3631efa0d822ddc5bb11693df66c98f349eef02ec06582008adf1c2c1e9856f0ec90d36a1988d1108e231c41583ad069a3f749504f6d882a22d2774cee91b79301e3978c069ecb02d43084f6183ca101a7a5c98d0cdd16ae29881fd0b5531b67a58c6c9ebf13747a0d3b70206151a79fc6df0a8102de05b8fe09e731bcc26e86e49e5f3bec01b4f298de611a47464f27a1a223a257ac14d02860d8a579caf30a422bd2790c3d1019d3c7e1e383c9019d3c662098f8a9e273c4427f842311693c4621584689e1b17047864f0f8aea07142a34f0d8dbe16fc45a84fe811b124c2a0808d191d3c261698c2105ad093612684929dfb2ba428e8ae69df7013c27f4b57aaaa2d5a774cee913113bc6a7a84bd0f513b9e3978f14818f0da4063401183f60042062c3b90189340e2a78d0286971c3417b82f9069532c61978cb09dc349fca3a92a09db3094c81c45f782ce17da480c3c1120134c61d68d309daf1cac3968cf692734b3c49c4c078e5a301a767c139006d09e62aa852104f13b3666586e49d83327c7668ec119b93b369d5854f15413b0638785270db939661cd90ca9ab731ec2d88d5b15e1317681191cc94b3296462e4e0582e6261a6fcc3a31ad3026c0ce45cb8b9646e25e6c8471d612986138835a94631dcca8f49c99ad231da351c6a10d46033a4b3c6a12ae212cc9f348d794c24f9a409d4d305290ef61de83990e1653d43d48fa728e511be3799184883315341f740af8ade28c2014c02908de10642378967015e2a4c2a68c6f0a5f15a4a7a40af88de2e6c4b38a93190227ac63b852f0dd20e2439b88271026235c932870b07821ea41b483ed12022f941cf8b43015e31ec34f928718f12406385836905a914be2378d69073e14ba34ed2610ec514be237876d005219d494d446f92ce00a434e846f152615347028c6e88df11bc34e89010c4200a43b4852f071231dc5cd8af11d9e0f9234ecb9b190231dc2978d5525aa2d0c1cd8e59257a2bc2297c02913c2320463b846f12ce14bc0148a93179a31bc632854d0a421a72297c52f00511a761c489c90d3a38544f3c551254914be3b584dd28ae3d7c2b48df888df30740148ec118ee11bc3b48ecf0a5e259c374851707123b345e689e718dd3b3e33a8d6907364a6a237cc771d8200a437983891d9a14c46408c6518de15344e486751ad211bc70a4ecd92ce2a4a760c0290a66145c6aa8c7717ca320438b88c7103e2e6cad78af09bb71a7c6ed4eab885600da6edc153238a376a750c0b9233d390639e876298bf1c2c62f4cf5a7c2101a629cfa91f2209946cc496792ce00a409383a10de61db43a283a109223c224b3c967073a00a467a8e4118a60912720c1270ed607c42988ea1034133d601481271286259a629c47b18a5285611089ed822a3ac24b3c02912ce27863b486bc93170f4467a49678052285411f89ed13c240cc4c583a325aa259a00bc42b002d2d1623d8e40942b35545a243a987560ea424d8a14968b2d140148e09824e515a5a2c02909ba1c2c014812718ee10ac2118ccb1c1235a45a24e09824e145ca388e09039a050c1b083a71d553ac6a388eb11b713ade34f88389c13508c0a6939697cf0e8c7044b9da66e0b4a4c9c6df0dc6264a5a2c6f309fe1b9428b85ad0ba2227c41e8827119a1c5c5f38b9d24fe08bc5a24eab983a50946404ea383863f1a750c48d0b55279e8b58ecd125920164f38804997b279c65e4c8f93ce323a1f6c9e707d91dde4f3877694a3279c52848b593ce22d221ac9e708690fc64f383f085ab279c16a410b93ce042a13ac9e704e93a6e4f3955087ff279c1ff4e9593ce3e22748c9e722b1015e4f380568023279c008401793ce005a747c9e727113a364f38ed69cff279c9bf45b993ce16e2504c9e7141139d64f392989ce3279c93d4d8f93ce363a737c9e7213939b64f390689cd7279c84b4e6993ce41ca3fbc9e70fed078e4f381e297d7279c5f5412393ce048a4fcc9e713f1332e4f38cca9ccf279c7df4e6593ce3f12731c9e71dcd39864f395409cbf279c9844e5d93ce526272dc9e7294525464f389509caf279c9fb41f593ce07d2724c9e7263d38c64f391b09523279c9d247e593ce4cc226fc9e72641033e4f380ce806f279c01b446993ce137a014cc59005211a43f28e31152231dc5498c6f173639246b48e151cab0e6c72a4e4982360e2446c8873121e3192718d0c51c611f960148e3118ee1bbc3b487e49c6338c47248c81152631bc3c08b9a9c9331940148e3118ee0e7472b8e491ad2396672a8e149caf152c6374e499c62287c64086fb071239245cd4e55850a3dca718c0290ed615a47394e158cee31ea6b4c67b16852b3e2b494408fcb17e41fd81e68b27458c44f43c58236443a19cc873130d0b26a148df6805331640148be505921dfc1e28acf152231dc6378a9316863f4433d859318f616c41b7913f0c420ce45cd4593871211ec340895b18ca31e426b8b9b0b5e1c046b443c59e160f12164cbe508d2164c5678a9118ee31bc5e687e5183a2a4c1c486891736046c63284d70a32243c164943510ea130433b87e118f6061423d808309252a462a7854b15212b3e2c98be500521da4377894718ee) (ReplayFast.packedGroup 6 0x1c4608d86bf141a1c425d7d08f1c46099487c4b99a02e2e62265c0d90995032e23d81bd00da112425e80cb1a1d2306460892297332ebc2918b98a2fb0714067517388f606f422490ad0962283a8b5cca5191a10f462c506fa0de1de28b2d4d9049e2e725d5d4d91755458e3b98744a04340848445161a78a14fc00a5001a0022d8a55dcabb0a962ada688cd11163d45666f08b1a8b03420c86585810a4e327a8a9c5b91979380e03f807b016602fc70151518d3e445a8a5c58f13f216561e8859491af16f446b4d119a22312a8a3c6a70d4a033a355d4d3052d0f0e3b683c30d55451623d917b0a8a1b7c3aa81bca2871b7c3355133a0ba2b8a105c1b504150b8678582e0a197432c66e511b93f2124a88ccd050cee33e2885caad0a9a33a2749c70b1d2539e61838e78a20728b43584c8b814a322a87ac6e9269943b641c82410ec5438e352866aa0f712dc68741b994ea06e401b4d8b9b1641ea86fc6fb0df232fa747d50121bd31d625e84488b03432c33d8580959f302433d8b328cc715a43318acf18ea3a3a5fec54b17f92f66600854b17e52f5e5ec854b17ad437e53a8f38a1af109401b50d5941e02e48568f4aa1a715443458db2a107420c5bf50cb8cf62d8a32fc5c50cbd36067bb8d808cbf29d432f807f163111fe271847f0a8d43266b6854b168135b66578d6d194d431e2e181b9837211e2856c0b901761ad232fc13114ea199432f80bf2159430e34093b9051e19aa719c76f0e4d28ae3748e32806700cc23f93b68cdb18043364a01936628045158519142d42c60da9008a15b170c58c91bf0d6911e623c93b8969b2d342a144018802485a605c72f1815420e33d8cf8a0d70b4416d8683100131f663e9536a0d34bec50e4de18cee2c4a6d4c033086135be6b78dea9ae335c463d45eb9b5217ac2f691289b5342d42f490c09adf42d422b90b8999f0034336428f85fe0a3a58cc66d0cde020453a4b0b961656ec6f0825f21052c2e8568da920d52c16027843095f32c2c57c8b05163126e62f189b899534194757829f214931f663e825f20d131f686e8d6f21f90c4e18992cb00cd2e7e5cf8ccf1952146c63e4fd7ab8a2d6a159c2b31fad000601e803b000136c66d88e27226a115c89350a1a71e4d647534dcd8c6e54d26b8cd71190522f617c86b08d931bac45e883d0ba21b2475c4d759b9a35d46e44e1183ea08226fbc70b1bed380644b89569317049c70842e18ade0b844c589f91c02033a1ffd48507fe3a3284ecdb917ce0bcc4004f2b8df63caa798c6fb0a423cc2471cf7f11c647320f4c8c71192225c0f4509780fe01eca78507f8d9213d2524c4d7149141f603f807b05b12fa6651851d19892f7e5ef852317d141ee646852318b141ce0709232a0df1c3c32050699c3e38a43298dfea0c719e45954b29964a152c5944b87970a152c5c34507874e2d22233c8cf1122233442b85870a0e119a82dc72d0dce38f2828ca25280e247a821c30b16b540f6a388fc39b7203b45f34ddf85b2377c16d4e8f8db61652591c54d13dd2ad655a8a2704522c8a73fc27117cd398e33c8b38917f135c45f4e5b850256026fac43d224d0d2e17a834a815f1dac0574bcf8dda435a1bbd52306ed1d6e1cf8bce84eb034c3ad402d805a09d26e5c4251cc516ae3b985aa974b17045d24d1f873637d22b7c76b0add1b5e03a8d1e870f0e1c36b4d7b8a96372a154c6ed055129262a58d7a83d31ba40f4463180aa48721efc54d07bd055e31881568367152c0d940fd81fa29223fcc02d0ff10ae618382b884eb007c13a4dfd81c241f202cd50100b127464e88e7e9b1f3f0c8a94b538e5e46e238fc67f0e3d2b6e56d8b52969337f47474b3d9f86363a56dcb3d15b614ac5a44ce78d0a1792648c6db1325296652c85230a523242655cce70a9632aa1e7c09103410f361e783cd1cb540e62e789ee9613152c58450338e761cf4169502f824e217a816ca4d28aa28d20c0c15903014096ae28a9ea047046c4c3501b961e148458350178a422eca801d003152e153464a50038a96153c5514ffd993e14746614ff59776149c5d44e9f82d63a7c2a286e31bc53a7e0b5854695ab1cbc3968ad4984b30cc2a58c2499273a7c64946c389521b0a67bc67919ed3fce2a7811b1de93fc608a90809ebf3d7ca2b4fe98d124a6a6d8cdb11c4211748904fe5a1be23a27f1c6f70e993f86378868526913f76397872d181d3f6e1138af08673426408d833910492cc6397872d16613f66aba93910ec13a4e1e98e929e5353647944ab9ab8a2ae27e9c90506753f2e57e862b19493f1e3858fc483ff39bc0ff839f0811043608683609f8b0da41af4fc1809201340d04fbf83c606827d4c5b52b1a104c7c64fa78e161a743b1830306cd34c65c58bd31a622e527d2c139023e17da7cfc77323093e4664785409f1f0cac7cf4f898d0e471a32ac6550aa247a277ed17514c918a677e852915f9173e2e786289e53095c17a82d299fb2c3c2a58afc9837306c55f4b0399fa19e45ba46298c522bc43158c788c5318d43148b1695e72c0c5794c2b884e3ca22e7c5cf084a173c31085b518564ad411a90310e1a1bc411f8ccb197930ae2e7868518553ca62da842f1e5130ae2e7862124ae16d4028870d046e484c61548b5916a42026c9d3cf0b5130ae6c98f8c80bf536402f46178e7a))) (q (ReplayFast.packedGroup 6 0x1a0423d87ef20da3a7c36a86df232619aa309d38d0c2630c2511c773285d245611783271229212e52c8c8481af035c511405fa9b22b2402f45038f7e212c28584a50a053f665a8830b1851107620e8fd8a4df09fc16c526d960e410e8218c2e91af1a7c46b4da9819a4bd200ec01d1b5138ce3838e32a4cf015402d8e1ca4c312a42539124a4bf4db489145538aa639d23fac0d3262a1fd235ac4b10d69479619791e4a4b719fc91d5257a16a129485e52558b9e237a5b9c6e916e5494e31b8724a49f2c4c1858b6c9847153c87f43d58502170a1bbc6870746178c65b8db905ee0c8461183d503da02dc4da837681db0b6407682da815310940549030a207440c753524d9e6a358c47d524ba9b23cd41c75031a06200dc11a8dca88d331946378b27190510be21784689d9b1c2c37885db1d9949263779248821b043437252498ed2251a811c54f2045491e23d871e8b4b1c2c2d28f5b20cd490634285b722e53f967f2874ca47b19fc7cf523b8b6e333a91cc47b276d48d630c88ef068148c61d082d4a45f173c23c91bd00320e9c47c8c98a1931a2c864922d8b6e06f227fc4dd1df6109c66584fe9cc7398c623466d8b7a23e43365227954e489c5e3522b8dd61bb45d45229884a10b46654ecd885e13e42138ecca44f046c65152238dd61bb45d150cd87363dea842c31b1aaa190c84243df850a43341ef83a711e21d3a7b6cce91e83152c6564e439892305a57fc11b15fd2c4633d8b108ea708b43a94ae98a3214945744c37873e0b525acc5550dfe1cac72194030f251ece3d98bba965330dc2a58c28957717245db854b16b22aec1168b289e1b14cc78686ef09ba515ca11878516aa3db47a05221a44248f455f5221845208bc565521f8cf62afa90ec5fb21b13d9638386ef1eca0d7290cc72b1c85423e16b82db041e423a7b0c73b0e8610321dfc3a1077e3d8290bc0b90d02198c048847b2235484626e80aa8247108c2158122818b0cac1dc935b018948261d081ef136914366328b9b190614345494f279e4e22c2903c32b21992c361958e5507362c341e5869ca3d31c2c8f451ff8a6648028ded441037a00648bd80b7038a20125b9c971237a4c145e5822f16e53dae2b880ce8bef04e42fb4c758d02510423d8c7496231cac1178b109bcf0cb4385920f1bcd3cc65dd8b8b1e622eca7a1c47b218511d623a8f4a96231ba47a14b0196022c42798c72f1e613a6e33d8f6a986b1dac4d485a50ad20f447ad8e9a977f2efc2a58bac984f309c2a58c34a3db1bcc26e91ed085647ee19583fe956b172455a51f18d46525a6b5cd6b1795452e03f807b05ad3b3e3868ccb1e920d841298ece9eb715bc385914a86bf3d6c51f835e9847308c09d835d18ce05528f6c6f309ba22743c28eaaa3d71d4c5e551e987961ec204bc431160a025a8efc81f105617fa021c043228b03549cd50b185062f9a335c681092619ac9dc8091100941d636f8a7502ce45ea63acc750cd53a7604d83a30d023f0c5f38db928e2067413f8283278a040c190955f09251c8e74e839d0fde1b7c3914f79829a052ca384e9d8d020e747bc8e9d0fdd3ee671388c11db53de60b491449e8722b47a18a2a91ff137426fc57120e904ae095809688131a249f483a10eda477c8c5809b242e23fc26f840891ff06f43af9440835b06b48588f78835b06b40d88fb88da3039406e8e2089bf1b443b28763038a0be426f88fea3b34b3c02b92ef00291fbe23d87ee8e4711ec0de906d1d3e1c8a8ebc68108f606f401a86a3089100d623d81630a89008601a80208bff47342ff83789ebf1a048a3935e9c7711ec7af48af9502153c5d44479915e434c4724027884613742158026879b1a041cd828502be0264049847900f6399c59e8e3b079a451c23a866ea3ab02642184a19943233943c08ca6a3a319ec5954d1f845a298a631c47b00da347c36f8c62a3871374643c1bd28821a2c643443f866210fa8dcc8c711a2207c415884711c546c63878ffd0db9302e3958c0a9e431dac2b6c56f0e16451c3b0956b0ada3c827e3c6fb17653efe2de8e8c94c3366c1d68a6098c309c4644496b92d61aec3638d48887f171421f403389ba00ca309c67f18c1170e2e0861288f3170c23c4d938ee6364a7bec5b51ef93eee7dd8fbe811b02cc04643838de20e0a160c5b705811b0e17886c29bcf0f047e343398a9e0ce21dec3bd1d3122ae03f88aa95cb548c5724c699bce4f9a631cc6918c531860668c60815740a405551a9873e159448051a1a5aa2afa8cfc3990c4e24028cec36901894136379904ca2ef190c6a1504d8d06471a5f0c8c7112e277a510c52914412f7e5ef851d17c130ae378950109ba1e146154993817641344c95165873a3dca7c8cbeb1f213ca61d185d8996f45947944113873a0cac0b2811f027245dc08949b5824a025a2ddc9b513dd13fe37886e50b7613fa636ccb718d935de385839b079635dc7b9519b89ae2f3a8ccc13f029641128cbc0cd242146561298366a31b1db48c644398dbe10e28c7cc6b149d4636385869c907328fc92c861e8c270cb430948138e1a0afc1498839102603344c9518987420da498d51838a623d7a847c3b91eb53bc632092b494630da45184ac9849e333a0ffc77307821ea4778856f03fe451a16ac3c10e160b52506cac903662b1a237c76d08dd) (q (ReplayFast.packedGroup 6 0x16f44b686e50e7e1ce49f386a307bf07e48ce43c5962a2f145b743b599ee2dc21c7d41b10a50e261d086f10eda4d1a1bbc1cb1cb9076e3828f9882af0ddc0e98c8117360e3c5f28157044249fc41388d111761c4a0abc38f17ca074c0ab8c83071230745cd802903b62a4c64083c5076a0e8c2148fe118b231bc2708e830e2e04545e688d0878b0c9c93f8d7f104e234421487132aaa13821dacb431fb62e6a1c7c1571906076c8148a928713055c64181db018e2a4a0abc1db1526074c6408157071230745cd81db1526074c6409283118e207c1c78be51b2e04540f79471168636d4578438f83a632041c48c1d2506231c43686f103b62a4c0e98c810d0a092c637842918b2355c08a81ef13110e260ed8a9307120e9c1d6838e8713076c1c4857703a6320494188d1108e27a44f288df1c2e24dc1ed82e5095206ac839438983a6320494188d1108e0e2457881d307ae1d1c3ba81db1526392c0ed8a93172e3e041d3838f9b7a2f921c4c1d31902076c0ab8a9283b7076c5cd42158e6e3c041f741db83a632040ed821486ef074c2e78c8083b7076c2148c76842b173c0e98c8118b2153c10a43179b42473210acd8b0e21076e0e98c810b9200a42e78c83250623148b8821518de076c7f1920d0d16154418b8db31c290c5e0e98c810b9200a464185cf250623148b888c71c82316410a8c6f03b648342a88fe309521bcc96a8b430d12234442388a5105627943a8822509ba5104a158459238e319463d846d02b230742ae85b10cb60de41ee83db03aa0fe20edc1d30b9200a46408c830b9e4a0c4638e4118b24b545a186f703b63c5c63d41db874e413490381da842b0e240e985c90052320464185cf250623148b892d516861bdc20c8e15042a0e9c9038884842b074c6408fe321a648320e9cb9b218a31bc10a81d318ee28e46418af1045a0c5c0628c6517ca3bfc3a7431783a631dc18b8a9317362bc41168a39190643146378215183a0e3c0e68c650e9e23a4478881f108e0cec5cb811506ed0e3e51c8c83218a31bc10a8d5b07b90c5e0b88a39218a31bc10a850d218a31bc10a81d318ee1ba451c8c83071214cc90086bd183a1cec0ec892d108638544e48c6517ca0cac1ef4215874e0c5c5f28a39018a3074195870713d60db486287b106c231bc632812f076a1c9c39e838f042a0f147898c58878b31bc6418c650aaa1bfc28c84d70a2236f443d8a93111e41721daca391906155437f812f03a631dc1c485170a66050c09f8c590a96135c5cd851110f2390478a8a9306ef51c45a140c58e0e1dc41b580c524010c5e1d38a3919060eb460e8b9b0ee24314637824923fe0f1463241d386da1c1c8628c6f03a60e9c6328317183a1dc4124920123fe2e6c54980c518b2046c8878be4862f43146378a39190631942aa86ff03a60e9c383836d075a2f9419587b106c204bc18b85170a66316426b854b2b310c5e3938f990c2d076e60e83ad17c9074e51c8c83218a31bc632874f11d221b40e98c1d240247fc28b910718b1074e51c8c83218a31bc632874f11de224447888470aaa1c1c1b681d30e4e2bc428b8b9720ba2d0c7948a9283a70f5c51c8c83218a31bc632874f11de2244475887b11d221b42aa86ff09fe27a439e837718b214641da846928ca152c87090eb213e41740e681db03a6045424c90ab15263a8c16e831703350dde1eb8a39190643146378c650e9e23c442384ff0e0e0db429987291f322bc41ee8b9703b22d0c1bb8a9289ff4314637870706da28e464189eb1dee30742ff8be506560d840978c65164e316429984fe9def43146378a390ee209248ff850d8a1a31622ffd0c518de28e46418ef7103a20fc78192a1123a07345498b9b064e0cd4632834111d220ac9c085ff05360e8c5a14ef7a18a31bc51c8c8322e20d046324e7f8e0a494a6adc83f22e21d3c6324a399736356c5f28e7f183a431451c4e7f8e060dac1f64a3998de356c5f2832b07961c0c3b486bd06da316481491a706c22a4c0a1813f14710f1662c83c51525356e5cd876900520db48d3851718ca444462c90c518de2bc4887811b1526356c6da8e4b9e522d0a6adc54b18f33b7c4124a5b86d648c2421cc650caf44041a041578052320c37b85cf0e26231c0ab865718f1055e01485cf19061bdc38988c718ee2e6c4218b4313d6296c2de809b02ae088461d8a3317ca04549038c5516f62544a38488597ca22145784a5b8052320c37b8c77173638546ad465798ee00a46418b9b10862d0c45285e70b5e392c70a8d7118f6296c32b82211cfd392e63b85af0052320c5cd88431686173c44b8157044217520abc09b0052320c37b8c771736057c5f2815715e13906436881f1c73153c725481986162062421c5cf1085383e38685b5084a10a42168f8d22de348252dc5cf14b520661138887103236d26f7cf73079639025c9d24f187d2cd637186db23292ad642388271066238a306c235046600da000c00100d1098e2aa860c84c3098c55a8e3904c237ba55ac26b04be433a131d1091c1e098c8544a27956a289c5c9822716693a7e31b92b49cb730fc55281d919b92d2e5a58ef71745377e3c282531cb53216028804b1bbd30c631391fa852709141494ac980f602042494a598de610ac7df47ef8b9e1bdc1f740cb8d02032c8b9435b8d9631841ad466b873a) (ReplayFast.packedGroup 6 0x29a07ac7b3014e1cd407a822f07be0bec80180a7053222ac20243df814e0a6480183df07eb22ac5ec43df814e0c9c3da8b45015103d605680a70532400c612862b11562d1458a80f510321082030c06119f90e260568b2880c301843d94329815a25b2030c0ad014e0a648018171044e0ca44558bd724fe209c46880610e2d0ca61138735061608dc389894d0d823e5441187ff101e38d413782ad0562166c01d87f4846f0c2c1138735118e2344405881f06520ac20f9c0a705322aec5db854b169502b60f980ad0b9e199480180a7053222ac3998735046e0f7c58086f7141a4b5461d8b09169508de1fa81f3815a173c3329003014e0a64455870f046e2efc6398717118e207c5808db5044e07ca11bc7e50712199411b47b78532178c7074237814e0a6490985b50de225cc21682371d1a08344dc87b68c2711ec30947e5a0060e242da86f10e1a19944b980a7053222ac056870f085a48a465e8a1f0b86204c1b4922e8ccb031c801462b99b2152c64d438999fa0e241fac0ad13b64eb43d94389a006029c14c88ab17b2400c1c48911015a029c1fa8ce30c564a0c463881f1b6a1eca1fad0030712244486480ad0a963f2c1fa8c8c815b02b43d9462f814e0a6480188ab152502b60568f6d20061bc41d08771268d02b605689da88432c2457b40f599b6152c64e40ada0060e840568d411ed902b67b680a7045e0a6480188ab0d022f6419380a904e602b41d3937c815b02b4183836b01e910165f7854b17fd0f7e569854b15a102b619380a7045e02b444343bf910e542440641f39992152c6024167845e1cd4a36889f104e49fc5ec40a9994e152c67240a7814e400c06381f32006029c800897301521b5439c836901361a241d083bf02ce0c54737847313ca2d320b3d08f080902a64b981f32006029c624900101361a2405483a10e8a0da41ef86df0dc21b6484e91b706be54f418a8401279e27940b38fc107fe10821efd003014e4004344809b06d225cc62481f3139202a457283df0ef61c3431741f3a006029c62490010d1202a41d0847b128607cc00a8973081212c459387450cca006442c87e4964f1b5436991bc90b30a0c6b047e58d1211ec49a8015013636e442c84010fca475a332c6e10db217143328e9517cd102604d894308f61a240de8ba70cde1b7c37086d30db209fc8bd89e51d2a41aa0f9c689081215cc9f481f303ca1b4c8a381bc963b042c7248014962b2ff45f64ae5a0021dfc0534777833e09c46e740a78eee2b947a080a695cb029c8008b150a961cd45d492bd19f9029e3bb8ce90eee40040538ae51651029e801832b163a1dd48c580a6963b40a48014ae5a0022c5439a8ae5170e4af45694ae58eee400458a900315ca1cd45dd92bd1bf621e619387172a2e35fc43c88d0962b400c38c89da95e332842a58cde95cb173c7b6437da39a2074932832707462f9c6dc8271060e0df46ae8159039a35a2549cbf50a96300a4f4c1cd23bd1dde3bb90009287059c272917a91571c8c12247778dde400c1d18719249225cc4f48169128635a4383832b1f860e540108787040a22ac3bb49e9a00649244f44a398e0e315a4f6c233046a454a4f5c1c90c1d27a680183a316522f644f4854b19d60de45dd49e987462ea41bc8cae93b7327c2a58cdc93931a6c17c91d88d3736e434d953c930739f42db8019051a10b457246558e6a19548b449198b6e00641418995085a323a194cf9506760ca44238b97254606a448c854b02a125b65c7854b172124de6d584f7176523ae28d89da900329fc5e847198de2251c4759471074635a4081807d130623aca3883a31ad2040c03e896d1b720bcc1d188eb1ad251c40818719126e02a4378816922c2200238cc8eb28e20e8c6b4810300fa1bc436d86d9085a27246e58719084a3a3432049e5802a1f942a049c991d651c41d18d69020601f44b6498397ce25b6212860c926f1094216937b0c1a42c401b48eb815223ac21281f1110640c404d83a3023e059c0cf48eb8bc63f0a054c8eb0bc602a2493c1a9112509263b9824891d702a449388eb0de215cc04d83a30d0e2f9c6dc82f323b207bca388d690206482421280370efe19043bd8ab2815302a4493c08101660304a8284d3002923ae9bd80a9085a4dec1d188eb28e235a408185e317ce0a0c86b48eb8d0e1bc49e785e31b7102a60f780a89173076442387e107c639e46bc488594ea31d243cc221108e27b2421c843022a473440e881f24ca210470693809087026c1d19471033e07344c147cf89ba48e21bcc3ad01361f3c420881f105647346d683788f9f3c0c95081cd060e35a46dc815911711d4637587ce8d4721cc83f45f78de248f200bc127002e0cbc2fb46178dda53aa2ffc0db2465085e01d80d3042e3b8c043450d8dd2488a27fc4f9086111a622b845b20b110666cc83551bd50fe6046824487bf287c29b8926878b1a04507428b83e6033a0fcc3c524890236624947305162c74195896d03f20ee41cc828d011a492c1b48013120245ca0fcc369077207e21e2c3c5178a3cf4596408d8b7a1c34a39828b065625b474c816b011a11f429f80cf0dca1ce41ef408da8e60a2c58e83b906d202340fcc73b01ea0f7c18e408d87720da4195896d28e60a341fc8e9902d614ec9f386a303f2100c02b808c87f33a640b5870d0656)))) (q (q (ReplayFast.packedGroup 6 0x3abc0c99027031a3fac0d2817101fa15dc85c80e303be1fac4348155216a12646b784cc82ab37ac07a8eaf0326409c0c68feb034a03f42bb81712172038c0ef87eb10d205540b3c48702ce131a0aac41301ea3abc0c99027031a3fac0d280fd0aee05c485c80e303be1fa40cb804700f6061c2318461217e42ec27e8591125e04146b4845f006d03d607e8171010637ac07a9027031e42e40aa81871ade1cec3bd418f83a63fac0c780f5204e37ac07e8d39047642ec2458436847701f406981710aee022422590b508b6201c3cb879b0f461fa40ef83f3035242f485984af07e22a4410bd0a504ea429a0e9c0f5204e37ac01d80d301fa05c42bb93990eb9061e2d493871add03d60b881871fd603d49888deb01a61e84a4f41ad83e2409a0bac80701a64ef2061c0e3011201ec04e8487216e01e424b84c710ce2194934885b091e4894003906508e2497415e9537214e38c406190b282ab038c40387970f46527a083d0bf086637ac9289269100e01a40378eaf000e284c12e88c30bd60be494540fd81fa42d408390bb02aa42f428082f282ab041c11d90bb143e03f485a81552172114c0e94155a34e12bc307883b03920552083c0fd216a05d424090b7081e1234757823b1bd6041c02781ad217a04b40b88216835b05d404491a282eb08ec07e8d6f03a614da043cdeb091a3abc24090b706b6117485f849f081e021c9b78446810f37ac069803b009e21343d1808702e205d45148fea820f08ec00e81ad02023e6c081810701fa42d469c8373217614dc6f583e118d6176c85f845d03a50f8638d8703217e11748bd8d71026243021b9c50505e73194109c45b1bd506b611d8d39035903f6027823b1a724bcc07e8a4f242a06b62da8c6b0e0a287c7404105820e04142098d39042503f611d804f25e6220c08f823b009e4bcc20984211fd600dc2dc80fd0e3206b401682c3218242ec10185c907c2419485d8089063a032406682f305ee1fe422690a52166076c1b98adb13ae2f8c1138ad887c337ac83290a718fe07ac1f0879f1d5e21a424692ab217106b685d8413011224bc85f8deb08ca06b45098ae715d22baa0d6c31d019a0be422840fd8476013c979871902e210847f59387027e05240d68deb1f36409c07e845f125e485429b87051f51117e3cd87a701b6015403a808920ca00b443f81eb05863abc85390c1091a121c18e8d4705ba4c92210c23b0206293c11d804f25e61a140c6877a847708ec85a8405a70e46d4a15423b89fa42ec11d90b907eb114c0ab438989360d962bd8a4684770b7c1b2902709fa42ec2738481085242dc20783891bd6116c014823b13d642f21efc45b06b50e261b284fd02a90d9627e90bb091a120475790b7027a37ac7cd845b0a0a0d6e994880685bf112c85a42bb88c6055a109c603089d07ce0a18f9a834f127424d90c11cd242f206bc05500ee035a061c0551bfa030a0b3c497216d0226044815681eb04f47cd40eba4d2201a06bc2df0ff902269868d6f01a234e407880eb01de429c75790271bd601cc01d805502ce430404481eb00d2248c83281a70652213c7ac80d7216a03d415d87a3214a120416f90b7093e1eba06bc167218203c48538deb01d63abc04489230586213a044c167218237ac077902701d63abc07890a701a21e5c93487a302ae069c0f98f370112112c6f58055007642d492b845d009e035c85f90a50426168483242138bc6084c22f40899bd600ec9c390b508ba013c85f85a10112419414c829d0bc60d6622f90a48653119422d90bf058642d20d3c1ab034e42f485d830f88b60ab69c390b484532b842d08299053a41943ac90a483e71e5c3d183f6834f06ac0d490bd116642ca0b3c0f1214e0b946f5805501d63abc01d807301de409c0688d39089642d425381672176116c24787950f2e1e746fe88930f46206c85981ab034a069c85e8feb1f3607cc83293390546073c63f830e83e70424059835106b23a5429d91b682cf112c85a84a701e2429c172868b1bd601540758eaf007601cc077902701a2059c3d787a303e618c407ac03b109e178c07a899b04270a6404441f380e637ac01d8c7f0c61059e077902701d63abc07890a7017234e40d581a9034a069c85e90b31fd63e6c2c7853d016e14ec1ac9393027e0f2c9f181a11abe1d0c90582131e960ae4a9b8c7f157903d622183f71e6d030e43184da815b126406f84c710ce494493480c2815334ac3a240a78dde1da4357406180c2029c14c9003115602b407a8b0119560ab405440f5a006029c14c88ab17b233f405681f301ea059c19441f399fa02b405382ad06c902b667e8911071207cc31083df0d0202b405387351652276c7c083ad0452210441f8897105645c41ad85d287bf11ec05680a7245a4e34345827116520c2c7c083ad10823e5c41586c119110e2680180a705320fd20f9d003014e0a644558bd919fa0e2415683df014e0c2c14c924703e6244477087b287bf029c6558365875a3bcc5e542ad82ce1eca07ac0ad184d02a6602854b17ed018603085cf06ca3db2030c0610f6603d437890031eda1da43578bd9015233f42db80ad014e1cd41138db51046203c00c8271055a0c2c59440a999fa02a40b3c0ad014e206459440f5814e1cd407a87b302ce2bc4317822f0b2651b20b3c9db0dde400c3b486af02ce) (q (ReplayFast.packedGroup 6 0x3ac42e404190a221548e0879f013e3d72005c00b00aa37aa005c041001642e42bf80e3000242dc25081ab00f21e2404280871e3243041728047214d021e0058d6f24d2002c85c80e3000e3cdc75a8dea810b002c02090b90afe038c00090b710ce46b2023c2dd0016036475780891a720bc417590b3214a0adc24883e7063d002e02081ab000e3cdc023800b1f36021c7b387c323821f9c3cd809d05ba02840ee83d71bd60214521409d8082002c7cd8087000e3cdc07b8001216e12840d58079026e036c6f540878a160b7a005c44b216a021c7f581cd0016000485b8deb01b6015402084a1035601e43d7885b106d002e08481c100fa001c04482dd019e12c486082e505e20bac85390b3214a4f14a5d83a100160682043cdeb01b6001c79b8055008e000485b8041094206ac03c8bb110061f143e593250fc60b740ee83d7010b0c249e290a6808f001c0618f368083000485b90bd0082127c15640418082430404e90bb008e0ca46f540478082430404290b30352027485d90bd000242dc03c80071e6e02246f5803d01b6123c08287970f360ba43d187e9100a021c0238eaf0b0a0402043c1a9000e3cdc0bd80d91292021c0ee8299214e0f5c40b4041810a42cc0d48001216e01e40038f3705e2028c757804101aa03f46f5810580aa041207ec09d217642f41878dea8147027485e80fd01460402082c7d1091d03f604290b305e2027485d90bd270e42d402d80fd0203123485c40fd800242dc03c80e30b0a49ac4348166810b37ac07e809d2176021422d82de810b036c0038f37007a42f40e5808901fa12bc72e90a5091e1e5c3d1848d1d5e05ec04282750532429c17b93d681fb027485d80071e6e42e42c28deb007a291a051d0bb08a60ab204ed0bd270e02746b790bd0112028a04ec0071e6e37ac01e80db00d21e5c3d180fd091a027207ed0bd21724e1c85a80071e6e37ac01e80db00d21e7c4348001216e127c26440d9800e3cdc0bd806681af001c79b80f703e5000606b80071e6e121c75791b5216a120485c806701b205ec0bb90271fd637ac6b780010f2a050c7cd850301f9035e06b84871d5d035e06b8105204d035e85d80811bd646d485a845b100e035c236810101f904160038f3702f612040334101a17642dc0038f371bd600f42408389217103d6994806880cf03d40288deb0202429c0338a1307660a6408240678202429c6f580f500a2001c79b806701f23fac07b8f9b0bc6041c4708299053a0d62083cdeb00a201f485c8d391ade1184209892f2176113c27c84348203041c14c81011ade104c97d91c4820337ac0038f37008205d207ac0f50202041e6f580071e6e019c07b8f9b01f23fac85c808311c235bc23084132176113c8e281430e1a4bec6d48d9d07460682082c29d25624292080c2990106022407a94ab1951019e03380071e6e010485c90bb1bd611840ba4067a17203640038f37008237aca4f81750f4a35bc23187bb082642fc08e84e700ce24bc8e2853701ea4bec3bf8da881af035c7f540fd8a7a42f207acdeb20ca429c63f87bc81af001c79b817701f21e543cb87cb0f4605740038f3702ee02240d881af217a42cc25a8e6112a2085a061c17b015b1234757409d87ee3aba043c0e1262d019e20985772172001c79b8deb007a037c8e2849500ce42fc231933e80cf42e420991b5216e471425c90bd00f23e2c8608495019a48542f38deb01be001c79b803d00aa15dc0448d39125e1b0c8d690b310ce219493487a300ce31fc04e80871d5d02760038f3709960fdc14c93c9204d021e2488d93064101be0258eae808f001c79b81c9037e07147cd90271fd605cc1884007808e42ec07a80fd0aee022400390b500b601bc85c848d1d5e01cc04390b7093e02746f5880701a60f7c3ca879b0a0214143f490bd1f3612bc2cb81c9204e1d747f5807d28c2033c78f82dd124e42ca04ec007216a011c10990ba810f001c85a8047217637ac22d804700de42e46f580f5091a3abc00390b5009e42ec40387950f361efc3f48881010e139c096810102063e6c7f585052ac9021e02390bb01fa15dc8f7852d1f36140409e90bd0a7a0272037c007216a011c85d8453010e219c934806f216e121c75788071bd5021e00390b5008e42ec229849901fa15dc0438dea813b3fac3ae9026810f037c263406f808e42ec22980f501fa15dc92892692256140428290bd1f3637ac09e8807204e030c75740079bd6001c22590b8800f001c757804721761184403879f10d21e6c3f487970f46034c07e8577098e126c24e8497217a430485b853d010208a47f590a70eba069c8134007808e42ec07a8089013a123424390b9216e125c6f580df08c2021c433886524d2216c912806900de4194003925d057a11c450982c318f9021e24690b9008e42ec07e857701be11840b34047810e011c02784fd25e61a143bd404789fa02b407a8047010e104c5279215020a3482056c0fd011203d404e8689010e37ac69c925d057a0b340aa82cf214e429421b90bd0b3e42e481380d708c613f449790be810f022407e80f51bd615dc85a8087217235bc24c80df015a131c2f3886724d2041c40392251d5e419404e84910bc60b346e0863e82ab16441674087a16a03f42ce858f204e42f427e813f0a6a3e6c285808681eb03d4757848d01ea) (ReplayFast.packedGroup 6 0x22bc4678891118a21dc43680e5075e03ac6948bb281d71bdc0618ba9133e075c0e88bb309ae261c2aa8279023214448bf90aa81cb173c38b88c522e21d3c5d940d79796030c5c585cf0e2e231c0048a81115e036483188d1108e21b441580530d0a1bc45d4899d133e15dc8e38b9501ae2f4c69888d312960eb434986950c9607540e7837b1c0a157a06bc9a901ae507206ccbcb0e5a40e2004cbb317162f2c0298719165609cc06981710b9e1c5c46388a510561cb434286f101862ea426b86fb03662eec7cf8b9501b22e6c3c880091a623cac00b856904622f22004c6fb01862ea426b85cf0e2e234442388c7105623145e5872d0dce1a2c251864f1bee1e2c5e980fb11a6252c950900f0d2a1574070800881b3196c32c86cb0d1632246fb8bd280a72f0c5d986fb01b203ac5dd80e500a62e545d980c3175214742e789a10cd62e2c07a8bd3002e15bc90b856c81eb0eb423c40eb9766030c34c8ba881cb2ecc0618ba90a3a1424463886d126e2a02029c0c317522ecc28e8509118e21b402980612b89014e5e18bb301862ea428e8509118e21b42e786fb0ee614bc5e98b9b23a61cd4457805301b22f242de8681230e321a06ccbcb01ab173c78b40c38e1e10a406a80d90d02030c00b846f0c1201a2061cbd31342035406c870f0186250c8e1842b14e9036607280d917a5039606a89a10e1623fc61a842917862f2c2e78bbb202e25ea06fc43d1fd9035621480d51785036e1d3957e81ab035433a84dd15021bcc38789a10b9247444e38c630b9e38eca2080331716145c2a8842b270e1c5c7df88cf0c72224406d8569238e235206dcbc91736173c5dd905d172a0da46fa8bb281ab2a0437980db17a603545ca85730b9e14bc1de8f310a9a2eea06dc0db177614c426784dd2866231c44b86f31342108c2148efb178638b44ab805317963efc5e440db9502153480b89f481b3173c37b8bcb08523c5c5e140d79502005c4d081cd03b22eec2d385691eb616a206ac0d51776035c0e685310b4d035e38584cf01aa2eecaaa80170e2a234442383dd074e15a43b240d5950215340ec8bb3002e0d246dd88d10aa2211c1ee83a71c9d005e373899d133e1d1c3b5876d17762e5406a90170b9e1c5c46388cf11a222444238017150215340ec905d284a16341f18551036e0b8c24d80e525021f4c1db94eb09ba510421489c6802f1dac5dd80d5202e173c385801681ab1dac7fa8ba91776173c38b8a491765034e5e589c70e32418a061c5cf17a1005e3b68b95002e0e9c3ab9425039a049c7c184872855005e39e89a10186073409581270846332ca2b8f39002e08647a440c38eda2e5438b88d1108e231c45289a107c60c1c26e90290856030c3aa80d320ea06f2069c897179610a44ab8bc281872e2c3b3854128821a2c34d846d17962cac8319502815b0764a128717074e258446740a38cfe454475f88f91922482a050c39f2a26240204fd177238d02761d1809b0eee2f9a044ce2904be43f2043c68321c50216325806f875a4952034c23900d22e4c5b68b131786089c842406980de01a491080851656021c9a988c6810f1c4c37d8b5a810b01a40378085010e2f847e38712810f01a403792d4810b4684565406f8b9e01a6688823903f24212033c39723d501567c98ce4808f15a42ca40418eda1eb201ecf2d1e8a09946be400b801600f47288265214500f613582671bc9002e88a8e1904d2421a003c7430e7633d47b04001800e3cdc6f5803d0082104c22591c52172125425c90bd00020d9485d40018082104c8e28f8b242a002c81380d70286010425c90bd1bd6112c85c80df2182125400090b700f23e6c0da8047214e0b948554047a182010425c90bd1bd6037c2f380550016409c00090b700f2011c36190b2808f03349e14041808e42d400090b7000e3cdc02090b91bd635bc01e80df01e90106023800b204e010400090b7216a37ac0a190bb07be02b2023c00b204e01040dd90b50002001c044804700ce42ec28090bd00de080403490b9095e183ca2b91a7140239b409c91e919324eda034d0b500ce42ec6f5845b000242dc0038f37007a037c0348795109220da037d0b500ce42ec28090bd0016409c00090b7093e15dc2cb90b908a637ac0038f37007a037c99f40678016409c0a18040808f002c8138041028637ac0b8800b204e42d485d845b0a0242f402381f100ce3264042406780ce01ba023c00b204e01040dd90b52176140485e80471bd6116c0038f37007a05c400090b7081e016c03c8139010a32640338eaf00f606247f580f9010e42e406f841700d2168c01b40878c1e0f4472440678016409c02081bb000242dc85a840f093e02240338807095e183c3ca8e610ebe2124a9b8470810b42d485d8deb08b6001c79b803d02e202140ba8eae810b002c81380010312151a023c00b035901067cd90b5000242dc0038f371bd600f40238085008244aa042c047000e3cdc6f5803d1f3603dc00090b7216a103c24f805b0016409c03c8d6f08b642ec1bf90c1010a42f40da815b0f061f043e4820310b6215423884470c8a54dc348813701ba034c8538eaf056e3eb2042c00b234a409a023cdeb1f3642d400590270a1642f402391a51add011e0038f37007a000485b90b5093e011c85c80df25ba01a2023d0b5000242dc24688371d5e))) (q (ReplayFast.packedGroup 6 0x8840228429162608949108573013a2c8453286f70a9a2c8c08b85cd179e2c1c0ab81d309b209e46948899098a0b9c17881d10ef9097e0c3819b163e09742e78ae304be099e214806884bf027c38b88d1108e233c4488ad715962c3c4a9894f053221e4532854d03b241748fb83e30752163212ec09f2035066e0c38acb15ae0c9c04f8b0f160e066c1108335103a45c48ff8ae3068209720cdc18723fe061c2148b13160e055c56b809f161e2b8c0cd903d14ca076432b825d93c22c820cdc18708462b2c56b832712aa2afc90f9221066a208c41e8cb509ba2c5c52c89151635061e04f80611596061c58f8afd03362b8c587878114ca2bcc2e7871711a2211c7748b1f0b9e1c5c4638acb15ae185c5658b1f0b9e1c5c463881f15ae49fc110867515c621e455f806918360d343bc906f16421c3433688d683372b2c0c38b1f013e2c3c57e878114ca2bcc03083a10b9e1c5c463881f1056312456b861724fe08840f7809d157e066c1508dce8477243c583418795fa2b2c04f8b0f160e061c571823b14ca046c4878875104e031484c8ad68477061c571877115fa2c1c26b81570dde027c0308acb0dda2c3c11d8b210e561bfc30c88ef1ca61abc4588b1b15ae236419386470d9d08ee0c38ae312aa296a0c3cafd160e027c5878061159609745328187039a262456b825f04422c1c04f8b0f15fa055c91a8b2115960f5c397806104ba29943769249157e0c6c9108b130d0a46ec58b9215087a08ec46c82a506da43ca12fcad715fa027c58781570a4a01845658c7924fd061e04f8b0f15962bf40308157160e097453285250dde099c590876904be09d41d38df3030e154456b95252b4249fa13acacb013e1e3c19380a715ad097e57e8157013e2c3c5658061160e097453282671642149412f90d11081099e565809f161e2c1c37686ff0cae15540d68ad684bf2b2c04f8b0f07ba0e9c1f186ef00c22bf437687691be6061c2a88ad72a4a1cbc44888d90cea0a943a283a3157d09760ec811b121e21d442387e1104e0f8c1ee8d790fe60cea11dc09f161e2bf429280611dbd08c60028dda84531b5464840d783ba035a10bc41709fd0856341926e8427540478641c98db20722100c6f3238d07fe0468eb283f3170476c41f38b6a3a7a0efc70b1bdd0776335872283af00245e840058d4200120eac52b2265074e28f8466839f40bc8c141cb8de2454a0e4c6d308710706a918f90837f0cfc5d541b38b7a197a07ac0511371027e07a8a6512aa004459090c5163e2c1c37b85cf013e0cac5658d0315fa1bcc71584dd0a623bec1ff8429110a2c4c78b8b1a813f004459090c5163e064c468809f15c603d45328ad7156a2b2a07ad0c5163e055c7fc8afd0a52004459085cf0326231c565889701ea2c6c4ab8b130e321a142e78abf15fa027c5718193118a06fc0d991710dee365c1a68a6109d22f3a0dfc09f15c62afc06b8629069a2b5a07ac09f15c603d40d9c66b15ad027e8628b1f02ae2b2c04f8afd0a622c1c29184290c8635540aec3692275027e04f90c5163d027e27386291dfa2d5c3b983a1013e2c6c2e7942f1e2e2c4a04fc09f03661dcc8628b1f02ba2c4c378867f0bee5524532891b15ad05760ae85cf234105762e7877312aa0e7c0ae81ff22f21b4c6438b20813f19d40df8b1322b2487c0f08b1f0b9e0da404f41bf8cea1dcc37880192a923e7c60d8ad714ca14bc9239241085218dc5838afd06722c7a0dec42915f906ee37688a91f66231c193819315ae031458f41b38e5614bc59041af917221d20d6c0ab1b7a22ac39184dd074e1c648ac80610f25069e37382148327173c941418f86d630da0c6cbcb0e5a38f20c4c7690e062c32051c3c11dd9010634f87090082028a0c3d5671be2122435c417b8a760e320bbd10b11ce05dc6258f6f17a105de395872f0e5a342c6098e551a0905d668c8b2082cf3dc488990db1c9a3be48a4905f02f640aa078cda9252e03c49e28e5f1e49011e7a887211ed100d668583ad189500461708df70022419c0ba8569008e0324358803502cd011e385801120ce3c2c02389f882eb15a425584b1059100464d48df70ad21dac739856f1e1607c483d801082cf198c358415d873e37a20adcd8d266905561cd8f8e827b01442f2412d9bfe43741329070825743f484982651c510476a6c8f1a823317ac534410795f22bb2082cf1f1e3504060a38bb703b2289a07ec1f9212103ee2118f2e81f3153c38840eb989e33b40ec8ab081330e6c16d903301320a0401b40a38eda1bc434f83c31bda1c2405140538b9e1c4a00cc6f11f1100260618ba9001201845d985cf14422e6a004c053001248b42db801905fe268407586630b4a1a940fa40eb80122ecc07584cf0a1223148b88053245a1a2c5e98d312bce15444c140eb80a62e6c5d986850de2030c5d48f9f115e173c510400981862ea46c3800881cb0e6413e83bb072503661dc8017885a10945a440098186014c00480d7115e2f2c39685cf0de226844f790630bf2005c5e9839b0656036468a8281084a10b44e840d98656173c5e586f1074e239471785511f62109473e842d191e18346ef40d78e320cac59b40098b9e2f2c02986f10186002454088af01b2418c06b8bbb01ca2f4c00b870b0ae602b45ca40e581ae2eec0618b8b0b9e1c5c46380091502) (q (ReplayFast.packedGroup 6 0x1d403b82c906da3fda164c7690e061bbc876866711f614e48f9428f843a1da438180210dde0a3c87686671d4e23ec29d91f2851f087417987690dde06442448744843b1da401086ef05f20b2414780210ed21c0c03a807900ee3fec87682fd043a1ee47a5421d80f201d403b8ffb00420a3c8ee820f1fce087410d88f91fde1da438190ed05f21bbc3af86611d6e404c0ca8d671fbe3ffc12c9005061240442be8944861329043b487030dde01d403c841d0e4240342f69014851f008417c87690e061bbc03a807900ee23ec1848ffb201623e4876828f0cc223f47f7820f032a359c7f38fdf1ffe09641ec89328613008417c87690dde0b260c882c885f31da438186ef00f201cc03b8ebd0dae43b417c8df311f614ec33088fd1b290be63b4870300e601e403b8ebd21da1b5c37791dd23e6086c29d8eef253e3b4c20e83451dca0c6c73d850b1d8e410c4a042f380e601dc1b68eba8043026c038807500e601dc01081690dae3a1c13e83a302d2067423981e28043008426e901e812f0b744d3402180c2492404d83a305e6058c17c86890e320e8c038807900e601dc23d840909263af4738805705b6008404b42f9949a1c6403c807714890bce03a807300ee3a1c81b8e8b13aa295c1d689ba85d321f44d341f383e62902173c1b300d90b86113893c859b0b3452982df8a6a480216ed44710f90b3652982cd0f723a92166c2cd1376267c43e8327105a479c0f089771f2a254a166c2cd00ea01dc512891f137629342a6899f13fe19e43bf8976859b1dc437782cc859f18046b142cd87420b263dc8744857b276400889ca834b06940d59008855b1c3c03442a9819a11d206ac5cf01a9066e0cd8bba854b01fc04080bf01821e32150c0371cce4b1a14ec6ab07961d8a13ad22116d9097e4f786c704bd04d609a8bba84bf0cd4004425da2321c647ce423b841a3082112c0b9257107ee113822d16d90756218804b1b6d074e28d8156839f254452841bb8c4a055a07dc5ab0902073a015cd8b01f606ec214802b199a19dc661402b8056173c2fe8cd112e233120dec1fb09a2476a0ddc01109c206f408a802b0b9e31b45cc896b0cee10a40dd41d198ca14ac65c41ad835a00a20dec51728ad06ee0ab81ad8a5606b207dc52302ad035696a8008805706ec387801100562e7c5a380d502ae148c2148cc081ab145c387802b173e515c08a87350b9e1bdc0c988c7112e17443658d49179500ae01580fb0dee035207dc1bb0022145c2e7870f1096515c08a8c19176a0352015c1bb0022362c015842902ae148c662402b8a2e362c26e95010de6064c46388c5114a45c432a81bd18561e1401580fa837b10a40ab8523197d06ee0dd852b0a4231920ddc0610a2e173ca2b811518da2eec60c8429035b32cc0ab419ba39a30020c3c4dd090e151a0c2c265211505fe6898e20826b49fc600402b806200ac789801c82671b04029412982360486116833b02661a8c41241178dda04d45a98737060e08844198fab05a503c6116804481b711ec7879440814f225c1169344813f31fc022c03300b2031456b8045022a2b2c04f8b0f23fe061a02cc059157e2b2c04f8b0f008a045458f8e8315fa173c96a819a80b300cc56580a714ca027c587854d008a045402c91cd066e2b5c36380c5011a46a458f8b1b16421fbc74181bd1bc101660228115013e2c3c412887300b208ec57e4059904e23443798033073e2b2c0538a65013e2c3c2a68045022a15cc590872b037610a48ac916703262c7a019c0a714ca027c5878045022a2b8c0ec80590066045c60d812102fe0564078881f1082036c1ee40f1814e2b2c5718059022e2c6c33c8a65008a045404f8b0f03b2153409081851182020c0bf81590066306c1cd91590cea0cec19b82210d9a1b047bd957f08520b6c45c8b21074e2bf446e80f110ea23c441084f10af6371a090c03300b2045c60d839b22b219d40538acb15c6027c5878a6503b2011408a87db0fbe479c422833b07c60f741108307074e10a416d957f02062b1208bc059022e07446318032822f027c5878acb008a04540538afd1d062c7c377803300b219d4631921f08f62c4c38f85b70c6e293c8b9870318d500ce0538acb15c6027c5878a6503b2011408a895515ae0c64590870b022e061c09481210066332c74741179596027c5878045022a01648ac8b07221e06f202cc09f161e2b2c0538a650a9a011408a80591b3e2b5a02ccae3013e2c3c0538a65008a0454565854d1e9a05fc0ac81d9030a1bb402c8b1b0e5a24b415483a72afe2afa02cc117008a048402c41179596029c5328045022a027c587854d0ea22bf2053c09f161e2b2c0228115014e049c57e811715ad061e57e8117a21e2c1a053cacb008a045404f811700c22bf40c38b1f014e2c840e986bf0dda2c3c58385550359074e04f8ae9161d061e5658045022a027c5878e83024e2bf208bc127008903b639d80ed1f05011604f8045022e48440c341d1a43e066e2148b12822f01140c3809f161e25545328117163e173ca2b84dd1c56145c583871702ae231446791711122066c59085551162075404691ed2601066e19586f30e160f2c7a492d1241e3aaa08bcf55030d011656b872f030e1bcc565809f161e254c4a7819b163e173c12e87172a2e231c46288cf103e20ac448825f24fe) (ReplayFast.packedGroup 6 0xa7c83c413389de2a5a06ccd830335025e57f8acc80f3443419d40778e0e2e8203ac4af22f901ce08a809c80e3156434b8b888043008403888c700a61bec0c98a1b004201c446380531176008403888c700a655540108071118e173c38b852b00a61bec503407180e601c403c802100ee39540c9807500a501de038882b0042014c37d899110fa26ba039c071004201cc04b81dd0b9e01da04bc073012e25a4170898e812f00842e7807100ef25bc0ab4073885201cc4bb899f045e28d2039c429101601cc03b8097055e19ec51a409780e2207c010896302660cd203ac6fb143501c64cf882b10fa26ec03a80d9004201c41eb870f04cd01d6631807880e323148b8882b00f201d4038831118c626b2038c8c522e201d4038809704420b3403c8c631056207c44b8021066a0c3c36585cf0ba9025e03c80d907ae11ec63182cd057a026c6dc83a3002a08549e24075812e01d20eec80b01b201cc03b896905560c2c49e4075901603640398a3500ea25a4a9d893c80eb28d440580d900e601dc03a87992a7624aa03ac96300ea20ac3ec807900e621f4429896503ba240a04bc82b0fb201d4039829d10160364039807700e2263c71b893c80e30084436807102ae004429480612b8a2842038ca57004201e4212842d0b6e20ac06c83d700e20c244ca8e670db6087203cc0790042173c526809728a901e652680210b9e01e404bc8a71192025a03cc02101b20f5c0f9807914821c3451a8a570b6a064c463882b06120cac10ec02101ae3ce4508891f13f6340c004407980f201dc6978a5683e701d403b81f3118e20ac10e83a707960dec4dd421d946a0a3c52081f3118e229441587d901b201e403b82e9043a16cc164865b0d1619e4ab589770ed60b72174ca35051e29040f988c7114a20ac40587d901b229344cf82f905d216cc4bb8c5f0736374c16ec71920a10b2603c807705910a3e0f988c710560b741e5830f051e3ec421484d500420f2c1d3802b10da20ac03a807700220184277837b13590a3e01082dd00561c3c03b828f067a0e1c87480110a6d0b760f988c705ba20ac40587d905d301d403989fb149a267c17c885310fa25dc48f89bb02d255fa16ec42914690a3e0f988c710560cac214830e830708b402c40d9804203642e7819303061c5c4d389d5051e023401541838042173c06c89d503064aec38986f914810a3e18c82e90de2008406c81930b9e275438789c10e2e0b741478517022a0e7c343945722c631ca18cc02101b2064c4ea831f011a0ca418c89a6865303644ea8021257639dc520431980ea01dc18c895c863f008406c8182863327041168d3a85d3008406c85cf05d21bec50542e98e26008206cc9d5118e20ac45280d905d10c4643e898e857b20ac3ec807500e621f415e430f932e21f44d842e980421c3c816808d137621f40eb40d985d2231c405808d133e293417c80d912ed0be6010870f00e601dc33c82af05e7089c02c42e99376231c415887d059b002401042c98b66197215ec85312110a764b1896910fa214c4b280d7120508765e5887d136d07ce01081838b9e025e015871680430b344ea8097004225da04bc097133e05ee1138044812f267c04b830b0089025e1798a5300ea01cc03b82ab10221f7ca038853043a1af44fd402183e605ec4d3817b012e294c01082cd00221da44838981130a2eec1cd940703b23fa43ef898f108a507417c417b83e6295c04b8a530dde00443818769030630041cd8f7b1ee60f2c1958e551ce614ec0bd827d053a28e4305869c8307294c3b486bd0306025c16682bd135626b4a03811b0fb621bc48789ae857b1ee452987690dde509a0c1c09703e6294c3778021124a24243b487b9284d025e17981f314a6060c15e82c9145e517c08a8096859300445dd8f5705b90af60c1807500e60af40088bbb0592325215ec1f300ea01cc50182bd10621f7c42989a6857b07cc174418383e6060c529807500ee501c3eb926510fa0dec1d382bd131e269c17cd4070fc222546f985511322146482e42bd83e6294c4f089a68307294c01082cd00ea01cc15e890b0a9a261443e88310fbe214c0c18f57138907ce16681f313a90b261c7887c83e701d403b82c905e6501c3eb926528a607cc63189ba85e7008448f42c994a6431451241f3949a07cc16682c905e60be2184c07500ee26eca2989d485f301d403b898128a62612179c2c903e621f44dd42c983e601e403b882f114651546978a41133e26ec51a8a5300ea01dc34391bb044234ea10ec76f144907ce16689d514a60e6c3448dc1043a139427181f2843b1d1c10e82c914a60e6c3448dc1066605b46f18b4c8593294c1cd86891b820b24030842303e50b2603c8077149a07cc525842514690876529839b0d12370473e854108ee07ce529802100e201e403b891f144a2934828854d0fba292c4518a351a5e18340f9402194a60b34862821d00420914377870706da0cac1ce807100ea01e403990ef02d20f241e390051d120e5423e8e57051a19a41048cbc851f01d403b897d134e38fc4ae421d843a01d403b828f14ae27544dd8d1b0dfe2842147c21d144a295c2aa8a10843b00843818769043a3f3414782c91be63a9c51682f907a60bca17cc66721d90bce03880cf00ea01dc3fd8ff71cae03a41a2834311950b26147821d0042))))) (q (q (q (ReplayFast.packedGroup 6 0x173c09a8214863300ac8ba40d580a6231c40f801102e604d476080d500120d040198e55045a56bc4828a32842b324c0f4408180fe02049dc41dd8662369a09ad029063204d438c81dd218e4dec2db801100c21c2c3788053118e21b42168ccb1b120e020eec053118e207c0048b5106922fca09ac173026a30a40ee805311a2211c463881f00122fcc93f8a15239907765a880d5193d04d638781d700a6231c415881f0022018409a822106b207748658c0100e6066a0eec01106321a0409a82211d0604541a283a3013651c40ee907d042a078c26a84de86b3014c46386e70c2e300445486c503bb173c6bd413580a6231c40f813500a6231c40f85cf03ba0cd218cc3190e320c64008817320520d62164c52905910d66387835903ae173c64f8c3f18120d6c66e43598b9e1c3c7ee835903ae0bb433b8ca719ca303c1adc52710f10d6602988c700c23f3a1a6cc0711510c66373801100c2014c463824506320d341abcf6311510d3659880d5180d0c6600882451fba004412286e70e1e018402988c703ae22a464b827b069a0c645bc8053118a2c0c2d981b516b50d3602988c7103e1c3c008824503ae09ec1a4cdb500890d160b982ac86872cfc07c8a7714e623ac537434196a22d6c6818a7a867f231c029433d8bc6027a19cd5330c021ea2144c2891631064e76581931a463b0a07ec23901f90c463878ef080ab01542938c9684eb1d9425e876284bf173c0f4caa5001203e464f41d59e0e07520b9c17303d21a2405041e9818e467c0b9889d0022173c38583c10f520c440f486f309ba379c12f86f306d23c4c21580371d9e479212fc4dd0de61c2c5a286a70f9e184409c832f06cd07a600885cf00a6231c40f870f03d22b3c004858104be09d493f41e980c2014c463886d0b9e1b9c45481e90e5e1b1464984ef17d90c4603e807f2a0226cc1ab80611ec616ea0b9c42900221c3c29b83110eda1bc434291852a9205ca0e0c1c1150a19e453541c1864e07047ca867914c5070601581c114e629c445f8a7682e71c3c0b98640866719e4555431f8e1e035c3204311802210a43878a1f0b9e05720dac701233504de0da8136834f173c0d342f39f661b3420542e988b6055a170c13d2561097e39a8ee7193e03e455241c194f203e45a740d788521c34170831900120ba437885b506561b9426a80d70532014c463886d103e173c3878011168a01842778c9705e6097a06bc70d05c20c6414c831106361a1417486f10b6a0cac3728333085a035c2e184e5197a314456481c100f6163c75440d780fe16d4199842d0e1a0b8418c829908520ba4378832b0dca135402988c710da232437380d7063e32f4030828d09de2d9c64b88ac86671edc18c4329861210ba18cc2e10b6a1c341958f3906310c7e37885b50e1a0cac37284e500221a1421681cb04a6170c143843f1326022c3bd8f33259e4bbc88d4319861e002417082e90b9e035c5a880f914f50c461b481fe861f1c342da842d05c21594378832b197a0c2611983d485d310a46c542e18012014c463881f0e1e10a40b982e100562f7c50f85f724fe088474e8629044e2cfa170c00900a6231c40f870f05c249fc17981730012014c46382e1103e49fc110842905d20184193882b0d0a16d421687190de21c344bc9229002232f47cf8b810b86318459c42e98012014c463881f05c249fc0b98719085221b41748fd716a10be655c8ab685c305cc38c8b3305c20024174c70f05e50b86004817308520b8402988c7103e018416e83a114450b862148bf300a6231c40f800910da0cd436684ee84f72ccc33c8c0e82e710a46c58053118e002421482e111a2211c415881f04f60be40b98bf315fa089c5a880191852238c0088cae82e710a413d8bf30e1e0b84110827b0852325429b82f90012109402988c70b6a207c21689fd05d248a4378870d119e224446288771056473464681570df632f474682530b8613541389381281e0e9c0b98c99166a163409781410982144c2348dc885f310a413d8a9685d316d41109229085a1bc45f98a970e1a014c463882b103e47340bc940f04e2170c65e427b80a6231c4368425085a00242e780f905d209ec2148061002203e455742e98b6a1bc427795c509aa244c746427b8012173c07c89210b9e0024170822101f20ba418482f904f62a2c1a68a72861316d417082212452002421686f100a6231c415870d197a094c2e1827127020e9c7e242f98b6a48a400483270b9e03e421686f10e1a32f42e182711b36297c54491fd14da09ee2da842d084a1bc474692290e8e002402988c70e1a23148b8882b0b9e246465e82530b8609ec4c9827106424e046cd83a714be3d2458542e98012173c07c8a8685c310a40048053118e207c0e8d27f1fa5014e02985cf0e2e0b8437d955503a10b862e7928311da014a158c73507c60f6c15881a922890b76030833b022a07c4a38927f15ae0cd4360805324fe2f6c93f82371665069e0d386bb0d8e498a166c6f1231d0b262958c94804300842ff42bd804248ca15cc02124d50abe010877c85570084855429f80421eba09bc021026d029625e875f014904ce4368132853b345c12b428f82621ad425884811269071673f873b2375070e0e181c51be5087602b8e7483e74314030409d813a20a475841dd8d9a35ea0c9cecb0572) (q (ReplayFast.packedGroup 6 0xa421482d902e6029c61f8083005200ac27385cf014e2f0c05588791811020e0538aa5014e00a4015805311a2211c46387d90e16139c2e786e70a9a00241e480ad03b21cf41f18cc301560c1c37d834d18122664110868901060b6a1e4c173014e30fa16cc1730e1e0354034420582d20812169c64119cd08161ce820526c5056e34182d302b60b621e3c47d010d0d961b283c886e31a248ea8492814f029c00442e1a9da380a109c775071106261d083c6830f2d4c0c0c2210139059e1a5823c81071cd40418181030d02ae1f681c7193e330c0ab821319de10f438085b3242a102466e872d09ba02ac552818919f218e431185f12a5a1a2c0b386491b46433429e914e831333bc062818906e204c40b38c1f20aa45747bb883a84271024396821305c10dc60e693971cb50b8667c8053118a45c44638cdd17861bb4661832b06e213741b280ab154a10ac9b08b4905c20f2c479440982ae330c2048cef087a0e6c3448dc1077a485431c86230262059c8af44098aca0ff626e842307f70df445a41c787da10a40ab81c707fa32942d990c5195a00a46b683fa87fb1a1c1cd830f1b8232b20e3c3ed08520ff43438565065610240e38fb10b6a0c2431b813d191d071e0c481311ada1c1c195836d22d6071c8944409873632b401483ff8eea50ba1fec15708520314656830f02e632946b685b307f717c464643f187363c945ce42338d0e0e6c195823287db33cc2148ca6846708cc1408fb528e632da194c56506560ca47d842ed8aca0fb433b83f105da084c65342ed8aca0fb433b839b0cea0fc46e08ce5018a0bb42e4832b0e1a139c0ab852517960fcc55583d51b710fce39a867504a2046c27b81af844206ba1f8c5c90aca0fb488c81d7014f014c46385cf014e01121f6c005240e2dec0498f1e87d31a241b943e789f62c12136c2e505de09b21f0c5fb0c0a0d021efcb6d165624c459943d99656046c5a84073a4fe47341108072815302a420f43d7815230c2086c0a902190f5605494a487a302a430843c981523efa126c0a90499071e05481c6878f02a49a743c3815242721e0c0a91f3d0ef60549348877702a42b943b781520fea1d9c0a90d5d0ebe05483e684ef02a413b424b8152092a1d5c0a915650176054805c875302a474a439781523b121c7c0a925a50e36054920a871302a44a34195815206521c3c0a907d10e0e0549394870302a43f8437f815239121bec0a90f090dee054942686f302a41fe43738152471a1b5c0a9241d0d96054948486b702a49684359815247221a5c0a9236d0d160548744868302a4372433186964f12189cb8116b62d8c2aa9168861b1dec2568fae85ff325c45442e19812141c3a742c981521dcc4a342c58e0e1c92157c63d2a650416082815e85133bcc02241b1a506234442388c522e2231c4158f7f1b36252caea92a100de06c417580e10952111213ac39d03ca369204ec09d06f908ae05485f8842b1c2c1f641fba2f24202057c5311e261714018801f0d021dac05781bd1ebe451c14480ce81bb037418941c183ae07ec02241bf88ae055a0dac2650089069e135804481534cbc05486f10dde355468e40a981521cfc51e877a8153055c37886ef0152069c6a284630c8635320d3c0a902ae1bc4377845708ba190c6a740a982ae1d0439c86ef0de61cfc997848d036a069c6a68d4308b6354429b858f0b3a15dc0a58d531a664c8c05441b59a4e349422e8d0c834f1bc43778d5483470c9c2e5416799e61a3467d416584fe363496f41358a6601da04ec115013904160478095240e0cac78f944518aa059453a40d5885200a2019c3a306f100a606a8053118e207c4368033020a00a471c8bca805300440148053118e018482d4105802204d401480d500c2041439681a71a3e2f2a082c011026a00a42e480d500a60d044634033802204d401485c901aa014c463806106821cb40d38afb179500a606a85cf042a041401482c9001100a638781d701aa014c4688847002205cc3858c29020a32540ec83dd07c60b8c18383a7119a226c463881f118a173c0149365194e00cc65289fd13ee16cc1868fd90df2059c5f9927f04560eac5e7822304b217cc2fa868f08220aba0b3c6f106560e6c6bb90cd037e0d9c0b6814113da068a082c13500122a5c008813501aa014c463881f0b9e00a403086e7005606d46c28115020a0cc40e088a8820b05cc3858011026a035418d802b0de2173c01483cb06560b141a28e730ec609d434e8fa701723a8418182ff020a47a429d8109028a3e8c37282e1039617740248166868b0354162832b07961c2c378873d1ef63dcc15f8f4906ce0424170820f1d290b860b980d5063600ac5858044836b04d43858053118a231c01481b507960cac16290cd1a2a0a040b6842d039506d640f82e104420c442d68a87155206d454f42e1a4fe2a1a164c02b01f1035606a813500a6231c40f80290e1641bc110800924fe0cec482922d07061d544c1418d8cfe16dc387906f0c820b82014c0d700520d145a28053118e004403086e7031a2d1402988c70b9e0b247008ca685932d1402988c710da225c2e7801100520b2409a806123a603e47568a9c868b04d4008870f0592018436e41a78e621cb40d38bca8683018438786e7115219dc50c81d686631cbc363872d13c623d419b42158022) (ReplayFast.packedGroup 6 0xac010800512be1c342e780d7014e1c3c321827703f207a41f483a31d3a07d44da823c80ff035c0538ffd0a2e002c002895f0e1a035c387864304ee07e4789406f873601b414283968057002c4af85bd0e1a0d0406b870f000a00ac016c277005a3c4202ac643046100b632181f880571c3401583a306b6001423d8371143a0752015c0a71d8100862de80810172032413f91f08017030c005400fa04a2a5a005c0ad01ae002c007947329b20ee4056804506d2004c1ae802b00420acc20181431eb1008638782d28017002c01580208017014c463800b00c2020c60886e705fe02b42168009103e2fcc4fe927f0442035c007802d0159008602280ad001e014c46380210012173c07c881f0d0a2a1c93f8db5044229ec1cf842d20fa035c016c3110b720da409c81c88043003c041800b015a011406b8c490e32304402988c522e2231c40f80610dce002409988a90cf20c4c581400f8e1e020c00580ad0eea0084343802d001e014c46386e711520dec608402d804202b401684290e320154614402d804202b438c8083015a1c3c0eb805311a2211c463882b103e01540aa802d11c610a4657402d810602b40058021005a05e202ac083015a002c010802d0e1e075c2738055010a23dc7418c00805b0e6c016405597e22aba016c70f07fd0086387800b008a008401681d71cc6030c02a8c9722ea01bc13d8245066629ea037c05311a2211c2e78f8100de366c3258b78805b173c01085fd0016030c03040218016014c463881f010602b402286e71f42022c454800f88520182005c0ad085a00b4010800b015a020c2e7870f01ae19040a5814500fe01eca7b950529de003c4bf414b804202b4342870f01ae19041088fa50059051638780450b9e020c056800b0042035c02988cd03ae190421288d1108e1ffc463881f10161a1490a85830262055c01681711f4215dc6e580370442083419a86c707820c6c0ba83ef221242bc13791150bde018c5bb82b1188900b605684290106002c0108fa1008a1b9c0168053118e207c454808b8d8e1cb45be8f9513a500b619f87331f422abc9218cae8043002c05680830e3210a4015870f195e2abc8ba81d68017022c05685770106173c387802108521a140058425085a00ac06b8131089e190401685e504221b7c36c9049039604e47be815d028a052c8b6415d8b9e35ac07c8d6c804302b418f808b004202b42bb80830b9e484c01580d70262113c0618441028a35ac6b680f9001504ce5bc8db5181d022e05680190042022c00481330e6a057404288f71ab22fea042c5cf2506231c415881f21320c9c5558085151d057605680090042173c94188d1108e231c415881f02aa05740bc80ac826702b400480210116173c94188d1108e231c415881f026605540ae817988522fca0aec42911c630a20aac429152d04ce37b872b0b9e0fbc94188c710561b9c9218aab151e2a1c6cb8f7f00de366c275865106e9022e05680210b9e4a0c4629171118e229439580a7061e071c045924315560554554408b815a029c0e3800900421cd418c9155153d008605681710e32002e056870f00421a1406185cf2506231443b8083008a035c32081310bca084436f86d92092372c7d2813903920da418d800902f20e9c1b382bf07a202e4045800b001e35b43a48342804302b434285770186173c94188c510ee231c40f8083008a1c3c110802b01ae4854320813102ba11040a28d6d1ad60cd4366802102f21d241a18a8f046e04ca0bcc179151d00862bb804503fa0da401041798b9e4a0c4688847172e29ea0a2cb8922da45048af8f75094a05141058fd482bb020c05680d7026208842bb80c30b9e08141e081f1063605745c488df222a457c83081ab094a0b8c070805b0579057605680d70b9e4a0c463881f0dee1cac6b582dd187609ec1f74021a50623343ff92671c4e449c8a09047094e09b42418020818710a4056c0a7069a2a940fd80ad01060114053823900a6231c40f815d04be030c5b88179178d030e2a6873508b2154426e854708ee11b402988c7103e0b64061817989ba151c113833b02fa05e42438e8485b3540426e80a716d62d7c78283fb16d1097e04180ad0b9e097c02988c9014e3b5c37383b51159097e7b185fc82bb07ec21181fb09ba02b401585cf0e1e097c03e88b50a620df431f815d00d1097e0568083014e3b5c66e802b0b9e3d8c59141fb869a00ac053825e815b0f240538cf3069a02b40fd80a7081202ac0538aa50a9e46c20fdc0a718120d3405682d9014e173c94188c7103e1c3c55281d7082242648e68773193e04540fd42d98b9e4a0c1cf82d90823029c3878aa503ae46e461f43eda3722fb2056c34d015a029c3878aa507da1e040eb43ed815a0d340538aa50a9a020c2e7928311a2211c4678891118e1c3c37380ab18122474a75802b1986307c61f858704f2130432481570c860da46d891b5225d0d361a68c4907da0f242e780a70012302494188c7081720ac40f807287db01141a683c90816173c94188c7103e029c12283ec8817173c94188c7103e029c16484f307db0b645e18db516d90f2604180a719f50d36387806900a6234442388c71056207c0538bc3187e01cc16c832b21de05a41d38dc51bf10b660538c08810b021464440ad814e3372041c0d50106029c0088cdc8107))) (q (ReplayFast.packedGroup 6 0x51bc38686e91892032c1938021034500ae50f800900d2188c0c080cb07360bcc1768249060e00aa179c6230e1a01a40c080cb06560bfc030808328de0bcc08d824902a90bfe39681450b7a01ba124c0690492084a0c0c06900c2020ca3786230e1a1cbc193815d0042270c5a9818102a90086344823f0c4206b401089671dea045411181e328e10926034806128de188c12480cb02ba1a2404e822116a60b2e0d6847b12b509261d18f8482b70fa431182110012001c0fd85af00a60c8c0eb400785fe001c16f8222812f025c0ad4007822a40ec12483a103ee1dcc00383eb2311001e206834501d20b2c00342ff822a217a178c5b1040a43d2087c5410a8e043c8f0426395362a0c5508aa704c62a32170c009045a075a154c2e105520842170c62102690aa6154804485bb06fc89a42d988f6430c2a3854100624782169c55504ee417215ec47b0a89055e2358156857311540ab42b7898a055a158c4c302ad018e031815680cb01940ab42ad88ba055a154c62d02ad0a6e319815684f711840ab4279887a055a13bc51f02ad09be00f8c84816309940584233861208ca136c6810551081e28c820683d7139c0f54237882e0f9a03ac07d00e902a616580a8821b0cbc08642078a963c9a0f5c02707820182013c1eb004e09b4a8083fc840314c4789402784da004411b802703d6055c100821104da05d421e84dd242a081c3408e3b288211ec2c790d4840f06f40988206846f10a40f5402783d610a4136801102ae08440139215037a04c4103843d02e9009e0f59501004d08060f5826d040248540ab839b046e08440ba843d18c606f40988429040f18e4311915e8403032c136801101b6081c0a281eb04da1a24100801104221cd4137846d006a3c8a137c1eb230609b2103c1eb04da14c471d41eb8106153c0aa40b1807e07ac14d8207016109b60aa854d01d9052e0a581d90209099e8a485051f7905f64b88144828f2edc513892d028d04ce81f8721209d030e11f80c3028a0024099817c84bf2eec6008bb716a5029e1a58d60810b021413980a684bb181c63f41838b92060ca3742378d120ef2099c7d5026500260048cf881fb002407e40978012025a01ac009006903ae00480ea844700244004211801233fa106c0091719082e0048e42840b00245b041fd801229fa0fdc009210507c600489dc83d3002460b41d5801234420e5c00911cd071e00489bc837b00242ad41b3801234220d8c0091f3906b60049118831b00248d9417d801226920bcc009142d05de0048a5482eb00246694173801232ea0b3c00917b905960048c3882bb0024625415b8012299a0aac0091559052e0048a7c828b0024682413380122562093c00916c904160048b3a81f300245c140ed801233a206fc009189d036e0048d0a81af002466b40d5801233b2065c0091825030e00489be815b00245ea40a780122b62045c00916b902160048ac08107002465640198012006488c40818012079c7c38cf880ff4254067407180120972029c00916fd00ae0048cad189633a40eb817707e62ab2014c38b1bb9002e19583408013002c004871900a5002e03f80a700e2014c00483a3005200ac387862319f630240eb8c3f17720eb44a589e9118d0026004802900e200ac005861320dd0026041800880531c3c0b9802904ce014c005817301aa02042e28d611d39020602983a300161a0c0408125012a05941e38fba8103002c029802902e60354015870f0c821c2c34192d9008a049c04084dd02cd02061d1868302b632dc49482b701d901c6005805300e205cc015870f1caa01a40c6916480e3014c1ce802b001601c431380810d060a140828f250f0e333c02881b2810301c4005808d055901c6029839d0056002c387867f0b6e2224212818d0c8248ec88b813d060a2cf2029c02b0e1e19040058053085200a43bc8221008a055c31a8009010200ac5dc88c7103e318c0e84053801601c40148053014e05cc04281ad119e224466e8aa5187e279c82e4085810201c400580290ed605cc17081bd1e4101c6038807f814e00ac38781570c7e485403f8cc3014e10f4677407f8b9e0da489340718012029c2e7807100fe02145538ca317d203e203fc053118e21b400480a700fe022c541902317f1022e029807f118e207c00480a7239a426491380c3151901c602988cf1122173c053802b21be020414c800b0c8a1c3c0458c0b015a035c61e8a8d139a30b4065815711b630cca9680710a9a155413c88990cfa513478e82f10571035e02980a70012030c8dc8c08819700ac38781570c7e485429180de8187014c463881f0b9e002404082990016191402280a7122e2a0c93f8223036102b6273802b014e1c3c6788aa71882331421181570c7e113c291843d224e455c0a68ce103b2414a045c0a719f602160058081240e0e9c1cd828500a6234442380a70d0649543458ba71e120c1c1ed8c3e81030024040808380a6231c40f800b008a029c387806916da02346da8c088103002c2db802b01aa032a016cb750616310a015c02d002200ac37185cf01ae002c2de80a7190e33ea03fc0a7194630a45d183ed152900b6005800500561b8c06d80d700161c3c02a402b801600143868277005616f406b870f00d2190c04681f91e8500ae00585bd0e1a0d0406b870f12be0014016807f0016) (q (ReplayFast.packedGroup 6 0x954300825300060a447b18193009a43140308b5116da01245b1404d8e56274c69a8ac31dad01267e886c8807743142458c51091a120457784c10a1a01841b6870712b6469c10e913f01ea3d8c28b803b18fe47a456a809b11b2064c43982f88077469c28b913f0a1a018430082bf1d4e064c0ef825f0aa22cc441a402986da43143839533227e04d44f9873b0076389c0269127009206fc628848d005231c487d805121223d1c91485df051e015c08c8a13020d015e02e921b0219014676d80511c4d00a61b6803b1c4e01348938049091a3b6c09a953300523d1c848833121f6014613282a31f7100a60fc89f3218a1cec6288707237616d409e8d732b1a48a41d48e1304aa00a2026c9f30e760db403b8135227e54cc8628707236a0c349b68413242a0304026403b93e61cec1b68077026a44fca998707047e00ec024805700a2387202bc23f13e61cec1b68077026a44fca99870705764484028d36d0826113c8da804d89762e94249804b25e6332c8df8ecf1a4216d41a08111232e4acc8e58e12807727cc39d90c5026a01841b6913f2a662bbc307804d061a34f469f8e1d224a12342408ed1223e00ec2508051019a12c489493c521e609ac1728057118203740db81ab054e4b6a02bc26b05ca155a028ca1d034e43ca026d0c506da44fc577860f047e01dc1568e25091a12046b28e1f009a0144663850b106e3664430813f02861eac6be83f71b7d01462f485ed1c52000418186b4809b120470f8e25227e1c1c79f85e7081e129402d843315de186c30a824304aa12c402b927d1cd6134c70586451b7e034423881ab10ba216c14f925105c6091c20c8e1a8093012415682b91c41012616e8e26805327cc39d95330e7a425c03b836d227e4314577833124fa1094246848105ae01b4a188ece80430e6c31380c5011a0124026802912020082014c0c50736189c014404d818a0e6c313804d005346a4014404d80920ca4a3982811ac10126062808d28e609f414083b90736189c8c6836929b201241ae802900a235842138d8e80930da406283b928e609f4046918d037a04c414c808f0736189ca6c835d000204e401482b30b163d4c04480968043005c38694730566088403f828107720cac0d98027073628c41b483610272012411a8009035a008403340499b1e138c1eb4029802e00a40b58e988053005c1cd8029062a09f49a040298656005c06d808d00520024343839b084a176402483af15be55f4140812280930e6c16d8099012605b427280cf08e6151a014c07f004e1cac0eb81450cee011414d83e4802f00a419594450092057c00b8103009a01ba00bc02900922dec142839b1e4a057c903832b288a1a0c00b8109068e36a43c6853f014d0426014804916f60a141cd8f2502124a540a74109805201240af832b288a0424028806e8093012c014804906565114142839b1e4a1a0c152806f022204241b281c9199d01be1959445050a0e6c7928683054a29d41738ccf0a7e0d92024c0290656511434182a502da0cac1429207068e1a0c0378a7500920fc2014c017035a06cc00486e900fe009c45681d701e23b2200bc1d7085200a400b4123885a05b401b402981b6057403f81fd02aa020c1cd8687004e0e9c09183db060e05d41d384d70dfe074c27a825110d608848b8934105b6208401484870af1048e420881f10da281204ec27b1c39026e597821b0529021e0bb8299011e032c0eb83a3077a03b4038827f02ea021c1ac809d0106443c08a809b033d021e0b180cf0ae211f479f8086813b048c038828302ba075c14c808f0196027438c842b0479048e0ae8299011e032c0eb81770306027438c842b074e0884107800908460bec09186231ef23b3a0b0c0950cfe008a089c223062d025604a811300fe0fe2089c0bd0782025205ec73b00fe1a04040402382d240a408980b3017a02fc060802307822822089c39d068a0794105816103ba11fc08986e309ca0e441ca803705fa3842089c39d08fe07742a185990412044c01b416183ca082c1ce834500fe058445b85470b321b8c0ce8391072a473c1bb80e9102a01fc15f83c1205201fc0ff81bd03aa01646e8908682c30794105839d068a01fc0fa854302c216641048229072a11dc7334229873a478c23b8e5d1cc907d60f2820b00fe0e7437183951e760a1c0fa84870339082e1ce902900fe159c2a188b70dc611b423e84b3096e0e440a280711e760e9c1d582111e46036a0f2c39d068a40a403f82450416079423e88b70a8e12f48a1420b873a45341ca83930dc24aa20f2c07f048a11fc1ce81dd03ca08243fb8e67006e0e545de80b706ed07963ba80e583ca0a2a04ac07f00d1023e029807f873a3e140b480e5073a537c07282c900460e7404a808f0452159c105856b00fd082e07282c900460254114808f041508a65de854309c60a82105c0e50ace0ddc10540e5873a05a4344809b07661dd4200914b01c9082e0b493a881cb026c13a81691bf203943ad8b1d019e11cc45b41ff873a05a4371839507220bf412282bf0022159c359822883471d1c06580350307057442181d68057367c0654021810651bc00480ed030605d4010822300f10086004818300560da4030946f0c461c3401081ff03f606065a980ca8043188c0158175018e036c37f820b0106135c0048a1f00c2) (ReplayFast.packedGroup 6 0xe0118035000600cc02a400380063fe40084003812a00140b383270042037c61780030012059446d85550082041433d822f066a208c40e883d10ee53542eb4041800a008410940038042000c0118041000a084a020c0110006262c0114035812a032a012c011064e3fc47d94019804203e4004822f0159000e0118d55003200d401280050042005c0088027001201540eb83270c7205f426e85bd000611ec37a810f068100d600c8021000a00d2012c0050042005c01280ca8033008400c4025808200941d680558042036a012c021004e001400b805d04220164012843303f200440108009000a080490292a502f9009602e82110866009c0028021002e009402c81f9038e004488e80552096076410080eb00fe05ca02cc0050042005c4af80c280ab00440a681411e26099c0bc40258042001400b81f903ae07a4344800900223fa408b8677028a257c100877480430094108805d004a004431c86230046485489380211ef23822010c175004200240eb80250c72188c90a912700d201540a287d500b101a600280ed039609dc829814d22ad01560bb80af0021008601080ca804b1c24012802300d201540a240698c8a004401084dd014e0f0a012c00500d21a241658024808300140ae40258012008401381d701e20602010c021004e002401281451aaa25c2012c023079a00946b0402380d200160088005077601040a281b10e5a10a4004802303ce009c17840238046001438480410eda0eec8768145047207046aa864320ee02140208145000a0eec0e080091aaa008c384876d21da08e43219077041a1f540654041800a0eec01182310082190a002c005002201dc125848b0b5501de00880fb000901ce00a810a800b004421486431aaa00141b480fc800b075c0088023273e01cc002807080e7009c6aa8009028a1d4c022407189ba11ec78792a480bb09e40ba40238046014e21480108047188c01183bb0382075c10880090b5e0eec0fd85d3113e209c93f919f0195008e06d8023004e1cac0ad82110c4618ec00485af02ea03b4022855505c228ac33a921504f2426c893915b06f20054a6582608047056c10886230c76008c9cf8010804700242d781c1047207ec0eb8d370ba628ac44f8027104e017493f80ca802b0324901401182ee00440298399002a240406d401580a6008401180ed00c2020c37580150e56236443981750446243a029c1d70196020c02981550e5e005448d405381961cbc011806101061bac00a8737104e20cc029807303ad014e01180530012032c030801503ae08145a94053802a020c37580cb0046018438c872f03ae1cdc41380768047008c00881d701061a1412580cb03d6014c0ba402383ae00443b980830012008c0aa80710196092c1158681040a171c0a240718046009c0ba81d700a7135c0038c5c804700240eb8773000e0b241d0808103ee062402982050196051413983bf09da0c5a008c1d7002207f40418027002a1d42008c01502ba008c06d801103ae008406581870046036c0eb8011002a2d4c0eb817b00a5008e01181d680db11ec249402382ba1d1c01080cb006a032c421828900a5008605e80228023004403040038d0211ec2de80030ce21a2c1388fe4803300840654015803219d400a81fb0142005400c80090cee05140fd806d002a057433a801903ae020c0fd801101da05d48878115044651c420581cd03da21040438a5d07c5005600c81fb01b600840658071003207ec0ba8083001219dc0a280ed143e023c2aa847b002900860108016802b1cd400a84c123f101fe06580ed02ba068c0e5865680e300640048677028a11ec0ba86ff03f6020c33a8373011a05740d180cb075a0554038868b0e9a23a472081d680e319d43378271012d006600c8089028a19e439a8675010605d4029807101da055403f80cb031a02640ae81d70446243c0d780788133051433c802100a501fe0448071003203b403f8174811f03b403fc08300fe075a00cc089028a19e40ba805300e200640aa808d0196004406d80350dfe023c3a6864b012f044c0eb408f82ba23a4478881f1056211c47181d6811b005c3b5822a8113020c0ba80890b6e4dec39a8675002211ec06d890d0ce2074c212842d0dfe1a2c13895c510d645c4932874b0aa20af42a0815909ca00dc14680cb281e075a044c175010616dc9bd87350cea03b450f847b121a19c43458271084a10b4ae2820710d6036c932895b03ae0844380827921fe154415e854102b21394a078037051a032a040c3b7010101fe0fe910e80ef0d24029406f8ae21502036ce55019501760b0807f0489015e05d80b901660e8407283ce80a335d46e383f51b8501363bf8689068a425c38e84dd06fa3c4a024d2ed00270134382864d003a0174393851700ae0e8c1cf8f47149e012402590c500c2014430f86e121b2004c1af8af527c60e9c1688d4b060e2a3c1ed884110da003a033c8dd029d015e344805680bb1a2439e805784de0122028ca3f0d1209547a380512a660b1439e8b9c80a3007451f8f4717ce293c03086890c9a1884024804b0fda0b4418388dd252e05bc6a5814f06aa23ec1318971155501368da844b08260dc2024c431082e1c1c32685bf06fe20e400e8beb1e8e2f9c9d784170a8d00ee014803b091a1204862836d0c4203d4834804518fe)))) (q (q (ReplayFast.packedGroup 6 0x9e8988e2105d244842028003004e46bc8988e2105d244843038001058644dc0ed85e7125e4bcc846817f009655ec76a92370f2a248a013d215226244841748e20804b12440ca40218a66000a007c27919a9002602280030012431464a4009800e000c1b68c8d1852076400487071752003c6578769227e00842a887650ec228b473983a717e60c9c49f878f02b208b415e8c9f0a8a18dc3564021800e000c31087691752323413b8c2903b20024383905d111a223c44a881f10f6228442392a307ba0f8c5a883a70ec60094903869f0041009600186211752329c3a98c9f015618dc010c1d122d6329412c82c6801f001c001836d04ee30a40ec87070e8e1bfc16986570aaa51a4447888b112a2fcc1d3887b22e2211c19587b10c3a22c4951868b16a2396401483e11ad900260f98002800f000c1b780450006003c0038055004a480428b8021018a54cc310804100a6002415b82b10056011c8e6833717e6303460a86c1004d011e001800700aa480428b802110462074412889b22e221dc439890f194a45ac6578bf30e021554458874f0a1e0b1c28a82ef076203fc155402b8006003c020802105be0184900851700d220944398c8d00ba13c2004c003018a0164a998707001e0024003802b2402145c0108047027e072416640698006003c01280c5239a2fea02ec003004a480428b86cd1fe5014e00180c500420b7c03092010a2e3254029819a8083000c062802105be018401592010a2e010464a80d91531010600180c500562a7c010802b004a2a1c8878a96801f000c004800f073e1dc42ec400f8012003c001802105be001c01580252402145c0628041023601740378aa31552074437f84d704f2155493b881c8083000c01082df192a0184003802b004a017448281d122d62d4c40e8c9710ee16dc0378003000e00ac90085170082155428784d505b1003e0128021044e0f640158a7a801301a4003c003005600940108dcd2a6a1884022800705be018464a8aa302523372003c003000e54d43108dcd001e00842bb8061008a00940048121198500260018025221e01e40628008801f000c010857700c2001c02295350c42373402a8025195e327c5888070800f000ca9a86211b9a0084003806100560094022806f0e56003c64f8e9b00e31d4c5a881e1194d003e001872b00ba0084022800700c2009490085170236135c552822d1d3629ec103800f0f9a1a2c43a8aab104e44140e8406f80aa00ac0128021195e046c557405d8042009454f811b1919016602c805d00de000c900859d0d0a03bc26980cd028637341c38f6480df000c010803b00d30abc001405d80060b7c001848b18a212042468aef00aa00ac38395330efe01bc50e840300ba37342ed922908920d041208069022205ba02ec4030056008400e864d02de477402e406f800600ac3bf95330e0e1204246848b15de033425784b1131a4f6483480698056008402e85e30bb6064c1668d4b14f501760158021003a193452791f51a96064c53d405580060164010913f004a01545a88069214245ac02e804480d3000c0108055004a08545f9872f00b22d4489f8621218a01846e68e9b193d0156001802500aa44fc3108021218a018410a92010a2e046c35f80690d961b34192832709e21ea405188710d16090c19c889b0be63032034c003004a015490085171fe501663bf800280af176c1664055800644fc31080210056009402a8057154a37348508aa9008a09e402c8a7b00bb089c07a908a80b3000c0158921031d015e0018021152e24848628061004a480428b95c510e220f49c5818f14f501560158a9e80a7209443984f109ae32e2021c0031f9a3ae426a806e80831bf437f8cc6805707bc01540358aaa338a019ce251bae36fc6ea8d650356010a015c0030ee20e84203840d05ee00ac72982df0526482497d831d25c2537402b811f285e08e4a9982d50c7a15d42e18f90804b000c0128e530742480428b80210ee20dbc16f80611776031c5e980d3176648ac5ac402b80061dc41c44025804a00ac5e18561000500ae0108ba90056000c900851717662a045e4870104f253d42a88c228057000c01582df177500ae0128bd31766000c2a592010a2e1bfc103855521fe00ac13c8bc080571a2c9168d6a804b000c1b7802505be008403092010a2e2ecc5d484d709de1f344388bcb107a01144ef81e11655009e2aa8279184500960018621037654d45e440239afa06fc7a74021a3fe000a00cc1bf1bad005e2a980028023386c844826521e10026022822d18110016862800380a600240088021000a009400b84dd0046000c33a81f108f64a942a380b7002a01d45074009800600140088021004a005c0eb8023004e002401580d701aa03e400c80eb04ee2b7476481b3111e1624952402b800600140108025002e075c011802700121ba4395802b006600d456e808a806b09dc90c40338012000c013802300420014012801703ae1cac0158add029500ae56e8126804b000c01081e90022008c0138009004a00cc0fd82f1028900960118021000a036c03f81748047008c010801103ae00ac0028003002e07a401384dd254a06b401280ca8057000c00280210046005c00880350876009c0eb84dd28ae151c08a847b035a00aa01ac5310021000e00181d680674a9403884bd04d9) (q (ReplayFast.packedGroup 6 0x46006802900aa00440c8849106890046004800d005201bc01081a128e21d0c00184930ef6009c29e80330045003e1c1804b00650026020800923220164577860f008a003411286b50052033493384c10c42008403080810a2e31fc09594d904ae0f44930925b025a080c26a8b411ada0bac240848d09de064c438886d10ae22340ab85870b1a019403181ab088a48fc3298ed2801348540068009028604e409780270052010401080610102145c933805101c6003c0608495009e12f425a863d0bb6243406d8425085a48a401b83410406135429d804518fe04ac1aa94d9168235b408e8011182202bc02b8eb900760a647d04057801a145c096812b00220bac6b681a9088a192c75c404f801a002409f80270046050c027800f01760034004813f004e008c0a1802900aa17840198487097e15141a2813103220b041e2400f801a0204007832b001204ec2ba813f004e008c0a181390052015402080210766106c019807b090e012c12685b906f60d142e4806b141e11248568545070a015c02dc1bf2116439405890f280af37545a08e28801f002409d8575001a04fc01380230286003c027c033090e012c10b8540806700a40138051006606fc7128dd526463592019d1251da215fc991400f80520104004813b0aea106c09c8425085a176c007803306a2026410f8ac9006d00ce006842d01023d2464c832d24522fac03e8548801f003401485db0082009c004813b0aea10b4212841b0286014409f802302720154007805f053a093caa6834501fa021c9f180931d2e0694019805d037e15fc8924009801a00a420d800900aa0084040805b029e015c1a28197001a00a420d80810042002402d814f00ae2b240b8804f004e485402881c90082124c20a8ccb06c60d8404780e926ce017c01981bf225244942bf8b4080b7007c038805b00d101c6371808107a2016e05f92290c79007e040836306c20c0406140098392003401480550082008403080810a2e0cac04d836306c21354a6c8f35074e193400f80311f0e08cc0048a4f00d613bc0a78875039a039c423819307ba016a034c081001a050c082405d82a22d0476e40598c7a00a201dc6ff09ae1554acc403580420032016c63d012900ae042800c802b00b4022400d8196003406d80cd004e00549b680fe801b00ac006809d004d00360069191006a10a4154863d224e0ba47134035820200ec646402b801a02b403f80d50116017439d873d008a01640138aef061a183c015803480b301fc02e873d0116035407f802b04b900d624682db006a3874026c18521e500d61748e251c161404072402b809a08e2006c00d01aa00ac01a8044809b01347a340359eb228dc5d7402b81b603340138015820e497a006c0ad001a44e405b8015021201dc89e8045005643a401a805900e644b403886531a0d00d6056800d227202dc00a8077021244f4022802b21d243e4034830b00e644b401a865316f2020402e903329963d62039c0ad016e12d40398c8a80e319bc339873b0db20172034c0ad001a44e405b801500ee042489e804500e21a3403a847b006b1a04337802ba9b23d62006c0ad001a331c01a8d00801f04c40158d62801b01a489d800f008a02b400680b31eb1003605694d9059e0c0c0408219001a1cec02e400f8aa202b489e9215224637640078eeb0d1a3cd41aa821901023edc02e850b0e76017c666400f815a003a034c62100d1042600a945c813b041c90a809d2245041e1fa81bf1c4504161b1835d0656030a081c539092504060e98277192901a6040806881ff09ec1fa8e1c81fb1c6404880fb80d603ca028c62100a209ec0df806681f301ac04f4057a356015c582403b9fa232e2001c03b00050136026800280cf04cc001405180a2000a003c00700cd00a601480028027004c00140498092000a07ac007028d03c60038100805b001c01640ef800e24e2076c1c3000503ae703800281d3001c8cb40e5800e49b206fc0071b010376003933481b7001c6d440d9a492000a06bd103000503560ed800281a3493400140cd800e31c2065ce330005032673f8002818f001c7bb40c5800e3a82061c00718cd02f66348002817327c400140b3800e4602057c0071a5902b68d38002815728b400140a79f92000a051cfcd00050286753800281372d540014099800e50c204bcdf30005025689f8002811f001c902408d91f6000a045d1af0005022600388dc810f001c1d240858a6a000a041c76900050206383800280ff1c140014079800e30a203bc007064101d60038c4680e3001c621406f8c6e000a035c007063501a6394800280bb1c9c001405b800e2ce202cc0071899015638e800280a70db4001400980122a5a015c21900bd009e001802b004e14cc0208047800600a431b8f468083000c0358028807f142c09b402b808a05fc0008003000e00ac0e2804721ee36a4226912100b6010445e9137094e0c6c3439297211a0bd4a6c88091c424a545ce825721ce0fc476a803f20820e8c01882eb02de24ec8034047808a42341328e208083000c0158045038a05fc00094d908f64e32015c045000e42340158e2104ca28ea015d08d005643dc0da8e208057001c0158ed501d201140bf9291000100ae0018299211a009c2998e21118209a40bf913500021c7431e86010d120dec1a282b50091) (ReplayFast.packedGroup 5 0x15c4004809520320282005c035003a1934004800500c2020c040800d0a2e03b400580a3014e15c42a083cb014203ac371821702de1aa492c83d500960e2497d8f6303262cc400f8043193d007e004800500c202543108b72801700240768035003a020c005801f1ce605ba00fc009001600d4076864d000a020c1d98389003e150436f80032186035a00fc00901da006c00580ab019e02440418389090212141a2818b01f5002e29d800901da00d400e80950016007c00185fb23d205ba00fc02d0011002e01a800901da007404a80810016478431e80038012020c01a83890036268c001806b019e078c04880f28037003400d802f003e0084218401f800a220a008c009012a48740e4400980560022007c03101020e0479a810c80130114004800d00520084008800f0286037c0a480c7018a022499e802700d218043038047004604ac62980f724c200ec7058e251c3a1b44172803e801f0024006802900de008428b800f1b7e00043038067037e3d1c013901d019a099481a400f80120034014806f0042007c007804d003e003c004800d005201bc0108039004a036c9b640398102007c0078cb100120034014806f00aa00840088a4f029e35f47a3813b18fe036c03580a90aea00ca007c009001a00a40378021002202043038039008e375c00e80f1149e1a240a78d7d06a6003c1f08539049900e601480090c0238a43038e1d094e499c129806f019a2bbc3078e0b1c4a038417281ab053e1e8c01e8dd7047608e411e8d65053200e491f403d8b4212346b2401f80120034014806f0042004400f91ab0885007e0068029001201bc00086070042053c00f8023004e3d1c066803c80030034010800104b601040268027037e4db4027c00d00423d1c845404d819a0092020c0db004b3d1c63f401f801a002401480210c0e009406d801f004e011c01dc1bf0099007e004800d005201bc02a8021002227ac00f40258012003401483530c0e04ec0378055004200442ba800f003f04ec00184810456343a007c00d00420204007401180120204006802100520154037801f0022047c09280250886193411b92f3005e16fc1bf8389037203bc1c740258102003400f8011027e0d841929199016a026c01480090172180408a802100de143402a80610a2e110c0a983891ec630441ab8e471f66210403c8b51175a2b1c7c08b84803f0024006802900de015431080210102050c0f6801f017202d4822860104aa026c03b8f47071200941c68193292e3d8c1ef8044803f00340a18009005201bc02a8389076608e4035801f069e027a008c009001a00a403780110332415c24382170a8d))) (q (ReplayFast.packedGroup 4 0x5c9dc82d103261a741e58355010e001c2a88e49029e04540058bbb164a034c62d400b801a002404a801b00023b3404180c9000603442ed94d9004e12049dc848d0bc6001400b82d10326093c040869d079600145b18b5b16a2443c5994007814212c406b40038006002404a801b0002020c06485db001e178c914842d084a00dc4ba80f8800700240418001012a176c00d85e1000a020400185630142001c00b80dd2452040c1a040078012025419e80008007002404a80010bc6020c064809f01b622f2000c01b0012001404187470102003401a864d0016007c001813f000e00b44d1801123d2004c0e7801701ba352c0138019012e02349c3869f00460a5c0228001204236bc3e38dfe8033002400d80050026005c0138035010600b44d180dd00d6007c04081cf0c9a000c00891e9001a04fc1a8835b238a3644011829700921d7c0194013806a19340018011000e027a008c009012a0b3c1aa808c800f02040058035003a193400d83a91d22273a001c0350c9a002404a8003011a0b3c1ae40038006002401a864d012a028416786b70016150a001c01f001a4db401a8009000a0f2c1e983a700223d1c016864d0a1a020c04080a5071e08dc10b85390006012c05e8007029e0a5c00991a503263d8c0138b3101ea0064027401f8012) (q (ReplayFast.packedGroup 2 0x364006822b02de002a006c06d0926040c05180d68017121c0498f6b0a89001e00280090106000406480950006536490a85e30b9201ac02d8009000201ac04180c9242a3874705801504f20392002c009012a00042f08083001a006c76680c90006034404085db068a093ca6c85e3000a145c013848d0902) (ReplayFast.packedGroup 1 0x14c00480950036000404180c900060344127808106d60cb42ed800f0bc23a4c00284c1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40245 : (runProg 6 (evenMask 217) (s40245,get4 s40245 0) p40245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h100 h102 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7349,(R u1 Z4 1)⟩,⟨Z808,Z4584,Z808,Z808⟩,⟨Z1652,(R (R Z5569 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2646,(R Z6820 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3729,Z7517,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1054,Z1054⟩,⟨(R u102 (R u98 Z1951 98) 102),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6914,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4054,Z7712,(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5156 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R (R Z5867 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z7042,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4259 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1476,(R (R Z5311 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2467,(R Z6741 u68 68),Z2467,Z2467⟩,⟨Z3322,Z7189,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3566,Z7404,(R u65 Z23 65)⟩,⟨Z864,Z4658,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5608 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2666,(R (R Z6843 u28 28) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),Z3787,Z7561,(R u7 Z305 7)⟩,⟨Z1083,Z5036,Z1083,Z1083⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z6948,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4112 u56 56) u120 120),(R Z7749 u28 28),(R u76 Z470 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨Z3117,Z7077,Z3117,Z3117⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1542 126),(R Z5375 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R Z6761 u68 68),Z2500,Z2500⟩,⟨Z3372,Z7223,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7448 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4699 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z5642,Z1788,Z1788⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6871 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z3840,(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨Z1110,(R Z5071 u84 84),Z1110,Z1110⟩,⟨Z2030,(R Z5803 u107 107),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6980,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4155 u84 84) u107 107),(R Z7768 u28 28),(R u76 Z578 76)⟩,⟨(R u91 Z1370 91),(R Z5251 u100 100),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6550 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R u126 Z3206 126),Z7111,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4419,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1586 91),(R Z5403 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2548 121),(R Z6784 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,Z7488,(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R Z4915 u84 84),Z977,Z977⟩,⟨Z1836,(R (R Z5675 u100 100) u107 107),Z1836,Z1836⟩,⟨Z2749,(R Z6891 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z342 7),Z3878,Z7639,(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5121 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7004,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z628,(R Z4190 u90 90),Z7834,Z628⟩,⟨(R u91 Z1390 91),Z5294,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2425 u45 45),(R Z6719 u68 68),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R Z3258 u125 125),Z7156,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4492 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5523 u100 100) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u98 Z2598 98),(R Z6802 u68 68),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3458,Z7305,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R Z7359 u28 28),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z4596 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1656,(R (R Z5574 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2651,(R Z6828 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z270 u38 38),Z3757,(R Z7522 u28 28),(R Z270 u38 38)⟩,⟨Z1062,(R Z4979 u100 100),Z1062,Z1062⟩,⟨(R u102 Z1960 102),(R Z5755 u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6922 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4067,Z7716,(R u65 Z424 65)⟩,⟨Z1187,(R Z5172 u84 84),Z1187,Z1187⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R u121 Z3055 121),Z7051,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z680,(R (R Z4266 u90 90) u100 100),Z680,Z680⟩,⟨Z1485,(R Z5336 u90 90),Z1485,Z1485⟩,⟨(R Z2477 u64 64),(R Z6745 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3326,Z7198,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7416,(R u65 Z27 65)⟩,⟨Z877,Z4666,Z877,Z877⟩,⟨(R u102 (R u98 Z1755 98) 102),(R (R Z5614 u56 56) u120 120),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2674,(R (R Z6847 u28 28) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z312 7),Z3806,Z7581,(R u7 Z312 7)⟩,⟨Z1095,(R (R Z5048 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u7 Z1997 7),Z5784,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,Z6955,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z481 76),(R Z4124 u84 84),(R Z7753 u28 28),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),(R Z5201 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,Z6142,Z2256,Z2256⟩,⟨Z3121,Z7082,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z713 7),(R Z4312 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1555,Z1555⟩,⟨(R Z2504 u110 110),(R Z6766 u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3378,(R Z7238 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7454,(R u65 Z67 65)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨Z1803,Z5648,Z1803,Z1803⟩,⟨Z2722,(R Z6876 u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z330 71),Z3860,Z7613,(R u71 Z330 71)⟩,⟨Z1116,(R (R Z5081 u84 84) u90 90),Z1116,Z1116⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5809 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2945 57),Z6987,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4170 u84 84),Z7792,(R u76 Z585 76)⟩,⟨(R u91 Z1375 91),Z5270,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6638,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3231,Z7122,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),Z4442,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1591 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,(R Z6789 u68 68),Z2560,Z2560⟩,⟨Z3430,Z7278,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3696,Z7496,(R Z163 u12 12)⟩,⟨Z986,(R Z4921 u90 90),Z986,Z986⟩,⟨Z1843,(R (R Z5679 u100 100) u107 107),Z1843,Z1843⟩,⟨Z2764,Z6896,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),Z3882,(R Z7648 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,(R (R Z5850 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7018,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4215,Z7844,(R u109 Z635 109)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5298,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u109 Z2430 109),(R Z6725 u68 68),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u126 Z3291 126),Z7163,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1635,(R Z5542 u107 107),Z1635,Z1635⟩,⟨Z2619,(R Z6807 u68 68),Z2619,Z2619⟩,⟨Z3472,Z7320,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3533,Z7384,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5583,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,(R Z6833 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R Z7529 u28 28),(R u102 Z288 102)⟩,⟨Z1072,(R Z4995 u100 100),Z1072,Z1072⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5760 u107 107),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2838,Z6933,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),(R Z4086 u107 107),Z7727,(R u65 Z431 65)⟩,⟨(R Z1205 u56 56),(R Z5177 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,(R Z5958 u68 68),Z2212,Z2212⟩,⟨(R Z3092 u64 64),Z7062,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z686,(R (R Z4279 u90 90) u107 107),Z686,Z686⟩,⟨(R Z1496 u125 125),(R Z5345 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2486,(R Z6750 u68 68),Z2486,Z2486⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7427,(R u65 Z31 65)⟩,⟨Z887,Z4676,Z887,Z887⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5623 u107 107),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2681,(R Z6863 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),Z3821,Z7587,(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),Z5056,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),Z5788,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),Z6964,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4138 u84 84),(R Z7759 u28 28),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 Z1279 121),Z5231,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z6322,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3181 62),Z7090,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4399,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1569,(R (R Z5386 u90 90) u107 107),Z1569,Z1569⟩,⟨(R u57 Z2512 57),(R Z6772 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,Z7245,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3647,Z7471,(R u98 (R u65 Z71 65) 98)⟩,⟨Z956,(R (R Z4722 u56 56) u120 120),Z956,Z956⟩,⟨(R Z1817 u107 107),(R (R Z5663 u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2732,(R Z6883 u68 68),Z2732,Z2732⟩⟩,⟨⟨Z334,Z3864,Z7618,Z334⟩,⟨Z1123,(R Z5105 u84 84),Z1123,Z1123⟩,⟨(R u102 Z2071 102),(R Z5813 u107 107),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2949 121),(R Z6994 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7823,(R u76 (R Z594 u68 68) 76)⟩,⟨(R u91 Z1379 91),(R (R Z5274 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6694,Z2401,Z2401⟩,⟨(R Z3235 u64 64),(R Z7132 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z762,Z4452,Z762,Z762⟩,⟨(R u91 Z1597 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2581 u34 34),(R Z6793 u68 68),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3446,Z7288,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3712,(R Z7502 u28 28),Z194⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R Z1897 u45 45),(R Z5691 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2770 u125 125),Z6900,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z3886,(R Z7688 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,Z5856,Z2159,Z2159⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7028,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,Z4234,Z652,Z652⟩,⟨Z1447,Z5302,Z1447,Z1447⟩,⟨(R u109 Z2441 109),(R Z6729 u68 68),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R u126 Z3303 126),Z7168,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4556 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1641,Z5547,Z1641,Z1641⟩,⟨Z2634,(R Z6812 u68 68),Z2634,Z2634⟩,⟨Z3495,Z7327,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7399,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4618 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5589 u100 100) u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2662,(R Z6838 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u102 Z292 102),Z3778,Z7548,(R u102 Z292 102)⟩,⟨Z1076,(R Z5022 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),Z6939,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z447,Z4098,(R Z7736 u28 28),Z447⟩,⟨(R Z1229 u84 84),(R Z5186 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,(R Z6002 u68 68),Z2243,Z2243⟩,⟨Z3102,Z7070,Z3102,Z3102⟩⟩,⟨⟨(R Z700 u110 110),(R Z4292 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1530 126),(R (R Z5356 u90 90) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2490,(R (R Z6754 u28 28) u68 68),Z2490,Z2490⟩,⟨Z3353,Z7212,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7439,Z35⟩,⟨(R (R Z912 u84 84) u90 90),Z4686,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1770,Z5636,Z1770,Z1770⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6867 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R Z7592 u28 28),(R u71 Z321 71)⟩,⟨Z1106,(R (R Z5064 u84 84) u107 107),Z1106,Z1106⟩,⟨(R u71 Z2021 71),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2934 57),Z6968,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4144 u84 84) u100 100),(R Z7763 u28 28),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1312 u28 28),(R (R Z5244 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u109 Z2332 109),(R Z6410 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 Z3200 126),Z7100,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4408,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1580 91),(R Z5399 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2541 121),(R Z6779 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,Z7479,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z4904 u84 84),Z971,Z971⟩,⟨Z1826,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1826,Z1826⟩,⟨Z2743,Z6887,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z338 7),Z3874,Z7627,(R u7 Z338 7)⟩,⟨Z1127,(R Z5113 u84 84),Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z5838,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2955 121),(R Z6998 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4184 u84 84),Z7829,Z599⟩,⟨(R u91 Z1386 91),(R Z5281 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2409,(R Z6715 u68 68),Z2409,Z2409⟩,⟨Z3254,Z7152,Z3254,Z3254⟩⟩,⟨⟨Z774,Z4467,Z774,Z774⟩,⟨Z1614,Z5514,Z1614,Z1614⟩,⟨(R Z2586 u34 34),(R Z6797 u68 68),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3452,Z7295,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3718,(R Z7512 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z4933,Z1049,Z1049⟩,⟨(R u102 Z1903 102),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 Z2781 62),Z6910,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3939 u107 107),(R Z7693 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5152 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2164 98),(R (R Z5860 u56 56) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z3020 57),Z7032,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z659,(R (R Z4244 u56 56) u120 120),Z659,Z659⟩,⟨(R Z1470 u30 30),(R (R Z5307 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2455,(R Z6735 u68 68),Z2455,Z2455⟩,⟨Z3318,(R Z7178 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4578 u56 56) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1646,(R Z5553 u107 107),Z1646,Z1646⟩,⟨Z2642,(R Z6816 u68 68),Z2642,Z2642⟩,⟨Z3503,Z7336,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z7355 u28 28),(R u1 Z5 1)⟩,⟨Z811,Z4587,Z811,Z811⟩,⟨Z1653,Z5570,Z1653,Z1653⟩,⟨Z2647,(R Z6822 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3752,Z7518,Z247⟩,⟨Z1056,Z4973,Z1056,Z1056⟩,⟨(R u102 Z1954 102),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2807 126),Z6915,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4055,Z7713,(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z5868,Z2196,Z2196⟩,⟨(R u121 Z3045 121),Z7046,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4262 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1478,Z5312,Z1478,Z1478⟩,⟨Z2469,(R Z6742 u68 68),Z2469,Z2469⟩,⟨Z3323,Z7191,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,Z7406,(R u65 Z24 65)⟩,⟨Z866,(R (R Z4662 u56 56) u120 120),Z866,Z866⟩,⟨(R u102 (R u98 Z1743 98) 102),Z5610,(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨Z2668,(R (R Z6844 u28 28) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),Z3789,Z7566,(R u7 Z306 7)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5778,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z6949 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z473,Z4114,(R Z7750 u28 28),Z473⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2250,Z6031,Z2250,Z2250⟩,⟨Z3118,Z7079,Z3118,Z3118⟩⟩,⟨⟨Z705,(R Z4306 u90 90),Z705,Z705⟩,⟨(R u126 Z1546 126),(R Z5376 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u110 110),(R Z6762 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3373,Z7224,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7449 u28 28),(R u1 Z41 1)⟩,⟨Z917,(R (R Z4700 u56 56) u120 120),Z917,Z917⟩,⟨Z1789,(R (R Z5644 u56 56) u120 120),Z1789,Z1789⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6872 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z3854,Z7598,(R u71 Z327 71)⟩,⟨Z1113,(R Z5072 u84 84),Z1113,Z1113⟩,⟨Z2035,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2035,Z2035⟩,⟨(R u57 Z2942 57),(R Z6982 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4162 u84 84),Z7778,(R u76 Z579 76)⟩,⟨(R u91 Z1372 91),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6562 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u126 Z3208 126),Z7113,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4420,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1588,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1588,Z1588⟩,⟨(R u121 Z2550 121),(R Z6786 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3425,Z7274,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z157,Z3689,Z7490,Z157⟩,⟨Z980,(R Z4917 u84 84),Z980,Z980⟩,⟨Z1837,(R (R Z5676 u100 100) u107 107),Z1837,Z1837⟩,⟨Z2757,Z6892,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),Z3879,Z7641,(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5844 u56 56) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2963 121),Z7006,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4191 u90 90),Z7835,(R u109 Z629 109)⟩,⟨(R u91 Z1391 91),(R (R Z5295 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2426,(R Z6720 u68 68),Z2426,Z2426⟩,⟨(R Z3259 u125 125),Z7158,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4494 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5525 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),(R Z6804 u68 68),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3469,Z7309,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z7364,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z4599 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1657,Z5576,Z1657,Z1657⟩,⟨Z2652,(R (R Z6829 u28 28) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R Z272 u38 38),Z3758,(R Z7524 u28 28),(R Z272 u38 38)⟩,⟨Z1064,(R Z4982 u107 107),Z1064,Z1064⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z5757 u107 107),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨Z2825,Z6923,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4071,Z7718,(R u65 Z427 65)⟩,⟨Z1193,(R Z5173 u84 84),Z1193,Z1193⟩,⟨Z2207,(R (R Z5872 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7056,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z681,(R (R Z4268 u90 90) u100 100),Z681,Z681⟩,⟨Z1487,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1487,Z1487⟩,⟨(R Z2479 u64 64),(R Z6746 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3327,Z7199,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7418,(R u65 Z28 65)⟩,⟨Z878,Z4668,Z878,Z878⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z5618 u107 107),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨Z2675,(R Z6849 u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),Z3809,Z7583,(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),(R (R Z5051 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),Z5785,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,Z6957,Z2869,Z2869⟩⟩,⟨⟨Z484,(R (R Z4127 u84 84) u90 90),(R Z7754 u28 28),Z484⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7084,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4371,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,(R Z5380 u90 90),Z1556,Z1556⟩,⟨(R Z2506 u110 110),(R Z6767 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3380,Z7241,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3642,Z7459,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z942 u27 27),(R (R Z4710 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5650 u56 56) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2723,(R Z6878 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z331 71),Z3861,Z7614,(R u71 Z331 71)⟩,⟨Z1118,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1118,Z1118⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5810 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2946 57),Z6988,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4172 u84 84),Z7819,(R u76 Z588 76)⟩,⟨(R u91 Z1376 91),Z5271,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2360 62),Z6639,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3232 u64 64),Z7123,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4443,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1592 91),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2564,(R Z6790 u68 68),Z2564,Z2564⟩,⟨Z3441,Z7283,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z7497,Z164⟩,⟨Z989,Z4923,Z989,Z989⟩,⟨(R Z1844 u34 34),(R Z5688 u100 100),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2766 u125 125),Z6897,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3883,(R Z7650 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z5131 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2143,(R (R Z5851 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7019,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4218 u107 107),Z7849,(R u109 Z641 109)⟩,⟨(R u91 Z1427 91),Z5299,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u109 Z2431 109),(R Z6726 u68 68),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u126 Z3293 126),Z7164,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1637,Z5544,Z1637,Z1637⟩,⟨Z2620,(R (R Z6808 u28 28) u68 68),Z2620,Z2620⟩,⟨Z3475,(R Z7322 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,Z7385,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5584 u56 56) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2658,(R Z6834 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R Z7530 u28 28),(R u102 Z289 102)⟩,⟨Z1073,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1073,Z1073⟩,⟨(R (R u102 Z1974 102) u110 110),Z5768,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2839,Z6934,Z2839,Z2839⟩⟩,⟨⟨Z436,(R Z4088 u107 107),Z7728,Z436⟩,⟨(R Z1207 u56 56),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2213,(R Z5959 u68 68),Z2213,Z2213⟩,⟨(R (R Z3093 u28 28) u64 64),Z7063,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z689,(R Z4286 u90 90),Z689,Z689⟩,⟨(R Z1497 u125 125),(R Z5346 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2487,(R Z6751 u68 68),Z2487,Z2487⟩,⟨Z3341,Z7208,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7432,(R u65 Z32 65)⟩,⟨Z897,(R (R Z4682 u56 56) u120 120),Z897,Z897⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨Z2682,(R Z6864 u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z318 71),Z3822,(R Z7588 u28 28),(R u71 Z318 71)⟩,⟨Z1103,(R Z5059 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5796 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2875 u120 120),Z6965,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4139 u84 84),(R Z7760 u28 28),(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5232 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2284 76),Z6342,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3182 62),Z7092,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4400,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u27 27),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),(R Z6773 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7472,Z88⟩,⟨(R u91 Z958 91),(R (R Z4723 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1823,(R Z5665 u100 100),Z1823,Z1823⟩,⟨Z2735,Z6884,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3866,Z7623,(R u7 Z335 7)⟩,⟨Z1124,(R Z5108 u84 84),Z1124,Z1124⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2951 121),(R Z6995 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7825,(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 Z1381 91),Z5275,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z6702,Z2406,Z2406⟩,⟨Z3243,(R Z7136 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z768,(R (R Z4458 u56 56) u120 120),Z768,Z768⟩,⟨(R u91 Z1598 91),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,(R Z6794 u68 68),Z2582,Z2582⟩,⟨Z3447,Z7290,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,Z7505,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z4928 u107 107),Z1032,Z1032⟩,⟨(R u109 (R u102 Z1899 102) 109),(R Z5692 u100 100),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,⟨(R Z2771 u125 125),Z6902,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z386 u68 68),(R Z3903 u84 84),(R Z7690 u28 28),(R Z386 u68 68)⟩,⟨(R u71 Z1158 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u34 34),(R (R Z5857 u56 56) u120 120),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7029,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,Z4236,Z653,Z653⟩,⟨Z1461,Z5303,Z1461,Z1461⟩,⟨(R u109 Z2443 109),(R Z6731 u68 68),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R u126 Z3306 126),Z7170,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z798,Z4564,Z798,Z798⟩,⟨Z1642,(R (R Z5548 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2635,(R Z6813 u68 68),Z2635,Z2635⟩,⟨Z3498,Z7328,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7400,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4619 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5591 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R (R Z6839 u28 28) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u102 Z293 102),Z3780,Z7550,(R u102 Z293 102)⟩,⟨Z1077,(R Z5023 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5774,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),Z6940,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z459,Z4106,(R Z7737 u28 28),Z459⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2244,(R Z6014 u68 68),Z2244,Z2244⟩,⟨Z3105,(R Z7072 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z701 u110 110),(R Z4296 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,(R Z6757 u68 68),Z2497,Z2497⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7440,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),Z4688,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1771,Z5637,Z1771,Z1771⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6868 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3830,(R Z7593 u28 28),(R u71 Z322 71)⟩,⟨Z1107,(R Z5066 u84 84),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z5800 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),(R Z6972 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4150 u84 84),(R Z7764 u28 28),(R u91 (R u76 Z525 76) 91)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5245,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u109 Z2334 109),Z6422,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 Z3201 126),Z7102,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4411 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1581,Z1581⟩,⟨(R u121 Z2542 121),(R Z6780 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3415,(R Z7255 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,Z7481,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z4905 u84 84) u90 90),Z973,Z973⟩,⟨Z1827,(R Z5670 u100 100),Z1827,Z1827⟩,⟨Z2744,Z6888,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),Z3875,Z7628,(R u7 Z339 7)⟩,⟨Z1128,(R (R Z5115 u84 84) u100 100),Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z5839,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2956 121),(R Z6999 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R Z4186 u84 84),Z7830,Z620⟩,⟨(R u91 Z1387 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R Z6716 u68 68),Z2411,Z2411⟩,⟨Z3255,Z7153,Z3255,Z3255⟩⟩,⟨⟨Z778,(R Z4474 u100 100),Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5518 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2589 98),(R Z6799 u68 68),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3454,(R Z7297 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3719,Z7513,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,(R (R Z4934 u56 56) u120 120),Z1050,Z1050⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z395 1),Z3947,(R Z7695 u28 28),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5153 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2171 98),(R (R Z5861 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3021 57),Z7038,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,Z4246,Z663,Z663⟩,⟨(R Z1471 u30 30),Z5308,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2459,(R Z6737 u68 68),Z2459,Z2459⟩,⟨Z3319,Z7181,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4579 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1649,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1649,Z1649⟩,⟨Z2643,(R Z6817 u68 68),Z2643,Z2643⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R Z7356 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4594 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,Z5571,Z1654,Z1654⟩,⟨Z2648,(R Z6823 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z268,Z3754,Z7520,Z268⟩,⟨Z1058,Z4975,Z1058,Z1058⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z5707 u100 100),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6918,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4058 u90 90),Z7714,(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R (R Z5869 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z7048,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4263 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1481,(R Z5330 u90 90),Z1481,Z1481⟩,⟨Z2472,(R Z6743 u68 68),Z2472,Z2472⟩,⟨Z3324,Z7195,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,Z7412,(R u65 Z25 65)⟩,⟨Z873,(R (R Z4663 u56 56) u120 120),Z873,Z873⟩,⟨(R u102 (R u98 Z1744 98) 102),Z5611,(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨Z2669,(R (R Z6845 u28 28) u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z308 7),Z3803,(R Z7568 u28 28),(R u7 Z308 7)⟩,⟨Z1089,(R (R Z5044 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u7 Z1995 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z6952,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z477 76),Z4119,(R Z7751 u28 28),(R u76 Z477 76)⟩,⟨Z1235,(R Z5198 u90 90),Z1235,Z1235⟩,⟨Z2253,Z6074,Z2253,Z2253⟩,⟨Z3119,Z7080,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z707 7),(R Z4308 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u90 90),(R Z5377 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2502 u110 110),(R Z6764 u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3375,Z7231,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7450 u28 28),(R u1 Z43 1)⟩,⟨Z918,Z4702,Z918,Z918⟩,⟨Z1790,Z5646,Z1790,Z1790⟩,⟨Z2719,(R Z6874 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),Z3858,Z7601,(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5075 u84 84) u90 90),Z1114,Z1114⟩,⟨Z2048,(R Z5806 u107 107),Z2048,Z2048⟩,⟨(R u57 Z2943 57),Z6985,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4163 u84 84),Z7780,(R u76 Z582 76)⟩,⟨(R u91 Z1373 91),(R Z5256 u100 100),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6634,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7118 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4431,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1589,(R Z5406 u90 90),Z1589,Z1589⟩,⟨(R u121 Z2551 121),(R Z6787 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z160,Z3690,(R Z7491 u28 28),Z160⟩,⟨Z982,(R (R (R Z4918 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨Z1838,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1838,Z1838⟩,⟨Z2758,Z6894,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R Z7645 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5125 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5847 u56 56) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7016,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z631,Z4199,Z7837,Z631⟩,⟨(R u91 Z1392 91),Z5296,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2427 u45 45),(R (R Z6721 u28 28) u68 68),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R Z3260 u125 125),Z7160,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z787,(R (R (R Z4501 u56 56) u100 100) u120 120),Z787,Z787⟩,⟨Z1633,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1633,Z1633⟩,⟨Z2608,(R Z6805 u68 68),Z2608,Z2608⟩,⟨Z3470,Z7313,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,Z7377,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4602 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R (R Z5578 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2655,(R Z6830 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u102 Z286 102),Z3759,(R Z7526 u28 28),(R u102 Z286 102)⟩,⟨Z1067,Z4985,Z1067,Z1067⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z2836,Z6925,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),(R Z4074 u100 100),Z7723,(R u65 Z428 65)⟩,⟨Z1199,(R Z5174 u84 84),Z1199,Z1199⟩,⟨Z2209,(R Z5954 u68 68),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7058 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z683,(R Z4274 u90 90),Z683,Z683⟩,⟨Z1490,(R Z5338 u90 90),Z1490,Z1490⟩,⟨(R Z2480 u64 64),(R Z6747 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3328,Z7200,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7419,(R u65 Z29 65)⟩,⟨Z879,Z4670,Z879,Z879⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z5619 u107 107),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2676,(R Z6852 u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),Z3817,Z7584,(R u7 Z315 7)⟩,⟨(R Z1098 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2872 u120 120),Z6959,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4128 u84 84) u90 90),(R Z7755 u28 28),(R Z491 u90 90)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5206 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2264 u12 12),Z6206,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4383,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1557,(R Z5381 u90 90),Z1557,Z1557⟩,⟨Z2507,(R Z6768 u68 68),Z2507,Z2507⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7469,(R u65 Z69 65)⟩,⟨(R Z943 u27 27),(R (R Z4711 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1814 u100 100),(R (R Z5651 u56 56) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2729,(R Z6879 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),Z3862,Z7615,(R u71 Z332 71)⟩,⟨Z1119,(R (R Z5086 u84 84) u90 90),Z1119,Z1119⟩,⟨(R Z2055 u56 56),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2947 57),Z6989,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4176 u84 84),Z7820,(R u76 Z591 76)⟩,⟨(R u91 Z1377 91),Z5272,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2364 62),Z6646,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3233 u64 64),Z7126,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,Z4445,Z758,Z758⟩,⟨Z1594,(R Z5413 u90 90),Z1594,Z1594⟩,⟨Z2567,(R Z6791 u68 68),Z2567,Z2567⟩,⟨Z3443,Z7285,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3708,Z7499,(R Z165 u12 12)⟩,⟨(R Z992 u28 28),Z4924,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1871,(R Z5689 u100 100),Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z6898,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3884,Z7668,(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2149,Z5852,Z2149,Z2149⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7020,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u109 Z644 109),Z4226,Z7851,(R u109 Z644 109)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5300 u56 56) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2435,(R Z6727 u68 68),Z2435,Z2435⟩,⟨(R u126 Z3294 126),Z7165,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4508 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1638,Z5545,Z1638,Z1638⟩,⟨Z2623,(R Z6809 u68 68),Z2623,Z2623⟩,⟨Z3489,Z7325,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7386,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4614 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5585 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2660,(R Z6835 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z290,Z3764,Z7532,Z290⟩,⟨Z1074,Z5015,Z1074,Z1074⟩,⟨Z1977,(R (R Z5771 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2840,Z6935,Z2840,Z2840⟩⟩,⟨⟨Z440,Z4094,Z7732,Z440⟩,⟨Z1210,(R Z5181 u84 84),Z1210,Z1210⟩,⟨Z2214,(R Z5962 u68 68),Z2214,Z2214⟩,⟨(R (R Z3094 u28 28) u64 64),Z7066,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z692,(R Z4290 u90 90),Z692,Z692⟩,⟨(R Z1498 u125 125),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2488,(R Z6752 u68 68),Z2488,Z2488⟩,⟨Z3351,Z7210,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,(R Z7434 u28 28),(R u65 Z33 65)⟩,⟨Z909,(R (R Z4683 u56 56) u120 120),Z909,Z909⟩,⟨Z1767,Z5634,Z1767,Z1767⟩,⟨Z2686,(R Z6865 u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z319 71),Z3823,(R Z7590 u28 28),(R u71 Z319 71)⟩,⟨Z1104,(R Z5060 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2018 71),(R Z5797 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u120 120),Z6966,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4140 u84 84),(R Z7761 u28 28),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5241,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),(R Z6363 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3191 62),Z7096,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4404,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u27 27),(R (R Z5389 u90 90) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2535 121),(R Z6775 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3388,(R Z7252 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,Z7473,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),(R (R Z4724 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1824,(R Z5666 u100 100),Z1824,Z1824⟩,⟨Z2740,Z6885,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),Z3868,Z7624,(R u7 Z336 7)⟩,⟨Z1125,(R Z5111 u84 84),Z1125,Z1125⟩,⟨Z2083,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6996 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7827,(R u76 (R Z597 u68 68) 76)⟩,⟨(R u91 Z1384 91),Z5276,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2407,(R Z6713 u68 68),Z2407,Z2407⟩,⟨Z3245,Z7138,Z3245,Z3245⟩⟩,⟨⟨Z772,(R (R Z4459 u56 56) u120 120),Z772,Z772⟩,⟨Z1603,(R Z5417 u90 90),Z1603,Z1603⟩,⟨(R Z2584 u34 34),(R Z6795 u68 68),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3449,Z7292,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,Z7508,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4931,Z1044,Z1044⟩,⟨(R u102 Z1900 102),(R Z5694 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2772,Z6904,Z2772,Z2772⟩⟩,⟨⟨Z387,Z3907,(R Z7691 u28 28),Z387⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u34 34),Z5858,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3018,Z7030,Z3018,Z3018⟩⟩,⟨⟨Z654,(R (R Z4242 u56 56) u120 120),Z654,Z654⟩,⟨Z1464,(R (R Z5304 u56 56) u120 120),Z1464,Z1464⟩,⟨(R Z2452 u107 107),(R Z6733 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R Z3315 u120 120),Z7172,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z799,Z4570,Z799,Z799⟩,⟨Z1643,Z5549,Z1643,Z1643⟩,⟨Z2637,(R Z6814 u68 68),Z2637,Z2637⟩,⟨Z3500,Z7332,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7401 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4650,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2664,(R (R Z6841 u28 28) u68 68),Z2664,Z2664⟩⟩,⟨⟨Z294,Z3782,Z7557,Z294⟩,⟨Z1079,(R Z5025 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5775,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,Z6941,Z2851,Z2851⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4110 u56 56) u120 120),(R Z7739 u28 28),(R Z462 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5188 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2245,(R Z6022 u68 68),Z2245,Z2245⟩,⟨Z3114,Z7075,Z3114,Z3114⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1536 126),(R (R Z5361 u90 90) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2498,(R Z6759 u68 68),Z2498,Z2498⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7442,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4692,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1773,Z5638,Z1773,Z1773⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6869 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R Z7594 u28 28),(R u71 Z324 71)⟩,⟨Z1108,(R Z5069 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5801 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4151 u84 84),(R Z7765 u28 28),(R u76 Z573 76)⟩,⟨(R u91 Z1368 91),(R Z5248 u100 100),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u109 Z2336 109),(R Z6541 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3203 126),Z7104,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4412 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1583,(R Z5401 u90 90),Z1583,Z1583⟩,⟨(R u121 Z2544 121),(R Z6782 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3417,Z7263,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,Z7483,(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R Z4907 u84 84),Z974,Z974⟩,⟨Z1828,(R Z5671 u100 100),Z1828,Z1828⟩,⟨Z2745,Z6889,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z340 7),Z3876,(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨Z1129,(R Z5117 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5840 u56 56) u120 120),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2957 121),(R Z7000 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4187 u84 84),Z7831,(R Z621 u45 45)⟩,⟨(R u91 Z1388 91),(R Z5283 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,(R Z6717 u68 68),Z2420,Z2420⟩,⟨Z3256,Z7154,Z3256,Z3256⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4478 u100 100) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R Z6800 u68 68),Z2590,Z2590⟩,⟨Z3455,Z7300,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3722,Z7515,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z4935,Z1051,Z1051⟩,⟨(R u109 Z1911 109),(R Z5703 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6912,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3963 u56 56) u120 120),(R Z7696 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2177 98),(R (R Z5863 u56 56) u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3029 57),Z7039,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z670,Z4251,Z670,Z670⟩,⟨(R Z1472 u30 30),Z5309,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2461,(R (R Z6738 u28 28) u68 68),Z2461,Z2461⟩,⟨Z3320,Z7184,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4580 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1650,Z5566,Z1650,Z1650⟩,⟨Z2644,(R Z6818 u68 68),Z2644,Z2644⟩,⟨Z3506,Z7346,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3522,(R Z7357 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4595 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1655,Z5573,Z1655,Z1655⟩,⟨Z2649,(R Z6826 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R Z269 u38 38),Z3756,Z7521,(R Z269 u38 38)⟩,⟨Z1060,(R (R Z4976 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z5754 u107 107),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u126 Z2816 126),Z6920,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4059 u90 90),Z7715,(R u65 Z422 65)⟩,⟨Z1182,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1182,Z1182⟩,⟨Z2200,(R (R Z5870 u56 56) u120 120),Z2200,Z2200⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7049,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z679,(R Z4264 u90 90),Z679,Z679⟩,⟨Z1484,(R Z5333 u90 90),Z1484,Z1484⟩,⟨(R Z2475 u64 64),(R Z6744 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3325,Z7197,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R Z7413 u28 28),(R u65 Z26 65)⟩,⟨Z875,(R (R Z4664 u56 56) u120 120),Z875,Z875⟩,⟨(R u98 Z1746 98),Z5613,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2670,(R (R Z6846 u28 28) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z309 7),Z3805,(R Z7578 u28 28),(R u7 Z309 7)⟩,⟨Z1092,Z5046,Z1092,Z1092⟩,⟨(R u7 Z1996 7),(R (R Z5783 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,Z6954,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z479 76),(R Z4122 u84 84),(R Z7752 u28 28),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6094,Z2254,Z2254⟩,⟨Z3120,Z7081,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z710 7),(R Z4311 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5378 u90 90),Z1553,Z1553⟩,⟨(R Z2503 u110 110),(R Z6765 u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3376,Z7233,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7451 u28 28),(R u65 Z66 65)⟩,⟨(R Z938 u27 27),Z4704,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1791,(R (R Z5647 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2720,(R Z6875 u68 68),Z2720,Z2720⟩⟩,⟨⟨(R u71 Z329 71),Z3859,Z7612,(R u71 Z329 71)⟩,⟨Z1115,(R (R Z5078 u84 84) u90 90),Z1115,Z1115⟩,⟨(R Z2052 u38 38),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2944 57),Z6986,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4168 u84 84),Z7787,(R u76 Z584 76)⟩,⟨(R u91 Z1374 91),(R Z5268 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6637,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3211,Z7121,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z748 71),(R Z4434 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1590 91),(R Z5407 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2556,(R Z6788 u68 68),Z2556,Z2556⟩,⟨Z3428,Z7276,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,Z7494,(R Z162 u12 12)⟩,⟨Z983,(R Z4919 u84 84),Z983,Z983⟩,⟨(R Z1839 u34 34),(R (R Z5678 u100 100) u107 107),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2761,Z6895,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),Z3881,(R Z7647 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7017,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4208 u100 100),Z7843,(R u109 Z632 109)⟩,⟨(R u91 Z1393 91),Z5297,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2429 109),(R Z6724 u68 68),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3263 u125 125),Z7161,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z788,(R (R (R Z4502 u56 56) u100 100) u120 120),Z788,Z788⟩,⟨Z1634,(R Z5530 u100 100),Z1634,Z1634⟩,⟨Z2613,(R Z6806 u68 68),Z2613,Z2613⟩,⟨Z3471,Z7314,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,Z7378,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R (R Z5581 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z6832 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z287,Z3760,(R Z7527 u28 28),Z287⟩,⟨Z1070,(R (R Z4988 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u102 Z1966 102),(R Z5759 u107 107),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2837,Z6926,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),Z4082,Z7725,(R u65 Z430 65)⟩,⟨Z1203,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨Z2210,(R Z5957 u68 68),Z2210,Z2210⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨Z684,(R Z4275 u90 90),Z684,Z684⟩,⟨(R Z1495 u125 125),(R Z5342 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2485,(R Z6749 u68 68),Z2485,Z2485⟩,⟨Z3333,Z7204,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7421,(R u65 Z30 65)⟩,⟨Z882,Z4671,Z882,Z882⟩,⟨(R u98 Z1758 98),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2680,(R Z6854 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),Z3818,Z7586,(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),(R (R Z5055 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z5787 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2873 u120 120),(R Z6961 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z493,(R Z4136 u84 84),(R Z7757 u28 28),Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5207 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2280,Z6266,Z2280,Z2280⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7088,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4387 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1568,(R (R Z5383 u90 90) u107 107),Z1568,Z1568⟩,⟨(R u57 Z2509 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3645,Z7470,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z954 91),(R (R Z4712 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5652,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2731,(R Z6881 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z333 71),Z3863,Z7616,(R u71 Z333 71)⟩,⟨Z1121,(R Z5102 u84 84),Z1121,Z1121⟩,⟨(R u102 Z2058 102),(R Z5812 u107 107),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2948 57),Z6990,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7821,(R u76 (R Z593 u68 68) 76)⟩,⟨(R u91 Z1378 91),Z5273,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2367 62),Z6682,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3234 u64 64),(R Z7130 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z761,Z4448,Z761,Z761⟩,⟨Z1595,(R Z5414 u90 90),Z1595,Z1595⟩,⟨Z2573,(R Z6792 u68 68),Z2573,Z2573⟩,⟨Z3445,Z7287,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3710,Z7501,(R Z166 u12 12)⟩,⟨(R Z996 u28 28),(R Z4925 u100 100),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5690 u56 56) u100 100) u120 120),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2769 u125 125),Z6899,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z3885,Z7669,(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z5134 u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u34 34),(R (R Z5854 u56 56) u120 120),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7024,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,Z4232,Z646,Z646⟩,⟨(R u76 Z1439 76),Z5301,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2437,(R Z6728 u68 68),Z2437,Z2437⟩,⟨(R u126 Z3302 126),Z7167,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4554 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1640,Z5546,Z1640,Z1640⟩,⟨Z2632,(R Z6811 u68 68),Z2632,Z2632⟩,⟨Z3491,Z7326,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7398,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4616 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5586,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2661,(R Z6837 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u102 Z291 102),Z3776,Z7547,(R u102 Z291 102)⟩,⟨Z1075,(R (R Z5018 u56 56) u120 120),Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,(R Z6936 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z446,Z4097,(R Z7734 u28 28),Z446⟩,⟨Z1222,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2242,(R (R Z5990 u28 28) u68 68),Z2242,Z2242⟩,⟨(R (R Z3097 u28 28) u64 64),Z7067,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z695,(R Z4291 u90 90),Z695,Z695⟩,⟨(R Z1499 u125 125),(R (R Z5353 u90 90) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2489,(R Z6753 u68 68),Z2489,Z2489⟩,⟨Z3352,Z7211,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,Z7437,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4684 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1768,(R (R Z5635 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2694,(R Z6866 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),Z3824,(R Z7591 u28 28),(R u71 Z320 71)⟩,⟨Z1105,(R Z5063 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5798 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z6967,Z2877,Z2877⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4142 u84 84) u100 100),(R Z7762 u28 28),(R Z519 u27 27)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5243,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6395,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7097 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4407,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u27 27),(R Z5397 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2538 121),(R Z6777 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3390,(R Z7253 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3656,Z7474,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4727 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z5668 u100 100),Z1825,Z1825⟩,⟨Z2741,Z6886,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),Z3873,Z7625,(R u7 Z337 7)⟩,⟨Z1126,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z5816 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z6997 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4182 u84 84),Z7828,(R u76 (R Z598 u68 68) 76)⟩,⟨(R u91 Z1385 91),(R Z5279 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2408,(R Z6714 u68 68),Z2408,Z2408⟩,⟨Z3247,Z7143,Z3247,Z3247⟩⟩,⟨⟨Z773,Z4462,Z773,Z773⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R Z2585 u34 34),(R (R Z6796 u28 28) u68 68),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3451,Z7293,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,Z7510,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z4932,Z1046,Z1046⟩,⟨(R u109 (R u102 Z1902 102) 109),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨(R u62 Z2777 62),Z6906,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3923,(R Z7692 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u34 34),Z5859,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z3019 57),Z7031,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z657,(R (R Z4243 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1469 u30 30),Z5306,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R Z6734 u68 68),Z2454,Z2454⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩,⟨⟨Z800,(R (R Z4577 u56 56) u120 120),Z800,Z800⟩,⟨Z1644,Z5550,Z1644,Z1644⟩,⟨Z2640,(R Z6815 u68 68),Z2640,Z2640⟩,⟨Z3501,(R Z7333 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7402,(R u65 Z22 65)⟩,⟨Z859,Z4654,Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5596 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R (R Z6842 u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z3783,Z7559,(R u7 Z304 7)⟩,⟨Z1082,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,Z6943,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4111 u56 56) u120 120),(R Z7748 u28 28),(R u76 Z467 76)⟩,⟨(R Z1232 u120 120),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2247,Z6029,Z2247,Z2247⟩,⟨Z3115,Z7076,Z3115,Z3115⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5373 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,(R Z6760 u68 68),Z2499,Z2499⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7446 u28 28),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R (R Z4698 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,(R (R Z5640 u56 56) u120 120),Z1787,Z1787⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6870 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R Z7595 u28 28),(R u71 Z325 71)⟩,⟨Z1109,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1109,Z1109⟩,⟨Z2024,(R Z5802 u107 107),Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z6978,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4154 u84 84) u107 107),(R Z7766 u28 28),(R u76 Z576 76)⟩,⟨(R u91 Z1369 91),(R (R Z5249 u100 100) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u109 Z2339 109),(R Z6543 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 Z3204 126),Z7105,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4416,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1585 91),(R Z5402 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2547 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3422,Z7272,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,Z7484,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z4908 u84 84),Z976,Z976⟩,⟨Z1835,(R (R Z5673 u100 100) u107 107),Z1835,Z1835⟩,⟨Z2746,Z6890,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z341 7),Z3877,Z7636,(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5118 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5841,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7002,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4188 u84 84),Z7832,(R Z625 u45 45)⟩,⟨(R u91 Z1389 91),Z5292,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2423 u45 45),(R Z6718 u68 68),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3257,Z7155,Z3257,Z3257⟩⟩,⟨⟨(R Z780 u12 12),(R Z4486 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5522 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u98 Z2596 98),(R Z6801 u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3456,Z7301,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3725,Z7516,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z4946 u90 90),Z1053,Z1053⟩,⟨(R u109 Z1914 109),(R Z5704 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2803 126),Z6913,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4050 u84 84),Z7698,(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R Z5155 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u110 110),(R (R Z5866 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3030 57),Z7040,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4252,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1475,(R (R Z5310 u56 56) u120 120),Z1475,Z1475⟩,⟨Z2463,(R Z6739 u68 68),Z2463,Z2463⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩,⟨⟨Z804,Z4582,Z804,Z804⟩,⟨Z1651,Z5567,Z1651,Z1651⟩,⟨Z2645,(R (R Z6819 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3512,Z7347,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40245 ok40245)
