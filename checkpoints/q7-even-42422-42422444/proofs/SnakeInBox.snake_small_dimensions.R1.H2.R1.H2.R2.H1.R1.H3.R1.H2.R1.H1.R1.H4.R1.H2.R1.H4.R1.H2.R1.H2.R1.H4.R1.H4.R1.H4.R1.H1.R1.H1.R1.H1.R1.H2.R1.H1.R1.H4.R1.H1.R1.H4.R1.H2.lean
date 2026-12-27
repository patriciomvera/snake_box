import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s29830 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807421963) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 8634031099575349706824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120960239304844) (lf 108863999754302) (lf 120960239304844) (lf 120960239304844)) (lf 1007699)) (node (node (lf 80999653353768227677749252) (lf 981884783385329718) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 7231844329804901122060) (lf 96768634470540) (lf 96768634470540)) (lf 1728663) (lf 17249067257)) (node (node (lf 12013756563) (lf 11543085080) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 891794094777942036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025195679) (lf 3309861)) (node (node (lf 121506840682645) (lf 15033172008) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295801989) (lf 7674593220167616217120) (lf 14295801989) (lf 14295801989)) (lf 131407277777063) (lf 3490139))) (node (node (node (lf 1138823) (lf 954848888546885643) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 136353669906516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893198023) (lf 1071984267011932264) (lf 13893198023) (lf 13893198023)) (lf 8523817079)) (node (node (lf 647199) (lf 1035937874518523976) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 5903633724897170210836) (lf 16040468655) (lf 16040468655)) (lf 2040033) (lf 3350935)) (node (node (lf 116558702747794) (lf 15435874328) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956087) (lf 7305604289999667413014) (lf 69823350956087) (lf 69823350956087)) (lf 15101321425) (lf 3178801)) (node (node (lf 6375596055) (lf 9150566939844758159404) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 828753601907441700) (lf 1646665) (lf 1646665)) (lf 9076870067985174806694) (lf 3162479))) (node (node (node (lf 2483134469) (lf 119852807553035) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 139653412798566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14027399313) (lf 2039929)) (node (node (lf 1695919) (lf 14630871130) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 720657308400746516) (lf 105564995961004) (lf 105564995961004)) (lf 999920078253867210) (lf 3211535)) (node (node (lf 1677910037) (lf 8633941003393546321948) (lf 1677910037) (lf 1677910037)) (node (lf 141300197630113) (lf 7305703369191469744150) (lf 141300197630113) (lf 141300197630113)) (lf 1892579) (lf 3408193)) (node (node (lf 87045020344130017658339344) (lf 14630469684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035271) (lf 7305703377987562766374) (lf 128107132035271) (lf 128107132035271)) (lf 131407411962059) (lf 3187075))) (node (node (node (lf 4899282969) (lf 100064618266676) (lf 4899282969) (lf 4899282969)) (node (lf 26941055131661) (lf 666609714825691148) (lf 26941055131661) (lf 26941055131661)) (lf 14698569875) (lf 893021)) (node (node (lf 11879587985) (lf 16644137080) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 828753600833699860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1843421) (lf 3244315)) (node (node (lf 1286173) (lf 116553870114856) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 8560289131788860375062) (lf 14161633475) (lf 14161633475)) (lf 15570862244) (lf 3195211)) (node (node (lf 2885984291) (lf 8486511180285328752694) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 8560226090190170095654) (lf 129207314768067) (lf 129207314768067)) (lf 13503584176538181550126) (lf 9060122635)))) (node (node (node (node (lf 155659) (lf 1105944) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 126457259802696) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 891820490707484740) (lf 6376005711) (lf 6376005711)) (lf 111830139851395718072385586)) (node (node (lf 9731940485) (lf 12214919222) (lf 9731940485) (lf 9731940485)) (node (lf 3288719403) (lf 828753600296828940) (lf 3288719403) (lf 3288719403)) (lf 2023623) (lf 17249018049)) (node (node (lf 46732801122323) (lf 1008906378532012056) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417590) (lf 7674728321559367811092) (lf 12886417590) (lf 12886417590)) (lf 14967070879) (lf 3260711)) (node (node (lf 990879889489084556) (lf 11543150636) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630151028807) (lf 101165807681568) (lf 56630151028807) (lf 56630151028807)) (lf 131407143526599) (lf 3318163))) (node (node (node (lf 1335435) (lf 10469212171) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 9150593986731289870426) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1044943972181000254) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 1187975) (lf 13422911560) (lf 1187975) (lf 1187975)) (node (lf 1071953480082866342) (lf 7305586274501646270484) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 136354475966664) (lf 3211529)) (node (node (lf 1237015) (lf 17046683672) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 7231844335302459260950) (lf 69823216672799) (lf 69823216672799)) (lf 123710025113761) (lf 3375413)) (node (node (lf 14966595743) (lf 9371999926323713490988) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 7305676355290286866468) (lf 57729796874311) (lf 57729796874311)) (lf 57731273269289) (lf 3342703))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783114616842) (lf 139654620758136) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 6107603027) (lf 206716307144808)) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 7674566191972782178324) (lf 105564995944592) (lf 105564995944592)) (lf 1810525) (lf 3326223)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 1153027619828400288) (lf 1044936278686892054) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15772475619) (lf 3547567)) (node (node (lf 106113677910173) (lf 15704342580) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638077641) (lf 891813892429758502) (lf 15638077641) (lf 15638077641)) (lf 130857656139978) (lf 3416479))) (node (node (node (lf 1188989886728962052) (lf 116553870114827) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 59926672416781) (lf 7674512144379207122956) (lf 59926672416781) (lf 59926672416781)) (lf 12544308438262509879316) (lf 2089087)) (node (node (lf 1204243) (lf 819740897712504856) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 8560036929110215540756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1810589) (lf 3375389)) (node (node (lf 18143888187405) (lf 12885426216) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868501719538221060) (lf 828753601236353050) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 57731273252903) (lf 3211601)) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (node (lf 14027415693) (lf 101166881423408) (lf 14027415693) (lf 14027415693)) (lf 131407411994799) (lf 85763786211339)))) (node (node (node (node (lf 548883) (lf 139647037456408) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 936857586492899398) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 10537246853) (lf 900825487650652224) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 7305703363693911605260) (lf 3154468903) (lf 3154468903)) (lf 14161600663) (lf 3187075)) (node (node (lf 29139004465157) (lf 13422362648) (lf 29139004465157) (lf 29139004465157)) (node (lf 136352328261814) (lf 8191246162823429537812) (lf 136352328261814) (lf 136352328261814)) (lf 1843297) (lf 3162411)) (node (node (lf 2214846491) (lf 8043735273822407524396) (lf 2214846491) (lf 2214846491)) (node (lf 1468229558850879559) (lf 936849888300892192) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 135805726941351) (lf 3490145))) (node (node (node (lf 1597603) (lf 9060122664) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 9371999951612480929882) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 8191264204709729747014) (lf 53331750363153) (lf 53331750363153)) (lf 2040055)) (node (node (lf 1302667) (lf 14228185172) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 828747003763834900) (lf 35737416605737) (lf 35737416605737)) (lf 104576584825608357357961242) (lf 3326217)) (node (node (lf 1252017190694215698) (lf 1008892084880736284) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1581121) (lf 7674584207470803320854) (lf 1581121) (lf 1581121)) (lf 123709890896033) (lf 3506485)) (node (node (lf 999887088878043286) (lf 12214255668) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5436416069) (lf 936849888569327652) (lf 5436416069) (lf 5436416069)) (lf 16712016073) (lf 3252619))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 5534689831825006821388) (lf 129204227498147) (lf 129204227498147)) (lf 1745107) (lf 17249018041)) (node (node (lf 401425) (lf 1144037459110920203) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 6125057704176870785044) (lf 3557187603) (lf 3557187603)) (lf 6510321749) (lf 3227927)) (node (node (lf 10671595675) (lf 123155772080156) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 7453367393773962166294) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 3162439)) (node (node (lf 864779649745649808) (lf 105565330604086) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175328513094792527882) (lf 1044936279760633894) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7315742765) (lf 3539325))) (node (node (node (lf 221195) (lf 126452897726516) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 7231799293808627335180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14295916693) (lf 14093884496544902398014)) (node (node (lf 3422740499) (lf 1116978477548142616) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 101165002375188) (lf 101717107957911) (lf 101717107957911)) (lf 69825498701903) (lf 3490077)) (node (node (lf 10478164980977407000588) (lf 1008922871206674472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495683) (lf 7453277323980437848090) (lf 13490495683) (lf 13490495683)) (lf 108203214782563847118798918) (lf 3375445)) (node (node (lf 11476983971) (lf 8486457142587358347328) (lf 11476983971) (lf 11476983971)) (node (lf 14832771269) (lf 936849889374634032) (lf 14832771269) (lf 14832771269)) (lf 1144045712696983726) (lf 9328558104)))) (node (node (node (node (lf 1138821) (lf 85765396856843) (lf 1138821) (lf 1138821)) (node (lf 10846928735012546469922) (lf 9371927890719907987540) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027448523) (lf 936859785516154954) (lf 14027448523) (lf 14027448523)) (lf 991349)) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 936849886958714892) (lf 7449468967) (lf 7449468967)) (lf 1843413) (lf 3252619)) (node (node (lf 117108525670547) (lf 1117009263874179096) (lf 117108525670547) (lf 117108525670547)) (node (lf 1458330) (lf 8191291198819703324692) (lf 1458330) (lf 1458330)) (lf 12986944728738600452128) (lf 3309867)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (node (lf 15503794375) (lf 7674728328156437577760) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266394278) (lf 3359083))) (node (node (node (lf 172037) (lf 109960223064104) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 128657893703776) (lf 3288670245) (lf 3288670245)) (lf 12396644407632502259728) (lf 17114783927)) (node (node (lf 1433735) (lf 1144030862041055243) (lf 1433735) (lf 1433735)) (node (lf 11215908654132547092496) (lf 6125039689778361270292) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 122610379350171) (lf 3260685)) (node (node (lf 12282159251) (lf 10469408796) (lf 12282159251) (lf 12282159251)) (node (lf 175926222913568) (lf 7674593214670058078230) (lf 175926222913568) (lf 175926222913568)) (lf 141302345375905) (lf 3244351)) (node (node (lf 53328528777241) (lf 14227767348) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614661) (lf 8781695104366632828964) (lf 114912455614661) (lf 114912455614661)) (lf 61030076801099) (lf 3449251))) (node (node (node (lf 1630343) (lf 954857684640038923) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 6124985642184786214924) (lf 15771984035) (lf 15771984035)) (lf 1794259) (lf 1007723)) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 7674584206371291693076) (lf 1466531) (lf 1466531)) (lf 14832853205) (lf 3408153)) (node (node (lf 14698127515) (lf 139648446742556) (lf 14698127515) (lf 14698127515)) (node (lf 15235326147) (lf 8191246163922941165590) (lf 15235326147) (lf 15235326147)) (lf 15637979301) (lf 3293511)) (node (node (lf 1008911880453079184) (lf 116560447045686) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14698504387) (lf 7674728331454972461094) (lf 14698504387) (lf 14698504387)) (lf 69826438324303) (lf 3506559))) (node (node (node (lf 1269899) (lf 139647037456436) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 828747003226963980) (lf 95119232770189) (lf 95119232770189)) (lf 14295802005) (lf 1153061708850118878)) (node (node (lf 12013707411) (lf 128649974317080) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 936849887495585812) (lf 135801968320663) (lf 135801968320663)) (lf 12913153249393756454942) (lf 3244321)) (node (node (lf 121506840682651) (lf 1144030862041055272) (lf 121506840682651) (lf 121506840682651)) (node (lf 1646789) (lf 7453376403172240179226) (lf 1646789) (lf 1646789)) (lf 128108608643271) (lf 3539285)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 120960239354052) (lf 7674728336952530599984) (lf 120960239354052) (lf 120960239354052)) (lf 9372022478413690945710) (lf 116557292929048))))) (node (node (node (node (node (lf 155653) (lf 123154362794008) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 116561655005256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 111063023042622) (lf 1695823) (lf 1695823)) (lf 1007667)) (node (node (lf 9887580933094851559428) (lf 981884780365135883) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119165653132) (lf 7305631306099873546252) (lf 95119165653132) (lf 95119165653132)) (lf 1827015) (lf 17249067233)) (node (node (lf 14161240211) (lf 426008) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685179542) (lf 999880487445446676) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 17114603743) (lf 3162407)) (node (node (lf 121506840682637) (lf 15435874344) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613957) (lf 7305676353091263610912) (lf 1613957) (lf 1613957)) (lf 135805324288199) (lf 3539291))) (node (node (node (lf 1204359) (lf 954848892238331932) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 139652204838996) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 891820483057057854) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 647215) (lf 1053952273028038728) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 6124994653782087483412) (lf 11745452199) (lf 11745452199)) (lf 2040009) (lf 3449251)) (node (node (lf 116558232961156) (lf 15704342552) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956079) (lf 7453178242589612261398) (lf 69823350956079) (lf 69823350956079)) (lf 17248821471) (lf 3211569)) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 7305658340891777351716) (lf 44535120453701) (lf 44535120453701)) (lf 1908841) (lf 3244399))) (node (node (node (lf 4630618117) (lf 123154362794024) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (lf 15101206673) (lf 1693419988264583272)) (node (node (lf 7600842271574581133446) (lf 1117012563415990362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 7231844334202947633172) (lf 97318457409680) (lf 97318457409680)) (lf 999920078253867162) (lf 3244303)) (node (node (lf 2214797335) (lf 105563585773596) (lf 2214797335) (lf 2214797335)) (node (lf 140750441873584) (lf 7674638250666331865110) (lf 140750441873584) (lf 140750441873584)) (lf 1925347) (lf 3440961)) (node (node (lf 87046200935750735069642768) (lf 1117012562409111604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638012103) (lf 7674638259462424887334) (lf 15638012103) (lf 15638012103)) (lf 131407411962027) (lf 3219847))) (node (node (node (lf 1188972293469110276) (lf 105557411659787) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 24741897609229) (lf 7231790286609372577804) (lf 24741897609229) (lf 24741897609229)) (lf 1744981) (lf 1711434936395595868)) (node (node (lf 14027071633) (lf 17046683659) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461588500) (lf 7305658332095684329492) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101304989) (lf 3277083)) (node (node (lf 18143888236565) (lf 426024) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 828750302701420570) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3244363)) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 8781695105466144456742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 110621361574202983892762670) (lf 100064618266635)))) (node (node (node (node (lf 286731) (lf 196619) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 936856486981271620) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 95118293082253) (lf 12214255627) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 7305658327697637818380) (lf 3288719399) (lf 3288719399)) (lf 1630359) (lf 17248821441)) (node (node (lf 29139004497941) (lf 12214255640) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 8191237155624174780436) (lf 136352328261814) (lf 136352328261814)) (lf 17114587343) (lf 3309863)) (node (node (lf 990878240020267148) (lf 100067101294636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468216364308684866) (lf 882806692772347936) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 131407143526567) (lf 3342687))) (node (node (node (lf 1597579) (lf 1116978478555529244) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 126458467762266) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 7674737355146901635140) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 1302673) (lf 1117002667811340360) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 7674521155976508391444) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3227913)) (node (node (lf 30238247673875) (lf 85765396955164) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732417495893667069982) (lf 7305631311597431685142) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 141302345490593) (lf 3391797)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 5436416071) (lf 828759099465662500) (lf 5436416071) (lf 5436416071)) (lf 66527500509225) (lf 3482023))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 720657312494387220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 5704933443) (lf 141303956300009)) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8191075026037589147668) (lf 1466419) (lf 1466419)) (lf 6510321755) (lf 3227925)) (node (node (lf 10404098780955983101962) (lf 9150539909450900865052) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 891795194289569814) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 3195205)) (node (node (lf 123708011454623) (lf 1144042956669141044) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 909828290939273254) (lf 1663051) (lf 1663051)) (lf 130857656139946) (lf 3441021))) (node (node (node (lf 1188989886728962064) (lf 116557561364532) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 59926403915789) (lf 8191020978444014092300) (lf 59926403915789) (lf 59926403915789)) (lf 12544308434414017740820) (lf 69826438225983)) (node (node (lf 1543675923) (lf 1035913683047514136) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 828759098391920660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1826911) (lf 3391773)) (node (node (lf 10477894764999764770828) (lf 1053952271081603112) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459205866317692932) (lf 7305658335394219212826) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 56631493189671) (lf 3244369)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 14832722117) (lf 882806693846089776) (lf 14832722117) (lf 14832722117)) (lf 140203773485263) (lf 85771235328024)))) (node (node (node (node (lf 548899) (lf 139646432641035) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 8486484175180238897236) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 999907981276201030) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 11610988677) (lf 954868679756480523) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 7453277316283856453644) (lf 4228243499) (lf 4228243499)) (lf 16577716423) (lf 3195139)) (node (node (lf 46732801187861) (lf 1035944469373550616) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644571321) (lf 8560181044298291658772) (lf 16644571321) (lf 16644571321)) (lf 53332689952801) (lf 3195179)) (node (node (lf 2214846487) (lf 8265096202707324796972) (lf 2214846487) (lf 2214846487)) (node (lf 1468229558850871362) (lf 1044936279357980704) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 136354072559706) (lf 2751782949) (lf 2751782949)) (node (lf 12396644407632502259728) (lf 8560226107782356140102) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16712130743)) (node (node (lf 1433739) (lf 14227767307) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 7674539170375017906196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 104576584825608357357895706) (lf 3178765)) (node (node (lf 1252030385236410391) (lf 10469310492) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 35738356162593) (lf 828753600967917590) (lf 35738356162593) (lf 35738356162593)) (lf 17248821457) (lf 3522869)) (node (node (lf 1318945) (lf 12885426228) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1044936279626416164) (lf 7047028805) (lf 7047028805)) (lf 136355080093896) (lf 3375481))) (node (node (node (lf 13221798021) (lf 94561490010123) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 5682263784414951669772) (lf 15772000427) (lf 15772000427)) (lf 14698586323) (lf 16712016057)) (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (node (lf 1499315) (lf 6493992585651732906004) (lf 1499315) (lf 1499315)) (lf 6510321693) (lf 3277079)) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 7674728322658879438870) (lf 13356277955) (lf 13356277955)) (lf 15638225093) (lf 3211591)) (node (node (lf 1008894837821505680) (lf 109963377180726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 1071957877524906022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999) (lf 3359103))) (node (node (node (lf 352267) (lf 425995) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 7305586270103599759372) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 117112149942421) (lf 141304358953199)) (node (node (lf 5570224147) (lf 3489988632) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 882806691967041556) (lf 101717107859607) (lf 101717107859607)) (lf 69825498701855) (lf 3522845)) (node (node (lf 10478164982626875768844) (lf 1035944469373550632) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14295802051) (lf 891813891624452122) (lf 14295802051) (lf 14295802051)) (lf 108203214782563847118798886) (lf 3391829)) (node (node (lf 12013854883) (lf 116561118134336) (lf 12013854883) (lf 12013854883)) (node (lf 14027366541) (lf 1044936280431722544) (lf 14027366541) (lf 14027366541)) (lf 1076488969238724782) (lf 100064618266648)))) (node (node (node (node (lf 1204357) (lf 85771235524636) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253730) (lf 123159530176596) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14027448519) (lf 1044946176573243466) (lf 14027448519) (lf 14027448519)) (lf 958549)) (node (node (lf 385041) (lf 1144019866924613643) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 909804095509348364) (lf 7449600047) (lf 7449600047)) (lf 1745097) (lf 3260675)) (node (node (lf 117108525670533) (lf 14630469656) (lf 117108525670533) (lf 117108525670533)) (node (lf 1392794) (lf 8560226080294565445652) (lf 1392794) (lf 1392794)) (lf 1585320401457250336) (lf 3391789)) (node (node (lf 4228112411) (lf 9371900847131911159852) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 7674737335355692335136) (lf 15503777987) (lf 15503777987)) (lf 8781695141208057757862) (lf 3391851))) (node (node (node (lf 303109) (lf 116557292929064) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 136354475212896) (lf 57727649128485) (lf 57727649128485)) (lf 14027448521) (lf 2023655)) (node (node (lf 1695879) (lf 1008926169741606923) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 6272613642368306118676) (lf 106114751783085) (lf 106114751783085)) (lf 122610245066955) (lf 3293453)) (node (node (lf 12282224791) (lf 1116978477548339228) (lf 12282224791) (lf 12282224791)) (node (lf 106115288670369) (lf 8191102048734865047574) (lf 106115288670369) (lf 106115288670369)) (lf 9445746397716005126304) (lf 3277119)) (node (node (lf 35736342732817) (lf 1117009263874179124) (lf 35736342732817) (lf 35736342732817)) (node (lf 13490512069) (lf 828755801064947750) (lf 13490512069) (lf 13490512069)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 4899151877) (lf 981879282806915083) (lf 4899151877) (lf 4899151877)) (node (lf 8633859947400709554314) (lf 6272559594774731063308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1728707) (lf 1007707)) (node (node (lf 10805715085) (lf 15704342539) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 8191093040436098662420) (lf 1466515) (lf 1466515)) (lf 1810651) (lf 3490073)) (node (node (lf 14698143899) (lf 900814488306286632) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 8560181045397803286550) (lf 13624729795) (lf 13624729795)) (lf 15571108036) (lf 3342663)) (node (node (lf 1008911880453062800) (lf 9371900852629469298742) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772246211) (lf 7453376409769309945894) (lf 15772246211) (lf 15772246211)) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 1400971) (lf 139646432870411) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 7305604284502109274124) (lf 97318390243469) (lf 97318390243469)) (lf 990909030104334484) (lf 140754603131118)) (node (node (lf 14161191059) (lf 327704) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 999900282278887444) (lf 828762948696850582) (lf 828762948696850582)) (lf 12913288357932668928030) (lf 3277089)) (node (node (lf 86322065875085) (lf 1008926169741606952) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495621) (lf 7305649331493499338784) (lf 13490495621) (lf 13490495621)) (lf 128108608643239) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 128655746220096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362766885004) (lf 7453376415266868084784) (lf 114362766885004) (lf 114362766885004)) (lf 1007735) (lf 116553869885451))))) (node (node (node (node (node (lf 286725) (lf 123151744958475) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 119860189937736) (lf 11611185315) (lf 11611185315)) (node (lf 5436465227) (lf 114361557975102) (lf 5436465227) (lf 5436465227)) (lf 811059)) (node (node (lf 9887652990688889487364) (lf 1008906378532012043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96768634421388) (lf 7453205258689818394636) (lf 96768634421388) (lf 96768634421388)) (lf 2023647) (lf 17249067201)) (node (node (lf 7748434236364146507923) (lf 136347495333912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 1044916484390240276) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14967070927) (lf 3211559)) (node (node (lf 720662262378037388) (lf 16643981352) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295801989) (lf 7231916398394055458848) (lf 14295801989) (lf 14295801989)) (lf 135805324288167) (lf 3162463))) (node (node (node (lf 1597575) (lf 981870486713761803) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 8634085152666482901082) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 909835981346619454) (lf 16040714443) (lf 16040714443)) (lf 8121147447)) (node (node (lf 9961593105864873607178) (lf 13422878792) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040452267) (lf 828744804740546580) (lf 16040452267) (lf 16040452267)) (lf 15101239497) (lf 3514795)) (node (node (lf 954848892909928580) (lf 1144042956669141016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 7674539171474529533974) (lf 69823350956063) (lf 69823350956063)) (lf 15101321377) (lf 3244337)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 8781397866791225835556) (lf 57729259987013) (lf 57729259987013)) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 2483200005) (lf 123151745089547) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 139653681234026) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1008921229322158224) (lf 1693419988264583272)) (node (node (lf 1187857) (lf 1144034161180262490) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 7305631310497920057364) (lf 864788446912544912) (lf 864788446912544912)) (lf 999920078253801626) (lf 3260687)) (node (node (lf 2214797333) (lf 8633977032190565351452) (lf 2214797333) (lf 2214797333)) (node (lf 140750441873568) (lf 891813891356016662) (lf 140750441873568) (lf 140750441873568)) (lf 1859779) (lf 3506497)) (node (node (lf 87046201075363972919820304) (lf 15033172020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027399365) (lf 101166210334758) (lf 14027399365) (lf 14027399365)) (lf 131407411765419) (lf 3375485))) (node (node (node (lf 1188989885655154692) (lf 109960223064116) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 26941055082509) (lf 7305577262904345001996) (lf 26941055082509) (lf 26941055082509)) (lf 51132995624981) (lf 2105565)) (node (node (lf 14027202705) (lf 1144050653854679160) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 7674593213570546450452) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3293467)) (node (node (lf 18143888236557) (lf 12214255656) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 7305631313796454940698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135) (lf 3342667)) (node (node (lf 3422871587) (lf 126456051843126) (lf 3422871587) (lf 3422871587)) (node (lf 14027415749) (lf 7305703380186586021930) (lf 14027415749) (lf 14027415749)) (lf 140203773485287) (lf 116557292929035)))) (node (node (node (node (lf 548875) (lf 1138712) (lf 548875) (lf 548875)) (node (lf 25841275035683) (lf 9150639012831959007304) (lf 25841275035683) (lf 25841275035683)) (node (lf 5302214727) (lf 1044942878038360132) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 10537279629) (lf 1116992772206690358) (lf 10537279629) (lf 10537279629)) (node (lf 4228259887) (lf 7305676342096147333132) (lf 4228259887) (lf 4228259887)) (lf 2023575) (lf 1157564758855778496)) (node (node (lf 46731190542357) (lf 1053947873035026456) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 7453376399873705295892) (lf 136352328261814) (lf 136352328261814)) (lf 17114587295) (lf 3326247)) (node (node (lf 990879889489035404) (lf 105564659515436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736546106405347394) (lf 891813892027105312) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 127008828350631) (lf 3408225))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 128657491050586) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 8560181070686570725444) (lf 1712209) (lf 1712209)) (lf 17114800375)) (node (node (lf 1433745) (lf 981901276059746388) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 8191029990041315360788) (lf 26941189365801) (lf 26941189365801)) (lf 52232909840411) (lf 3260681)) (node (node (lf 30238650343447) (lf 864776894657396764) (lf 30238650343447) (lf 30238650343447)) (node (lf 96114251527134608588390430) (lf 7674566193072293806102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101305041) (lf 3424565)) (node (node (lf 14966579355) (lf 139649520484396) (lf 14966579355) (lf 14966579355)) (node (lf 7047028807) (lf 7305703376888051138596) (lf 7047028807) (lf 7047028807)) (lf 16712016103) (lf 3359091))) (node (node (node (lf 13221601413) (lf 1105960) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 936830094205911060) (lf 11745468587) (lf 11745468587)) (lf 5704933395) (lf 16712130793)) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 8560009907512451268628) (lf 3691421747) (lf 3691421747)) (lf 6241869909) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 936831191234363414) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 3227973)) (node (node (lf 106113677893777) (lf 16643981364) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979639883) (lf 936849888703545382) (lf 58829979639883) (lf 58829979639883)) (lf 129207784521898) (lf 3473789))) (node (node (node (lf 1138699) (lf 119855827861556) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 8559955859918876213260) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12544308438262509764628) (lf 14093884496544902529118)) (node (node (lf 1812111379) (lf 1053928081825431576) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 7453277320681902964756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701915) (lf 3440925)) (node (node (lf 10478164982626875818004) (lf 13422362664) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1459212463588810756) (lf 7453250302382673575962) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 61029808136231) (lf 3293521)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (node (lf 13624713357) (lf 891813893100847152) (lf 13624713357) (lf 13624713357)) (lf 140203773485231) (lf 9060024344)))) (node (node (node (node (lf 9518817198302440800260) (lf 774704900767711243) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 56628540137507) (lf 8634058127770183745620) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 1044943977549987910) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 11611119757) (lf 981890277923356683) (lf 11611119757) (lf 11611119757)) (node (lf 7449468971) (lf 891813890684928012) (lf 7449468971) (lf 7449468971)) (lf 14966907031) (lf 3219847)) (node (node (lf 46732801122309) (lf 1053958868151468056) (lf 46732801122309) (lf 46732801122309)) (node (lf 12013887643) (lf 7674755343157132083220) (lf 12013887643) (lf 12013887643)) (lf 1585320401457348688) (lf 3244331)) (node (node (lf 4228128799) (lf 8486457131592242069548) (lf 4228128799) (lf 4228128799)) (node (lf 13490512067) (lf 891800691847708704) (lf 13490512067) (lf 13490512067)) (lf 135805189808295) (lf 3539297))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 139652607492186) (lf 3288670247) (lf 3288670247)) (node (lf 1513254010252492816) (lf 8191291228506517274698) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 17114783975)) (node (node (lf 1695883) (lf 1117009264881107028) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 8191048004439824875540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 104576584816600607743361050) (lf 3195149)) (node (node (lf 1252030385236402194) (lf 8633850931400998748188) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 175926223028272) (lf 7231871356900223533078) (lf 175926223028272) (lf 175926223028272)) (lf 15101206689) (lf 3359031)) (node (node (lf 35736342749213) (lf 13422362676) (lf 35736342749213) (lf 35736342749213)) (node (lf 7047094345) (lf 7674728330355460833316) (lf 7047094345) (lf 7047094345)) (lf 1925227) (lf 3408249))) (node (node (node (lf 1237127) (lf 819749693805658123) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 5903624713299868942348) (lf 11745452195) (lf 11745452195)) (lf 14295916739) (lf 1153058410315186360)) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 828752501322055700) (lf 12282388643) (lf 12282388643)) (lf 6241820701) (lf 3293463)) (node (node (lf 10537361555) (lf 128653330300956) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 7453376400973216923670) (lf 13624713411) (lf 13624713411)) (lf 15638225061) (lf 3227975)) (node (node (lf 1008911880453079196) (lf 8265096208204882935862) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14698537163) (lf 891803990382592038) (lf 14698537163) (lf 14698537163)) (lf 69826438324327) (lf 3383707))) (node (node (node (lf 614411) (lf 1138740) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 7674521151578461880332) (lf 97318390292645) (lf 97318390292645)) (lf 14832804037) (lf 141304358887647)) (node (node (lf 10134659219) (lf 109955994943512) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 891813891221798932) (lf 135802102669479) (lf 135802102669479)) (lf 69825364451407) (lf 3178785)) (node (node (lf 88521223397525) (lf 1053958868151468072) (lf 88521223397525) (lf 88521223397525)) (node (lf 1614019) (lf 936849887898239002) (lf 1614019) (lf 1614019)) (lf 108203214782563297027211302) (lf 3424597)) (node (node (lf 15235080355) (lf 119859653066816) (lf 15235080355) (lf 15235080355)) (node (lf 14832771213) (lf 891809487940730928) (lf 14832771213) (lf 14832771213)) (lf 1144045712696787118) (lf 105562176487448)))) (node (node (node (node (lf 1335429) (lf 864776894657298443) (lf 1335429) (lf 1335429)) (node (lf 10847144912192706764834) (lf 126458065109076) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14966989007) (lf 999913478834339920) (lf 14966989007) (lf 14966989007)) (lf 958517)) (node (node (lf 647185) (lf 954873081225707592) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 7674728317161321299980) (lf 11879702699) (lf 11879702699)) (lf 2040021) (lf 3318163)) (node (node (lf 85771907383428) (lf 1053965465221333016) (lf 85771907383428) (lf 85771907383428)) (node (lf 11946770586) (lf 8560289130689348747284) (lf 11946770586) (lf 11946770586)) (lf 1585320401323032608) (lf 3440941)) (node (node (lf 6375596059) (lf 8265123224305089069100) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 8560181050895361425440) (lf 15503843527) (lf 15503843527)) (lf 9076843046387410583718) (lf 3441003))) (node (node (node (lf 565253) (lf 116553870016523) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 139653010145376) (lf 7046766629) (lf 7046766629)) (lf 15101206735) (lf 16577781943)) (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 6493974571253223391252) (lf 106114751766673) (lf 106114751766673)) (lf 122610245066907) (lf 3326221)) (node (node (lf 819742003734659206) (lf 100066027552796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695665) (lf 828759098526138390) (lf 141300197695665) (lf 141300197695665)) (lf 1859683) (lf 3309887)) (node (node (lf 53330676293661) (lf 1144030862041055284) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147973) (lf 7305676356389798494246) (lf 128106595147973) (lf 128106595147973)) (lf 109412288176133265261609002) (lf 3506553))) (node (node (node (lf 4899151889) (lf 1008900880973791243) (lf 4899151889) (lf 4899151889)) (node (lf 1417261) (lf 6493920523659648335884) (lf 1417261) (lf 1417261)) (lf 1728659) (lf 1007725)) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 8560027921910960783380) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 14832853149) (lf 3162395)) (node (node (lf 14698111123) (lf 1053936877918584872) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 7674755344256643710998) (lf 14161600707) (lf 14161600707)) (lf 15571108004) (lf 3457353)) (node (node (lf 1335331) (lf 8265123229802647207990) (lf 1335331) (lf 1335331)) (node (lf 15772377291) (lf 7674737338654227218470) (lf 15772377291) (lf 15772377291)) (lf 13503516619794991923246) (lf 9059893259))) (node (node (node (lf 1663115) (lf 900819990092513334) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 7453178237092054122508) (lf 792728653582860428) (lf 792728653582860428)) (lf 1827027) (lf 140754603131102)) (node (node (lf 10403111059) (lf 864785690750451736) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685277862) (lf 1044936278552674324) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15101321435) (lf 3326241)) (node (node (lf 121506572230797) (lf 14630469672) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490495621) (lf 828753601639006240) (lf 13490495621) (lf 13490495621)) (lf 135805726957799) (lf 3391835)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 120960239353996) (lf 7674737344151785357360) (lf 120960239353996) (lf 120960239353996)) (lf 974931) (lf 116557561364504))))) (node (node (node (node (node (lf 548869) (lf 126452897726488) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 123158724870216) (lf 11611185285) (lf 11611185285)) (node (lf 5436465223) (lf 127555697705022) (lf 5436465223) (lf 5436465223)) (lf 679987)) (node (node (lf 86321394720901) (lf 1035927978913873974) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 7305649320498383061004) (lf 1433647) (lf 1433647)) (lf 1826967) (lf 17249018081)) (node (node (lf 1220629) (lf 954863182198259736) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 7305793440084505690132) (lf 136902151184567) (lf 136902151184567)) (lf 17114587355) (lf 3227943)) (node (node (lf 990879889489084564) (lf 17046683688) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 7305703374689027883040) (lf 1630279) (lf 1630279)) (lf 128108608413863) (lf 3277151))) (node (node (node (lf 1204363) (lf 1008892084880637963) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 123159932829786) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 936857579513495614) (lf 14966972615) (lf 14966972615)) (lf 8523800679)) (node (node (lf 1187979) (lf 13422362635) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 7231799298206673846292) (lf 16040452263) (lf 16040452263)) (lf 16711950537) (lf 3178761)) (node (node (lf 116558702747780) (lf 16643981336) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823216672815) (lf 828750302432985110) (lf 69823216672815) (lf 69823216672815)) (lf 141302345490641) (lf 3309873)) (node (node (lf 10805829783) (lf 128654404042796) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 7231889378995314442276) (lf 4899528773) (lf 4899528773)) (lf 66527500754985) (lf 3309935))) (node (node (node (lf 4630683653) (lf 126452897726504) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9372063010803357253738) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728595) (lf 206716307161204)) (node (node (lf 139277) (lf 1144034160575987723) (lf 139277) (lf 139277)) (node (lf 105564995960976) (lf 7453205263087864905748) (lf 105564995960976) (lf 105564995960976)) (lf 990912328639266970) (lf 3293455)) (node (node (lf 1261025489527685140) (lf 109961632350236) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140750441808032) (lf 936849887629803542) (lf 140750441808032) (lf 140750441808032)) (lf 1859747) (lf 3522881)) (node (node (lf 87046201075363972919787536) (lf 15435874356) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638012101) (lf 882806693175001126) (lf 15638012101) (lf 15638012101)) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 1188989886728896516) (lf 116557292929076) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 59926672416805) (lf 7453151215494289850380) (lf 59926672416805) (lf 59926672416805)) (lf 12544308438262509879364) (lf 2097372)) (node (node (lf 936845490254913676) (lf 85764591550488) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638307581975) (lf 8191102047635353419796) (lf 34638307581975) (lf 34638307581975)) (lf 14832803997) (lf 3326235)) (node (node (lf 15944730714125) (lf 1008911876090232872) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 7453205266386399789082) (lf 1613893) (lf 1613893)) (lf 61029942616103) (lf 3178833)) (node (node (lf 6644097059) (lf 9371981917422762115126) (lf 6644097059) (lf 6644097059)) (node (lf 14832771275) (lf 7674737340853250474026) (lf 14832771275) (lf 14832771275)) (lf 131407411994831) (lf 85770966892568)))) (node (node (node (node (lf 286739) (lf 136348502523928) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 136352864600136) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 1071964475802632260) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 11611021453) (lf 1144014369970962486) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 828759097855049740) (lf 7449485359) (lf 7449485359)) (lf 14967005383) (lf 3162371)) (node (node (lf 46732801155093) (lf 12885426200) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 7674737328758622568468) (lf 16644513974) (lf 16644513974)) (lf 9371954918371161129118) (lf 3457321)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 1468229558448218178) (lf 909828290536620064) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 135805726941383) (lf 3440993))) (node (node (node (lf 1597587) (lf 1144000075715018763) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 9150639022727563657306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 8560226106682844512324) (lf 53331750412361) (lf 53331750412361)) (lf 16712130791)) (node (node (lf 1695889) (lf 981901273039798283) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 5903651739295679725588) (lf 35737416622121) (lf 35737416622121)) (lf 104576584825608357357961290) (lf 3293449)) (node (node (lf 10256632915856673923090) (lf 954848888546983964) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11732696719070564040734) (lf 7305649325995941199894) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15101304993) (lf 3473717)) (node (node (lf 14966579351) (lf 1008906378532012084) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 891813892295540772) (lf 57729796874309) (lf 57729796874309)) (lf 15638257865) (lf 3391859))) (node (node (node (lf 11074183301) (lf 1138728) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 936830094608564244) (lf 11611234467) (lf 11611234467)) (lf 6107586627) (lf 17249018089)) (node (node (lf 270353) (lf 1117015860944044043) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 8781370836397368541204) (lf 3557187619) (lf 3557187619)) (lf 6241869853) (lf 3211543)) (node (node (lf 10404368998033136959498) (lf 8634085118581622439964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 7305793441184017317910) (lf 5033730115) (lf 5033730115)) (lf 15772442819) (lf 3342661)) (node (node (lf 123708011454621) (lf 17046683700) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175256455500754599946) (lf 999900283486847014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1071985919098699946) (lf 3506557))) (node (node (node (lf 106507) (lf 119852807651339) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 8781316788803793485836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14295916741) (lf 14093884496544902529086)) (node (node (lf 1812127763) (lf 10469212184) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 7674638249566820237332) (lf 101717107957927) (lf 101717107957927)) (lf 53332690034719) (lf 3473693)) (node (node (lf 10478164982626875817996) (lf 981901273039798312) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490495683) (lf 7305703371390492999706) (lf 13490495683) (lf 13490495683)) (lf 65427854647335) (lf 3342673)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 14832722061) (lf 909828291610361904) (lf 14832722061) (lf 14832722061)) (lf 1144045712696983758) (lf 9060122648)))) (node (node (node (node (lf 1106053) (lf 85770967089180) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 1071965575314260038) (lf 7449862223) (lf 7449862223)) (lf 135255098540210)) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 909828289194442764) (lf 4228243495) (lf 4228243495)) (lf 1108007568218308758) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 14227767320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1458346) (lf 8191264177221939052564) (lf 1458346) (lf 1458346)) (lf 1585320401457348640) (lf 3260715)) (node (node (lf 6375612447) (lf 8634031084182186917932) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 7305793446681575456800) (lf 127007486189767) (lf 127007486189767)) (lf 9076870068535266394310) (lf 3457383))) (node (node (node (lf 106501) (lf 105562176487464) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 126458870415456) (lf 7046766631) (lf 7046766631)) (lf 1513262256791076880) (lf 2089207)) (node (node (lf 1302663) (lf 1144030862645379156) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 6051252713483388846100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 104576584825607806998102042) (lf 3244301)) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028256) (lf 7305658333195195957270) (lf 175926223028256) (lf 175926223028256)) (lf 17248821409) (lf 3162431)) (node (node (lf 35736342732825) (lf 1035944469373550644) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101532530700077023300) (lf 7674737337554715590692) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 61030211084363) (lf 3424633))) (node (node (node (lf 1368199) (lf 900814488306286603) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 6051198665889813790732) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 1040507)) (node (node (lf 5436088337) (lf 15436177510) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 7305649324896429572116) (lf 12282388627) (lf 12282388627)) (lf 15101305051) (lf 3326231)) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 7674737329858134196246) (lf 14161584323) (lf 14161584323)) (lf 15235326117) (lf 3260743)) (node (node (lf 8265006124671624773776) (lf 8486457137089800208438) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15772278987) (lf 7305793449980110340134) (lf 15772278987) (lf 15772278987)) (lf 61030076833839) (lf 3408255))) (node (node (node (lf 1155211) (lf 136348502523956) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 6272586616372495335436) (lf 97318390292621) (lf 97318390292621)) (lf 14832803989) (lf 140204310388959)) (node (node (lf 10403094675) (lf 116553870016536) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 909828289731313684) (lf 100617327796375) (lf 100617327796375)) (lf 69825364451359) (lf 3211553)) (node (node (lf 88521223397517) (lf 14227767336) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 7305793443383040573466) (lf 14295802051) (lf 14295802051)) (lf 131407277777123) (lf 3490133)) (node (node (lf 12013887651) (lf 8634085138372831739968) (lf 12013887651) (lf 12013887651)) (node (lf 14832672909) (lf 7305793455477668479024) (lf 14832672909) (lf 14832672909)) (lf 1144045712428351662) (lf 109960223064088)))) (node (node (node (node (lf 1597573) (lf 954848891969896476) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109426215) (lf 128657088397396) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040730831) (lf 1044949475108126800) (lf 16040730831) (lf 16040730831)) (lf 2023543)) (node (node (lf 253963) (lf 1008916276754251848) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 7674737324360576057356) (lf 11879702695) (lf 11879702695)) (lf 1843401) (lf 3326211)) (node (node (lf 954848892909928580) (lf 15033171992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11946770586) (lf 7231817313704694988822) (lf 11946770586) (lf 11946770586)) (lf 123710025212113) (lf 3457325)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 8560226086891635212320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9076870068535266164902) (lf 3457387))) (node (node (node (lf 1409392645) (lf 116557561364520) (lf 1409392645) (lf 1409392645)) (node (lf 7046832169) (lf 136354877866086) (lf 7046832169) (lf 7046832169)) (lf 15101206729) (lf 2023607)) (node (node (lf 1695903) (lf 14630469643) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 828750302298767380) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610245001371) (lf 3162383)) (node (node (lf 18143619768341) (lf 9371765730346996776988) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197695649) (lf 7231916392896497319958) (lf 141300197695649) (lf 141300197695649)) (lf 7181492323) (lf 3350935)) (node (node (lf 53330676293657) (lf 1008926169741606964) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399367) (lf 828759099599880230) (lf 14027399367) (lf 14027399367)) (lf 109412288176132714901618730) (lf 3539321))) (node (node (node (lf 4899282961) (lf 11543085067) (lf 4899282961) (lf 4899282961)) (node (lf 26941055131685) (lf 828743704692031500) (lf 26941055131685) (lf 26941055131685)) (lf 14698569923) (lf 1007709)) (node (node (lf 14026940557) (lf 16643981323) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 6494001592850987663380) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15101305045) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 11543085096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 8560226081394077073430) (lf 15235342531) (lf 15235342531)) (lf 15168209060) (lf 3162443)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 8560181054193896308774) (lf 129207314800843) (lf 129207314800843)) (lf 13503584176538449985582) (lf 9060024331))) (node (node (node (lf 1155085) (lf 954863185621057590) (lf 1155085) (lf 1155085)) (node (lf 96768634470564) (lf 828750301761896460) (lf 96768634470564) (lf 96768634470564)) (lf 1728711) (lf 140204243271902)) (node (node (lf 12013723795) (lf 1053936877918584856) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 1071957876316946452) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 140202833862875) (lf 3227941)) (node (node (lf 88521223348365) (lf 1117012562409111592) (lf 88521223348365) (lf 88521223348365)) (node (lf 1745093) (lf 7305658338692754096160) (lf 1745093) (lf 1745093)) (lf 131407277777095) (lf 3440987)) (node (node (lf 29140078370853) (lf 139650862661696) (lf 29140078370853) (lf 29140078370853)) (node (lf 120959836651660) (lf 8560181059691454447664) (lf 120959836651660) (lf 120959836651660)) (lf 974899) (lf 119855827861528))))))
set_option maxRecDepth 524288 in
private def p29830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0e05286c30f621b446b2812e9b5f0eac21a4dad866607026d5c07319d11d5605286c30f621d546bd4da98ea21a9a6d3c0750d423602360c0a50ec21b026d2c42b092d33b667680a499730a4465c4da381ca367a6d0c7530ec31f0c3b04d9f80f60a7406146bf814a1afc3e086a700ce001465d4d9d81c2074a6cdc0a50d7e1b0c3e087b10d4e1d546ccc0651b2f001c1c543e380fa0f8a6cac057053e030a6c9c3b10865362e0cd80711b1536460578d8f81820b0a6c6c2e70e15362e07782e719d1362605286c30f621d5467f4d799af20f8a6c3c03701091b1e05286c70f121e9c2f04d85815e0b1a6c1c6ab0e29357e068840d1abd360620283511aff0eac1c64d759aea02926bec767086935ee1d583909af300940614d77854a17d26bac6c31ae71aac0334d5b817e02ac6ad4d718a6a1112364c6c9014935be335832e9adb09741614d6b828604c26b4c0ab1acf02f416143d38b760f4a6b2c2e5044d358e28985389ac31aac3b54d5f847e0eb434c4d3b828634ea6aec6bf014932ee65d821a8f5f1f243d786089ab714d41df84449ab308cc01d80629aaf1aac3924d558286033c11a828b0e15354e01e83b300c9354619982b69a9f144c21c4cc3831e02ac05e866b065a0cc4163470b99f61e243858219001e00146614cfb8d5e1b5467d4ced99da087a6a6c1430265352e335832c8e771e9439d4ccd814a33340e34d4999e21b82669c015014a334c34947198f121c626a3c0c108891d363d8874c8eb71cfc3ad4ce599ca02926a2c04b04f2350e0f5820899ab029466a814a8a73029421c85390d7d350669883389a7f1aac35b4cb180ae32c2122c0730489349630c8d249a7b0ac419c4d3b819e064c0e0812f19e21be238bc7a50e2d34be06e8d2e9a7303841634d378ede1cfc35e427b81ba09ec15f4d3581c234ce14f82c69a2301dc06e827b1a2134c63db87428d3b1a743b74d2f84f60b0a696c29f044d19163228d2b8cc61ed43e487c69a531cbc387c7ab0e1d191e30c8449099a191a352c6a50eed32c614f8cb09a4f31f428b4d258c421912659c7d70efb1f243be47b999e21c523dbc7b90f6d31c636380a48ee71f243b947118e2231c41594ca381b632ca3e9c7d50fa6328a691c41f018534860f482088e27029466987129a3f1f043884d1d86620ada68dc1e30ada0882383c7b10e0d346637c86ab8f621aaa68ac2351a29345e071853503b11c8e38987230569345601c80628d6b1f0c35a4d13996e0ad23e6c6090cc61f343d64d118096025a687c7c30e2533b667687069a1b06440b280a50106339635f87c10d651c0e065826505691a863ad869d814a1a8436446918e061c2c348869d0d4e1d646724d0b8d86029234cc0a50d7e1b0c34886990d4e1d54672cce500cd34261a68d07814a0e343618d058f621d52681c70b0f121d62680c1e3043533fe2b68cfd86a20e4a67dc063000604ba67cc081056633de35a87238f861c8a67ac07d19e710640614cef99de0292675cceb014933c63d886d099df1b44676c7b10d8533ae3628c67025d33a605286c319cf1a6436881348e4f1a743934ce5800e0e32659c07702fe32ca366c7c10d99338e01d80cf028633860318cb5814a32d43534cdf8f4a1b8a65fccbf0e0533760cc812e99b71f0438146df8f861b7a3a8c7c10ea1336605286c319af1a643aa838a99ab1b7c669c7c30d811a560a686df0d2a334636080a4999f1bd40e14ccd996a1bd2665c0ef199302943618cc78d321b440984cc581ea04f2369c6d30f4a1c22661c12f00c633063668cbf8f821a9a630c07d18c132f634e870a8f371f243cd4cbb8e16029434e86c69973078c10c4cb7814a1c8465ac7c10d7d32ce0248096996307a41134caf88f2048a656c6210cde30fc3214cab803e00c410447c58f8a198a654c1f303ea185a643c4e9190d191e23487770c8e1a9635287bc994f134c0dc8516994b02342004ca38c423262650c7b50e571f2439546a38f6e1a8c3a18334993f07bc01946718c5219c264ec1bf066d1cd63ea873499371dcc3e4878c9933195c338472d8e5a0cdc351874298c70b7c3318c630e59325e1cd8364992b186432347758f721dd23bdc77b0faa1ba2649c62d0cf51b6e35286da99231f543bd4c8f86320c6c16c825a991b1bb4645c7b90e5932260fc82a504b5321e0e6808d03113216151825a990713941bf83f89903136c1ee83f898ff145463ec7b70f721e3a63dc6810ca931e60f681eb063931de24a848f020931d607c811c98e701f4210835b07c531c63e087208e6f1f0439b4c6f8d0a199a636c0af017e074a635c0590c760e7a634c75718cf1e943694583873e15e42c1861698cb02d405d803298c71ee43e541ef83da07bc30b4c6188460f8a62fc6530951317627083fc98b7101421b47858f821e1262cc0f5023d076e270840083ab076c05581d498af14a462ac41d0889314e16380bd03ad314607082c4989f0384626c33b058d14e63e087668a630a842fb45278a7214c4333451f8a4e147c3334c4b883601641dc8353073d31260d48529083a143a623c4e90ccd1f363ea87c484df09bc331871f0f561f32622c4e10ccd310e32d84f5096e10443364c418b2630da61fc7b3187b1f543e94c3b8206057a61cc6190c4a191a22bc45508ae00ca61bc1f1054608ba321c6190c85) (ReplayFast.packedGroup 6 0x3ac61bf847a9d5f0a9c2fc4ead8c7e125a755c63f05fd3aa62e984eb0cd90bae166832105d53a9e1bf855e9d4b0f7471b4ea389d6130a750c5430b913a7e0e783449d3b136c1ee84c09d3713740ac84c29d33151c0194e9789da12ca74ac7770f7a3252749c07100ea3994224877f1d231dd42344e8f8c423252746c37908013a2e21a8e8986d61d2c3b44e878f6a3252742c4db0ccd3a0e3c6878f0ee61edc23485fd19293a0608d847a9cff151c2a280329cd3134c7344e7d88d2119c0838367031a10040d9842d0a3939ee22984c09cf3056473bc459098539962668e649ceb34c419b4171822605c2739c2530b9539c612983169cdf07ac12d4e6d8cfa19ec18b82a5085617ca735cd2b192939a6038806f037a05ba733c68b0ccd399622484b49cc718dc33f4e618eb2341465e8d0b0016086a72fc07508221e4a72ec07701b6030a72dc01b0411396626d84c683af038c0eb4e5786a20eb472ac38d1ca736a40334d658352038c6b24e518f9631a409a4e4f8d9a1aca726c1690101392e14683330655392601e80d1047e0ecc0334e478a921722722c28d066631c439e832a9c87032c0218ce49c83138c0c64e3f807a0e9c1c68e3d9b52019271dc50508b2130225ec4bd18751bde04086f7038538e60cf82e7025d38de22c84d709fa130271ac0cd00860212391c25f0e4538ce328866686070a440f182e70605149e717817f0a4e0752718c3c91ad537562a88dd49c5f05fc024812709ca38a2716c4e70ccd0d761af835d0c2d38ae3ad838a99ab01cc1498cd48d8b01cc14986c4997f32fc10d4e278306389c714c3410ccd389e04a82c89c4b106c1cf4e238246139c0c447b98f72092a710c449095d387e076814a9be7077c6ac8cbf043108766f9821c9c3b03941634e1b877a0e7a70cc4090f25385e29481d88f4f1e9c016811c9c2b18dc34185030cf9384e01b83b11c230194707cd3f01053836358876f0871382e2a1855a9c130a8415f4e0785420b0a702c4ab029d075e29481d69c0713943334e018336052a6ffc2d3063937f62a485cc9bf70d341c54df9838637de04186f78d6a1bda6fac5430b9937ce68183908d971b2c35b4d199a32070a6f8c2dd0e561d0419a469b8262319c34d4db99b721a9a6cbc7930d921a9c3ad8d9700cd333e3c98cce9bdf1e4c6be4ded8a4211126f5cc79041137a63c485de8dc7052c371824a9bcf10a46f2c353073d378e1a6838c9bc3066407781309bbb10a40614db98d9a1ec26d9c719048d1c46039825f03c21c42391c28903c21c8c1234daf86b20d5c30b4da780c6330466e4d938d9a04c267cc0cb0082099467c4d8b8e12319c09a4d8781ea37726bfc14319b935ae32985b29abf18fc17e430399721c14687824a85f70bec30783029abb087c681838c9aab03bc09a46c380ae1b0a34ac0750d291c46144871099f301bc67c4ce580de3392686c0c91a19160e02c85829aa303646d74cfd80ea357a671c40d1b4d32b60c98ce298a7034c6c947d58812353a3e8c28d1aa10f4e03a83d28f9f0a5c6c547cb881e33f23e4c0e118a51f0e0c98db88f8301646d947b1832635aa3d6c1931aa91eae2038d7e8f5301bc6c347a7809e08223d2c657195919c632b86708b7f19642df45bd8cb216f225bc65b096d12ce32d84b2895f196c257414b80e2052a042c06f0109091e0398246829b01c40a6414f80e2053a040c06f01010f4603a83d0879f01d41e7408380de020a170c61d05c10b7e30e82de85c71874171446b8c3611aa236c61b08d911a630d846885bb187416e424b80e6092a336c6570cd912d632d84b48963196c25846498c321922233c61b08cd19be32b866e849301cc12447a18f921eb238dc7c90e351bae3e486ea8d2f1ec434b46ff8f621bfa365c7b10d951e4e3e08d5c8d1f1f04347475f8f821e823a4c7c10ebd1d1e3a487468e671d2439946f38e921bca3c8c7930f211e063c987808eef1e4c3bb46f18f261bc23cfc7ab0f3d1e5e3d587968ebb1eac3ae46098faa18223ccc7d50f311cfe39f87a88f171cfc3c5476f8e7e1dba3a7c73f0e9d1e263c487a68e031e2438047878f4a1e1a37dc7a50df51a4e3e186928e971f0c3a546638fa2198a3e3c7cf0cc51eb63e386628d3f1f2c33146098f5a182200ac69f00291a6e34d80148d2f1a5c00a46938d260052347c68f0029377e0cd8293065533760778cdc9bbb013c08e4dd78322375a696c0571a59322603d8c88990b01ec6424ddb809e31d262bc0e318ad310602b8c40844f015c113422f80ae08ba115c057045508a602b8228845b015c116425b80f6096a1cfc059073d04f602a813c812f01dc04b4c3b80f230ea0afc07902bd30de02b8c369bb31a0c33347118e22091a662c0551989375e03880ed02c6052a6eac54f00650aa62f682a89ba71cbc38fc7ab0e3d34560688d149ba31a2c6224dcf80aa069c09e4dcd851a035419982b29b971cf41974dc9874235c26e3c1a90a4a074a6e2c477024d370e287871788b2131a371c7170dc5370667d873d8f121cf26dfc66506851d9639f87649b7b1acc36ec7c10db936ee03780cb04ca01040404db981d604fc0974db7850603741634db580f206b46d8471380ae069c179813c8d8b1c4c12540a58d8a02926d9c0e50836030a6d8c0e51acb10740614ce599ca0212368c2a1058d)) (q (ReplayFast.packedGroup 6 0x1aa2403c3b1169d04b6404805700aa201c32982fb0259221e02a8aa4825b12744038887158104ae096812b19a532fe1d583b11811221e443884c9583201c329805700aa008c00b8b330282048c5704aa38d4e1d441c548079142128c40348a18c660c1c65f48078d121fd44508aa30756016402b8055076a01845ef880716b52a8e3188654914321f4560805700aa008c00b8631093a22744328123021e22845514ac180ae015401180170c62127465f889d10722194091810f11422ba411f814315be0cec56048a19072084c7bc88a097c3043c2364bc3859a37c2443c5ad110d2e7e1a68e3e91a7016402b8ba304722f02443c8890426234a418c14110111fd63fa8809094620c44434aa5973e050c0a28aa4973f2afc0a08b2696c3362c1104b3b8046005c0914831817602dc2878831167619447424831816e127424280a90046005c0ec8f7110622d840918af896c3015441bc141168d20c63298307106e20c441c4887893a128c4438f7118392cee05d80a9088a3dea443c4a3101218c402c8055092e184402b86530b3a221c59d8023002e048c5b08b038282050c5654887967602dc0548023002e0764183812300b22d840a08b03163a2c441738569110d2d8602c805516c22d641d6823710712cee02b80550046005c59d814102462b9a3edc3210ce20cd43a387da960b13740ac8186913f1cac16f4891913e1fdc0df88909067050c0a28aaa8feb3dfc32984a30fea20e4419849d106320c43f680590046005c41d8123021e2c3c1d68b1a9067128c7b84807860e20cc3f686530046005c0a082e7093a048c58247f59efe194c25187f5060e18b405d80a9100e111441b4b8189d2074a41bcf7900ae0154030887d1142084c5f08b39047e050c5e1833b1701201e31680570fee1fcc7b88f8d1ef22f8410988068feb1a0441b8b9f0fea3e2c40181bd188e1f9a7c6c05900ae0eb411b8bdc9f1706fc030889e8feb224403087f4973f02dc05481d9017611145c04837816e02a40ec80590fda210c41c8837037e3dc45cd83ad173d3d2e05c80a9058d3d267a48f4a9f1313743334f8780ae2b3411b8ab89f0b015c02a8f8385a60c125c0c057170208dc5cf4f7f8946015c02a82fb1efd3e0602b8bbf04722e825d5c23504662eaa7bfc0bb0152015c02a8445168e2f3460282e70fe620cc030887c9efb08d43f64f7b80aa2d1c0a18b909ef3016402b8f778a8216727bac05904662eba7b9c059046a2fb27b8c0bb015211126ccc6ad0eae0eac6cc4e4b832a392a7b7ccc102653db61458cba8d231a4410d4f6b85a60c626dec0cd033a059c25680831b7a3d7a6b9c4331ae61daa7b4c74d0ec53d9e632839e9ecb10a41cf4f638b0e3c127b0c0bf015e07627afc0ed02ce05327aec6390cf53d6e14780cb1a153d6665482269adf068c14d8d6e9aab06646aa4f5788b60d8c30b4f55852208827a9c19f02693d4626d83d51c753d3e1c2804f0abd3d3673a86489e971f9c3fc81130fdd3d267a48817021e207a7a4c10d0216219a7a3c057045200a4061416f8ef605ba7a2c4511e8718fc30b45fd8bfa17fc791453b89c614ea7a0c6391e353cfe22c84c11d82125a79ec3dd07fd3cb62a08f2c9e77132c27684ae9e7302541404f3786e20df40194f3586420cda6fec07d00f637f2799cbc7074e2f22798cbbb179616ec5e94f2f8a820e642ce462f8c5e32fe344865497d332fc0334b3d967a2efc1738be89e5b16bc2ad4f2b86a2334a794c029044d3c9e27483fc9e432afc558816514bd21ae16f87330f7e3252411c2cd02160b7a40dc2cd05bd1ff603b807909c6073c0c447f180fa01e426c8f208fd71fac40d87f102261ff240dc10d021621aa3f5c7eb1036043c4114ac195722a841738ac09e4b11242344f2388d2388e16f81858e661de200cc077004e006403c8e2303093c8622984c69e3f006401482089e3b00dc0314f1b8d0a19f278cc2810166029c1634e57881a395a78bc5410c2d3c5622283fc9e2713b4258471780fa01e438b4e919d221a7a75ecebd08cd3c4615181f104513c3e6a98f0d998204ba785c29f1e0909ae30e872b0f4209ac1714f0983ee07e430b4f0780e60a246384f0583d208a2347c1df0d1d386e1a98e1a9e07038419d82be99ff104467f4f018ada0e4277fc3e309b639da77ec075081e1e4a77dc23f17a13be614b81a31a15080611981df04013bde313866e9deb03840d480c29de70a7416147d38fa61eca778c6191a5630e271ece3d071500563b280149ddf038c06d8a689ca7394c1c84eed8b761c8a775c03701053ba625683ce9dcf013c0914ee58b2608ba6b0cd6108693b8e069840519913b862dd85de9dbf172c6394edd87ca299a76dc0eb01de294a6c1cd8304893b6602980329daf152c31e86169dab0af4047828083c30a240f0825f048d3b4e20a856507193b062108ec09da32ab42418aa899df064c67781328f1f134428a878d0f1e1dcc3db846d08d20e942fe86428b7b16f4164c243062d0b0616480ad05813b3e64587429d9b0d140c086669d970b4c18b4ec989d202540c64ec78a2e1e443ec4ec58d12199a761c6210c8d0486093801b02413b061ad839e9d7f0b3439982dc9d7b1ddc3e34ebb89da3ae626585169d6f114c23d4eb589b60254759c15903153aa626d86210a860f742608ea90b91) (ReplayFast.packedGroup 6 0x2d4c1c4cf83088903c63298ad880b7008c00b8caf15522b5c07884e100b60eb457b8b1a80b72ab432981e715522b5c078847503421384209805716060e243e583f307da2b945278a4d15de2c5403a835100b51f2e02b8a6914b229741f2853514ce295403a81431e490e2627084750342194c5818aab07ca14d4063803700de068420983a100ae16cc2ac85630f962ad4030814315720e2455b4ab580ae3c9456882390fd91f2e02b8adf157a2bb456981430f9636a46ac4aab956a2bba23ac4e100aa2bdc55540f195ae079c5548413155a0e8402b8055075a2b8c3298f7115562b945278a4d034211d453483f707da2c541a88b0315de01d402dc28b046a03441d68f251a16016c68280f10726003c10a8ce888eb0e847b88ab515de11d4581cf4b16030cf4333447588ea317a55ac0c7006e015c572823507122ad2571c0bb01523e6a56bc3ab15511a7634e84369553079c02c8f9316062c3c02c83b516263e9402a8aa903421024069805715c62c3468587070ab22b5c11981df04320b9c5804fa580ae0164571829716012c3602c806f00ea29941f68b0c9f47016402a86110c16125a7c9c8511f0714b457bc5330ccd2ac639982e2955b2ab47c98b3a955b3e0c1d083e503ce02ec0548af7088a14d44438e37155a1ffc2568ab09f273e0c1d08f929f4314d47b84f93817602a424c84449f073e0c5818af89f070eac02c8b0315e91a9635284669edb02dc054818103a532863218ca105bd3c96068823505161e4c66486a70006018a6f9c33b1c3934060f18cba97f30a446804bd9846637ca5dacb9d01a2016402b8ba3151600ec13287a91a7e018a5cec2ab046a234a58ec19f1b191f4e3e98d2487130a2c0ef826519ca02141c486b70e0e086a58cc1591ed52c5e31c8f848a07133479241e783ce2b6c2814b0b972e0eac5cc4b0388f22cea56dc49916752b661d085b2959718fc7c14ab38bfe0b7a421c7b50e56206a2cfc2e7184d079e0f385038b3e210a0f3c1e700b22acc58783b50762016402a8aa916221494562814316262bd4329880f09321fe428184fd10221ffc69284cd0f6a1dcc2364ab380b2079c588852110a1079e1d080bb01520eac1d681e7163637b458e41e78b3e0e840f38f71074e0eac5598b089087200c030884295672acc55ac55915b12ace02b8ae50466210a0f3c3a70756079a556c0b70046057c1f98e4083cf015c02a81e716322b9c5568b0b0a6a14cc2ac8acb16060f9456d80cf1ab21f7471b8b170076077c354889d06a22ad4077869283cf015c02a84fd0a422aac5728b090ab214942918ad9113a2b2455980cf106603bc6dc8d5883cb079c0f28608953b190c30487b28b3f14442cf478f8eae34146338d0b001204c22b7c5410ab903ce2d985410abd03c61458cd118e23db43498cbd0ade15ac07880f30432182409587b30c86203a2cfcb65074204b402b80551f26167c5ce878f1f420e9c54e8f7117b22ed45a94a9d825a2e7405d80b9016e02a402b844517322f646278f9703a605fc1198bf9066205847d18a9c9f4302ec05c80b70152016402b8fa1088a2f745cd8233189e3e5c0e9817f17fa0cc40b08a9f1f470a2c67c4fa1817602a402c805700aa11145ee8b57176b08cc0a187ec8f1f167c1d0812d1f2612a423b8b65017602a402c805700aa1e3c1d3830f06260b94333833d067e11145ee8b5717361eb45fe478f8b3e0e840968b9d16ca02ec0548bb5074204b47c984a90f1e15541878f9f85a63d125dac44517693e7614b8d8c8f1f167c5b283a10f1e3e741d9812d017602a402c8b9d088a30aa7cec3a1017602a402c844518651e3e5b283a1017602a41d383ad0f1e1114617478f8b3e0e840968b9c8b3f2d941d080bb01521e3c2cf83ad1f37111458d4f998e560b8a2cfcb65074202ec05480591f31166e2cf860b0b351e3e5b283a1017602a402c878f1f331114587478f96ca0e841d38f7116120dfc3c74f97816e02a40ec478f87420e9c7b88b0900ae2b94096855915b208cc3c74f9396ca0e8405d80a91f26111457c4f959ee23e027c9cb65074204b405d80a900b212a423c84451f013e460418a949f033044768c3a7181521461d08f7090772eac7c0478f90a21e3c41d4b65874204b402c83ab1da232fc5b28b9d15e92d961d580591da201544188b44822f05a408b4a7b94f62d940b38a8294f705a40b18a7a9da30ec41d583a1025a016402a88091da23e445ce8b4f02862e5a7c8c0b70152074c0ec81811f1f0cfc3334f8b98461f3c5bb4ed18756202402a8ed11efe02dc05481d9067e074c1d0812d1c5a12a2768c14502863b427bfc05900aa3dee595814115893ac622884e51d613dce310866c9c7f0f742e44cd3812a1002665c6a107252e7623c84a897130d441e74b278332332a44ec0b70046311c0af47f58f6a1cac16e46cb816e02a40ec8886822f020c3658116825b1fd4096889d0ca62c9c05c80a900b2015c1d58bc9109a0b1c7b94b27913a1934329805700aa2c9c1698300964f128c05b812d0152076444e865300ae0154448887d16fa2c9c1738b88913b04b43fa88090946127405b80a903b22e740118017024602dc05481d9112222744328cd3107137c626885169b17004c0028e5499a7043c7c34b9d80b201541da83ab16b6050c5ce4c7b8c5a31ea560c36b0e96))) (q (q (ReplayFast.packedGroup 6 0x3012186c42f1f26016c02a86a70d9a01741d58b91168e09ee0c9820181d604c20dac1a10261017602e805b00aa01645a2814101d60e840da8fa11822034c100852504f5080602e805b00aa01645a2814101d60e840da8fa11822034c100827b98260684204805500b22d1402b8bc905f6300414b82e70fc633aa100c05900ba0e840da8fa1182213ac5b2405d874211bc02d81b504f6016402a8fa10b3e194c2ac88d30d76050402e8b5716822cbc5a5820114e6201c401817701da2c82100c05500b2015c0a08b37007202a40378265061a05840858dc704022d6437f84091df10c360ef828b19f21f7419886b70e0e0864172830c9007015402c8057166e0a2c1d08fa116ae201c0bb88031642337c038819b014a10141f68b54900f02dc05481d103a614bc733480380aa01640b081771c022c823eec26501011aee02d81b504f60e8402c846f1f42167c2ac88d30072015435d80d300c61a9c36687dd1efa2d040758e3917e91f761d080591f42167c2ac827b0072015c5e0805500b2015c59b80d30fba234c03186a717aa0a340cf8793080a2ed41f68bda8d7706d41d080591f4209ec02b8bdd1efa2ff22cfc27b0b3e05042cf805900ae1aec5ef8c3317fe30a414580d3046a2c7235dc05900ae0ed47c68bdd17fa309c14580d11639167e02c805516ae0ed45ad446f836a016c217883100b201544038b56885f0e847d042bf857e0ec41d98c32857f30ac1da8c2c84f70cec7a541b580b601640da8b8d04f62e1c15f805916060fd41fb8b9707622e6a15fc0591506031c02a8b2b01d6015c5bf81071efe02e40548b95033e0a5c1738e391b1a1b54119873d16f60cac19882bf04ba09d45c1805700b22dfc0f18291018e091438c86bb0f5109ee02d805900aa06d459580eb00ae2dfc0838f7f1a2a1a9c3668e39172906d602d805900ae015406781451f2606d413d842f0142064c59b8b5716822a2c68a86b10ede10da217c05b028a016402b8055085e2f745ab8bfd01d611ba217c05b028a033c01c805900ae0ec41da8a8b03861be4355806311a610bc68a8bd70ab22f7a217c05917ee15645ff427b836a033c02d803900b2041c05c805700aa10bc2cf8a8b14f62f245a28803032629342718e411eea399c13d4a8b8a222ad253dc42f09d22c0a2cfc1b51f26016c02c805700aa2f745ab80eb1e960cc42cf8d3a885f06d402d81450fcd06d67c9805b028a033c054805900ae015400b816102d206d45ee8b57153e064c04b825d085e344413b8bb717ce35640ef82911b0510be02a805916ae015c5ee8bfd15da08d46c68c26836b016c0b48161028a033c02c80a900ae015400b83b1085e2d1459b8a73169e025c1fb83ed04ba2c0c5aa8b4115da01d42028d15046a1a9c35787930e4e06d4159442f8046058405b805b076229ec0af8169028a016402b80eb032610bc5e48a8b17ae136c58183ed17822f6c03a8405152a2ab44698ba317aa0a346564a9580b2015c5ed807509b62c0c5e08bbd05123b8a217c05b01d602dc0b08023076229ec0af8169028a01642178a9509b62c0c548846f9b723452217c0b70046057c02c805b09b610bc5718803197e199c7a4852307da11bc2604ae389b62c0a217c42f15da064c1d88145019e01641f68bf7046a3634611442f95da02dc011815f09b6064c0a280cf00b2199c57b8ae3081210bc2028c310a46232257bc07517f608d46c68c2495db0164145829717e92b8e0548017012e09740c980eb028a033c01c80590f26334467586a71a1e018c68a88d3041e2ab41228be494f7058c0a280cf00b2015c02a8a7b16d62dcc5908b7703260fdc1f68b79160601d42028b6f1a2a0a2c65a48039f26016c0a2805918222ad44014adb99e203ac3e1820f0d2d2b6669f8d1491a72e7402c88d304662eb256bc0eb198d2ad62898b64955705a45554aad8152005c13c8096955703240414aa9808e36f2553c1691bf1045e01f80c9022d21462ad84f98c2211ea0f3c4a901e31394228847a80b7016c7c1885100b7016c1d983b101e2079c27583a100b2304458784f91865293e17387ac949b050c68c806289f3194c02c80550046005c09184710b66113631d8496876f0994042405b81e2016c0f38059160e0edc61583b509f211345cb87cb8a5e1d7629b8666889b0164615840900aa2d3c0a1844c89f30164615840901a601545a784f91616144c0a1880289f3016402b8bd700aa2d3c05b80a903a605d47c543b7874202ec054844500b2016c078805717ae01545a78535172e050c1db82370fd911ae2a0855a876f016c078805900aa2d3c29a8b97028610b46048c2d076e194c3ae880f0f761922078c46b07560e9c02d84f908d603c41d3805b00aa14d43e58aa702862b0a3e5cadb08d511d61458d0c88d703c41d583a700b60e8402a847508d61f2c0a18f7116a51f2e05b80a91ee22e647b68f8f03b111d61d080591f2903c61d683ab074e079c02d83a1017602a402c847501e23e042228413089913e656d8b0888d73dc458440f183ce0e8402d83a707560eb423a8413017602a422684451612016c1d383ab075a02ec05483a103ce104c23a844d088a30bc27587cb01e111360d085110942126440787f90c921ed43b9846b089a112409884f90f161b5a3e5c05900aa18ec24b8471167511d605d80a900aa) (ReplayFast.packedGroup 6 0x11a25e0c54717813b5e26684d114491f663ec8ebf8baa189c3364e87889237ba3d7c2cd0f5e3a1a4dfc4cd09a226fa75ec10f184d3a660de872c9d2f00b412d4e9389aa3662740ce2308d939f6319830705f939e60ff89749cd70b3431586089ca315842ae83831d31393630a83189c27184c18c4e018c7e3c5a6f7c61b1d791fd63fa8c389b9b1f0c5714dbd83660ce233cc62d0cf136e616682dc95632ac43314d9b9d7e198a6ccc113184f17f4613472d86421cb26c6c46102ba130a6c5c60f0631360e03f82849ae718e433e4d598c3a39aa6a8c2d31dad3526583867c8feb0b343fa4d418a8234ee31d86169a5710642224d1b97fa325268cc119006534561f18419080134360de88ec99f318dc30b4ce389ca0e047404b6b8d022daa455c05b11552ec61908bb09147016c4514cd581e61582669c6190c3a21da663c02f003e048a61fcc3f0c910b8616682e0996b11040614c7d821e0b7a012c02518f932be34386669927350464a4c89821e191a642c60705b919be31483210cdd31f605d83e298bf0d8c1f14c3f89d21ed43de87730f2239f254ec6590a7e188c54e4c318c7219fa0fcc1f903d61572616c3791e5930ae17f8c29835603f40af4c27992a2d7e3da872b0ee62d7a612c0e30889308e3fa86488e5b1cb440d4ab38f421a7c3da8c8b1566190a60dc4251eae0f8a609c1bd02e511ae2d6846a981317545044c078baa28da602c5d5143930061b0802f0c62125c7ab82d302792ffe09e849697fb3e643da4bfb88923cea5fbc03305b62fd622e861697cf04e4082c45d02092f7e06c8dee97bb322c3bf4bdb834a0d1a5ebcc7d0c912f5629f85d50b7d2f060f5855e977b0de42af4bb780a610025dac44106f70dec2004843908630e25d8ce7518712e8e1c18afb840e157a578caf115fe19ac57d4b9d92ae044c5104b9b99160b7a5ccc1a501852e5e645881a972b0e0c2004b878cae1e843da8d2490cb016c4324b83853a0b1a5bfc63b0b652dee57c8abf0a262bea5bcc11316ef11b45b9c18505c52dbe0de816c96d718b433e4b65837a27f25afc46916bb181c16f4b5b8cae18847354b599a5619224e5c6570cb2272a5abc0d31ae51bde06486f696ab066c66a46c583361b123eec0c90fb92d4e0698d9896a301bc7ad4b4f81b20ada5a6c1a11ca12d2e149832e9693102c6a84b4781a6338a41dc42d10750ede02083b6968b136c79e4b43882a3c025a0c0cd01052cfe01f8e4c9677132c74b4b39819a384a59bc29304891f5606b87d48fa303543e843d388220f4a59ac2951a352c4e26e8b1295ef136457b4ab583e62ad2347c1ad0d1d1aee0d686ba955700fc5554b3189d2334a597c2a1189d2cb61538ee496570c843384b2589ba39e2590c4cd1d25075e0d481d68f53031c3d44b1f8d0a3d7223ac57b08e912f60d684bc8b87170c6444b1d8d02324a58ac56d0d212c4e0ac84c4961b10ac585c2a501852c1e307831695ef056441b4aed83d2089a571c2d305f92b6e14f822c95b3366c000800d1c792ad6177822a955b07a41154aa78f262a7e006838a952b150c2ae4a8b82863e72541c615060129ee660806494eb097c6e64a73884a0a942e285f28d23362c3484a7183c63d52526c5071ced234e341867c913b013c092483b87560afa41bc4530985201e30b8daf0f9b153401947cb8afe3d923e1c1f119091a3e21184bf0a1d17c62a783db0b91165e31d85968bdf17bc06085f088eb182c3088ca9053e08a21f5cd49029d08460268096841b074c73381d080bb0b343e6405b900e083402e87cb00b60e8405d80a9088a0e841d383ab0422015459687c30ccd084605b80a900aa13a410881d31659084602a8fa107e22ca202dc7cb00aa201c106805d00b60e8402b8039074e0eac1d68145107608447b88b3914ea2c0c5558ad9168508461d0805500ae199426d889d07d60fc41f38b3514e22c7c5a8821100de103423a8b3e87d7015c02a883716722d7c53a8b2507d615640378aab01da2d743478b30907720ec1fb83f5106d20ee1d080bb015211140a280cf0756015402b883716720fb45818b5d168601d4206828b1a2a1a9c3c98195169920ce274818c8f973e0c02e880709c2015402d810707561f2c5968833100e017402a83ab041a20ec5818b429077201c02a805d0756015c7be8b38906f01541d383ab16a511be23786489063139423d48079062016a401c4cd0892119a237c7b5099a112423747ed819e33223f1c66d187e32523eec03f154d1f0e19f8f968dff2c04189468f8d660d4434746bb897e057a217c193085d1a4e104855e8b3f1b54296c73d1c95084605d80b901520842237c77308cd10be06a8cc8861b1854182420d80b6041c106888700ba0e8402a83ab1f4220da106c20d00be1fb2106c05d075a0eac02c8057061a08347c08bcd183e35642ac8bb0841b016c186805d074e0e8405d80b90152015c1068bc71a2a2fac108ce1d041f11142968e66841b016c01c830d00c60e84106820f0ab220ea107c0bb017202a470e844507e2399a106c05d075a08341f28c1a841b01741d6830d00b6015c5e88055169203ac01c8063074201d42068351041a1b3c7d08b930f86064c56d82111a15083602a8b4900ae2f44349820f041a33ac0cf8c06861b1a9c366805d0756016c02b8055061a2d1c5e680eb1c72)) (q (ReplayFast.packedGroup 6 0x1740fcc689188d01760ac80211cf237bc50a8a390c3a05644c88fa50f8e1e043d087d70292289c51e89f9089239940fc89e30c5219bc2dc805c83f301e446480b9147a05644c88fa50f8a1e641698bc10b7a116c51b8fcd0b5a07e418b4def82b2319450a4a478cae19645234a2f8a8228ba63fc10f0a0531e62cb8c23854e089a518c2cd18c528be1cc8596944b13ac33e4a1586c6286a4eec4eb138718dc78d49bf8c4a3a5440149a198fe32524cec4471bdd264632d8659144925fe32c8a3092f7112478949718c3a3f1205cc5470a8a3f32010c021017209562838b24817302e41bc869309d239e468a807704aa3cf47ef40b989d2008405c8a4d1fc525be7f08e131bd6157a403ce130ab615741ba8c791f991a961ba855e817313a478a81591cf202e41ba88070d49228e50f85d11331201e30985471f6e0c5a352c021188e1a142748f1502b239e405c83751f920d9c4b786a51f5e28bc4c888071d0e270a403c9910c361a7c6458def1d0e181c4bf8fa913411a960ac8021188e1a142748f151cf202e41ba8fc912de3ed401084e91e2a056473c80b906ea055431b85a30b66201c4df836710ca1a92403c4e9004216cc2d18c470d0a3c540ac8e7901720dd47e4836702aa18dc40386591146168c30d83670c921ed43db872b0ee6200c7d8897109a21a7a4b8c97b1f522672451c6070bfe0b3432187b50ee6200c23384d113b9201e1b388a31dae1a964038649088e1a924b7ce7906c625bc2d18fb492df28844b8896f137125c632d8659142925be7ee8619184619244b787b512e21e827eec2cd13b13f261898fc88173056473c80b901e7156c2b08547041102e60ac8e791fba03ca010c0b91c2613a401083790abe3f966f58c878122013c0c540219f4202e464384e91fca11647a884c7088a0f640108b9589d202445ca4fe581723f8e7098e791bd6157c7f0c375004102e60ac8e79145202e47dacfdd0ab939e6274801f01220e0c68a4b5b9006270205cc07914523f7c1ba837906ce168c0aa815906c616cc31d80b9088e2d6c4dc89bf08ce1ddc3de864913992d6e0ac8a2900f20dd431d81550172111c1b3836316b63ebc5178a21132237ba5adca2900f20dd47da863b02aa02e41b1844706ce056473c81591fc219243da872b144618744ec82cd05ba25bc5ad897192e226627f0c61509020c127efc55f1fbb350c1048fdb85b20c5a73cc6490f6a1dcc23384d118cb133451342e9859a18941744a2982aa05440ac80790a8e15146328fdb1f99264626884cd145125c62e88e7892df26440ff896f099625c2010c3190636008416c8fb69fb30ac419a4b7789a22dda78ac07700fa029c05a8f148fef016c3fb4fc98c723ed4571402180f200847e94fbf89a211b27ddc1f91f6d3ed602b87c30beb3f2c18b40b99f6a201c632805700b202e42fa85a09f6f3f647e64d1980f20c625ffc0e319490096054802493cf1884312862313cd009605d8025088a0fe212ac993017209547e646938062007c2a2869286c70dfc1b14b7f8c321e821b1cb7f1f7e2dfc7dd8bff06c634625ffceb10232126c31b845109ce320c1ff808d088a02fc285841b17fd3466753845116fe18dc7da8ce304112dfe2738b7f08a61fc457b815908f6131c08c811b090a3ed47db4b7f893a139c228847b1a32156c753811b16fe0b641044d1989ce114423d811b1f92008468c4b7f88a2126c5bf86169a33139c228847b023604642a385451a32319405b8fdb8a1e3e8a7ecc0b904b53f5e4b185ab13693f562d389c696b318645ac4fd386320c6c03d8fca9fa301e403d831a9f9f114467c4019814e02c40ec80189f9b3f2c019815506313f2e16c82db0065323e18d831900f6183c6474fc989ce151468c80771a29318e30e8c629b17362c78d4fc7830e062c06d81d8945f196c32c8a2e9f8b19243db8c230c061a7a68acd1507fd3f0e06f84449f770b4c18b8fbb04b6151c7cf4fbb85a60c5c7dd82a5090e30c27e0c29d04b53efe2838af6991f1a14647831b1f7b0a9433d4fbb85a618e47b883048b870c5c2e186169f73185430682fe9f6f0f6401980b9191d3ed616c85470c2d3ece52285d113592d765ae84b08b7b14fc2ea85bc9f6328b42e8899e9f5f290c2e889aa9f5b17444c54fab8c7e2b8a68cc4e70c22151c2a28d1908f53ea60ff82dc9ecf151c2a08f669f4f384c2ad4fa58ba2268a7d0c68d188d3e6e0f7820886c718441b14f97829212d2518c6570cb628c27cac1ff1b7135663128d589d0f196c7434f938e820ce27c7c1bd1efe05ca567c1d5159d3e3626884cb1429201e01982d9100d37366e68eca9eb7099417146798d0219e21b1c4e506fe11ec01286130a8e0d8c18c83e301ee02fc20c8f5b02bd2e6e5cd85fb0c0621aa7c5cbfd0c913e060dc816c9eff187437686f31916198c30182de96df134c5b7472d821606dc3964f7d89da3afa7bac04901ba025a7b8c7c3062d3db627280911ebb0e042004f5b89ca01f4671803306aa10040bd847a973718645cd4f55859a21aa322c6190c893cf630983169a4f349c64a4b9b9ab21a7c2ff8b9a9e4b0b346114f1789b2114c780c053009e11ea772c1490631366e30e8d9a97830b4c319861693272f0412d49919322132c4c946a38d46190a5e1c321178536f61558dbc994b13a46524ee3821e) (ReplayFast.packedGroup 6 0x8c00b880f0246043c10a88c3164a20ac0e9881b03721ca45508ac5157230f42b682e71ded0856087865709da31fc2248ae7162215ac3b8412b890a18dc31d863f0c3e183c464880910c2219c43c8871192a1ed43de87730db61e4409584d1164a21b42768a3c8257008c00b81230fde232443384d10fc202dc054805703a63d2440b846908da329c0dc844b09e214740a38ab9007a034c10b821502552026464863f101221fc2688ebd0fe5202630f8c950f6a1cac8119025117a1ed43b988b118fe2022812c4851649408e7a4881aa04318dc02c805508b2141c24b501f80b2015c02a863d2002184c18244f989f2157a80ec5931e252d4e2038b52969f0a3c5a74b4b83362d2a13dc13f04f53fee34283449c2702547094d7989ba35e21dbc0cb076d2cfe0648b3e9c8b135c7fd460989ba1822661c29b1985389e0ca8e449a07037c7134cff8ada33fc681821e9f270ec401e80649eb71c243568063000a086a71ec14316a60eac63387b10022000c71e4b2780e22c9a135cf5b04d31974134826b1f253d6e3d0869f0e82322c7ad8338a0370af415d80c2a03319ec1528c65063604040af4e759cea190a80bc10b10d540561508ef4a02706f426985168ce313b4338501180ee01f41ff500f80f201f4263500d9d8238941fc500b881e12b45c450099ef23eea803c54506ee156a802c6df0d51400e2c88616a00318f42ce4fff8a8e08142ae4ffd831a062407b8ee697f7151402ec63f00b91e063c08bfa9ff713f473b4ff986ee115423d4bf58c762fd27f3c07d1fcd3fde268851c9feb0c4c17e4ff39ef23d0a304c1570c113d0e22c8f429fe3370c2624fef853a0a842e54fb78a8615747db8fed80a6156a5a0c04316813fae7b5830e9fd306ac07e813c9cb700b472d4fe786aa00ca5c3c619170d3f8e0048792848f16ec1234fe1884e0e7a175c62905d53f7e1ec83f882a7054c261483980b62eac41c4fdd8c7a3de430b4e95807201925d5ce9517562e827e4c1ff1f8b0ac41364fbd83fe09027ddc63f17e93ede2a185cd1a8615727bcc2d51ef13ed617886169f4f12347c6c4810c2d2a7630c8a9c9d2b08e474a4f7985ae00ca789c2a704511f8e31087e297e72fcc11a8bd09daf18fc22e82d70c2d3b1e04a8f269d2b2eac5df4e8d80a2048a743c0f901f6185a720c4e91d19388e11f8237177d384e27483fe9bdf116c1b2460988c2130a2b5c56b0c113776045854304a6173403e85cb012a13a45d18f3907b60a0c1508205058e02a4070803302aa0622259c149096613ac6a4408b9b36094c2a185cd0b96109404583170c1e01f404a84e917463ce41ed828318de3f2c2988f790b5e156422284009b37138c733408b81160af414049ed8c4218944f64d7982b2131a65ac4990041327600e81231c81325e27e8b2498fb054418c4c659f7a0c5a21ec443087a030a603c373192d1f3631d86170a97152c3e64bc186e611ea51ec4490f6a1df477284b09453056418c4a199a6e10ca50ac0d90869284e309859693e303641478d128f5f18943d749e1812220ca4cec07d1af126466038a3c92ff0b3463e496f9d8e3262466c2db0631201e26889e08fb3196c32c8a2c8f8f327476782de8f8b084c2b9443b887632d23ccc0591bb9119e0c38189025b012409140f3854e3d62012c2cd0d25008601281590042311c59284eb025a193c403402581e600921cac05b11490d8e22d839506c9009601283791cf200842d88def1f4d0096012802080bb116c30b40258fb601744e2805d06c626e42748f15004a0d9c02e89c109a21124233877119221e64276897b025a052440347999f663a1a02ec02103f201723c0c77f0eea200a349c10f1c46140a02ec05d01e716e401040b9861231ea02ec021119a01740ac8b2509d604b4403405d919a28544b788cd00ba39e405c899100f203cc1bc86930ab63eec79e40f386c625fc73c899102921f6403c802506ce03cc1ba8e130f02184c7e5855d110207f46cd47819cf23eec18b40f38c3a132c3d087c70fae1e043e284cb09da25ec75f8c0513ae19bc4f840b99cf225bc466805d00420d8c169831902921f6405c837901e502e61698d19004a0d9c73c897f06c61e645098a19118a134405c899c9427132c3e2ce871445009673c84e9004a02e42ad479985a60c640a48e7912fe18741b18c651c261f143cc8a13145226762ad8bc106ce2672509c5bd1425384e1b184d1142d31961698d19099613b43e3812d0f0202e42588447178125be466805d12de008250ac5411cf23ed24b7c61d18ca0d8c73c8991029228547c688a31f663ec4276897b196625ba632c61d18c937be514855a98cb0b4c18c81491cf234641b18f8d142a228c7d98fb109da25ec096877f01721dd42ad8367100528567c6897f0f8e1e0450f8a2d12f629123ecc66111463ecc7d885d112f613b44d287810fb127862658a1692df27a459589fa919b00843edc64f188d0176010805d0b731a04623405d804207e451e80210c3a01743ed8a390cb23e943d087d712de2c94275812d0b723afc40388cd0b5a19b431489e093233f847d3496f9cf201744b747db8042017450a8c65164a13ac51e87db18c9201e2748fa706f20e0c78a88068fb716e44fc89a313c6260415887da919b301c46685ad08d60e0c40345b99c2611645e0405d8042)))) (q (q (q (ReplayFast.packedGroup 6 0x1cf46614dc1819e0ccc11f8dc10659440e05e85931e093eee067818f015602f41d6841315b20a341498a5d14b6369e13a82c2836344040c78071036229942b28415075a1a64361823d03d2295a0d8c1b3025205240d8849301de440405e86c3081610445348a671b4e0d6c0c780bd016e3f4457682e51e1e298c0298c4b1fce3de42c68fba8d8703bc038818f017a1b0a880c29b14c1369e52b803b047a369c87fc2e5044d43f60698d74a1f73f4453090f9851a0a6c52e8a6f01ca107c6ca50f78ac635ea87ac42314d543ce3ab8c67026543c614f8f0b045a432c52b50efa16e08f452b8a5f05e632c2876c405069e0f42875c009025d43a61d083b3073e0d4c53150e794de102c06c8563050e122c528819f21ca29641518a5b1e0e1e242f0866b17d143960cf82e716c2342c6748707001e08825b0c00900162d82871ca6f015a102c20a8417082229a45328a6b14ce438c2a485caa1c70e6463984fd18a9438613e825f0472256a86fcc710e7a0b9472550dd832a298286dc28904be0ad224ac0e514d2101c204849514c943666608d4ca1af101c2048a65092629aa86ac14321a704f45284d638812358a868c00f0435433e0ca828d0f25433603982931a15368e145829114ba368c52d50cb8466297c1798a589db336bc76c50c980ae40d40318a57006a07a401e80331b5e298a863c19f218b297c1798a50a187297411c80d9051e3c4415a90c184be296a85fceef075608e401d90b6a17b07d40f9908aa17734e485cc33b14bd42de0698066a16b036421c47a3a15229640f480d90f4634143c484152162158c7888a5b1e0e29840cf8a51045642ce1798a5ea1630eac857c415072142b65768a569a0301cc68050ab890e2942854c0d9053208d4853c3ab162942961f28a62a14712fc63950a1882a105c84fca6517d3120c53548f38ace2fa4479509d94b62fe466d86a721370f947248a62a133294424ac49514d52fa6000800b17d1425e03a84050d7d424620390910ebe42563b38a14a1230a3c20385dd0b6a42441a58c61097e294c0cd8a60a12708e452b5091a1220e321d4c5650752101c1c890919a0a1dac50a508f9a0a0e427decfbd14aa373c07e8a53033a42362438a6a9f7b06447f48a52877b0ef43e54ecf9fb23b3c7d44f2188a23ef253fca7f1e41422e244847f0c2d124e24784931951054e26e8152a11313a41fc4ed3869a3b4a843ccf104f5421681185bb0ed21d841e8508380a20492479c299046e1afa473c8f311ee044c47350819e223c2c141507f86263aaa770c2951dc141f6664878f176700441c5496792622ecc1198bd0926308dc11e8ba0925b24c40df81b9125924c64b381b712613fc62878ff1018534ee2288d3aa0af044c82b507b89ca0dfc808507989c637627f8c0b5016201f403c8ff0857f168c1d682be9e57103479550778d6e41d668288d89e2b3c541bc9010a0e701ec6ff507182ca070a6ffc0791bfd41be7608e2507f941b6272837f09f141ae0478283050a093c0728f5d006541a6833824f0be9419e019815d1fa5317e03d807d1be92bee1c28afa95ef151c1028ea68a67199c1bf80951662384c20c853315ee345462f8455200e0f2432785b3088a038c072863b03120a04832c3150c2d2bde1bf8b31012a2bdc0ac81890936315a831c4d30f4136a66d488d8a0c3094c765505f8026086a034cda900d1252e0698f929277252c087893aa0bb03740c64b4f81b22d3a82dc63d06093ef624b849b1ec91f1631587c49a5334a47de4d8b835206946c545c3862a12f42e150598a9217942e5505789aa318a1b0c36109760f8a82ac5e5163d40268048032a02b10ac80a4b1387ba2c4a829c1ad0631414631a85e50b3140ce068823f2065071628981c4a09f034414480a4a09712047ac4d57a06a08e46ab4f7389da3dca7b4c34f07a23da41b54b6384a60c6c18b861302021aec2e64a7fa0962d8c53f504d89ce11ea825c16914fd412614b821e9abb15a414b8d5c962b105458a4ac1807a0d3c5609047818e019a822c19501ae1b22821c5ef0be610ac33e50418c3613543d04a7f94fe058c53c4b6382ce2d8a794cf29018540d601d9034a07f00ec0324f5b846a3d6a81ec22d04520bd4654503b806e020281cce87023940de255815e9aaf355c1594ccd851a333281ac23900c532de01b806494ef01cc0388a76969f0a3c65b8b4e8e23297452b871114b50c0e5308a5114b20c0c52d49f1881609944f8503385120ada020c1650082020a818c74f0d7940be2a085ad0ab940b60f882a3044d3f1e7e381a7030d40ae730838d205300340098cbaa04f105c20585149cb30f7472c5025854e08b2526c4d914991ebe30e87aea047101421a4ef788b23aa26bbc0531fcd2fce7118bf29a4f01547e980fd006533ce2b685671829334e12b824d004130be0d2807901c633ca588c5871c352b9e01c80ed02c6033c0a6900500c92b160d08200954301ec15180c291b310341a8838a917b03b40c8814c916303f435d4871834204d2433c5c51aed21862a185ca906f136441b480981a2019a3f0c5491ce5187e2688c26842f085c2b9456b87961722278c113103511b61d38c2e825704ac02d849b114908562688d26825718dc31d863f0c62187c242812b11b221dc44682cd1192239445a8cd3016e02a402c805700aa) (ReplayFast.packedGroup 6 0x8721b0c21f00be296411b818f06c229942b483ad2056166614b8a6086c3017c52c823706c229ac10f818f0b32299c03a8a611df21c1c5a58c4d891629425a5c29705ce08640078ce891e73f2c30b473f9df229822ccc3bf0b311b0e11b829911e516661ad805f14b208dc1b085a3017e3b04635856307ca298c01e83b300ce1a9c66d8bf914b61664639815b1dfd16662a485c50b31087e02f8a59046e02741b08a6b081e299c10f83b32149087e8508a6f013a0d84535841314ca087c353840f14ce019c01e90a486c3017c52c818f035e06a452886c314c1087e66d86dd0146017c52c83610ac62fe410d821f14b6003c39f8a5115170b9c5304a758f62295239fc18f017e06ac0d78a5314d6103c533835b0b8a38141f14361813a017c52c818f14c20d8453581af03522944361ca8b14a90d862078a67067b0efc760431f876a0d8209bc28f056d01ae068903480bf01ac05e805f0b2e29bc52f82f3045a1644825405f826e01ac0d38a55019e298402f80ab017a018c35386af1a3e1c9c18f8227205a07740f48a5b14ae29d459b8d6d14b90c7e859806a826f01ac05e80b7016200ec01e8a5714c607a411482270c7a0bdc09b8ed8835b42f42c3822880d706b45378a510b2e01ac18f41ad94a202f40d682271be60b940a18a5514be06940d48edb14d6298419e8870835b06b40358a508a5b0ed40698361881235d219ec6cf0dae343c3ad833d03ba07a40f88a5714b62cdc12e825f1e06297219ec229203a158c2c08a6514da104c1d68390863f295453081a914d6069452980bd035a089c6f982e514de337420b829b0daa1b0c39e80d1169506b652a81a503e607c418f406b80be033c0a181ad14de37cc0f481f114ae296c01d80630d5e1c9c530806b14ea14b20d6c14321420cf401d81ad14ad0cf60a1805f06c2033c0c7833d00c60024786433d8b2e017c0c780cf2202338202fc05f067a294405e859714de297c65682f315d90cf605e833d05ca017c2cb814300c229bc52a8cad034a06a40f48f051db629ac80e856314ca21c4209873e867b02f411381e900be165c6568a6e82671054537405f831e02f402f8f0504523c441168a57195a296c1728239219629bc039829514ba29440998e1d067a29a452a90d701a6069476d8cea80bf3134536818f0ac616042c38a6f14ca105402f8a51035606bc0d38a6114a629ac52a829b0cd601c406786c680bf3134536858114de161c532841500be02ac05e822703d2295c11c8a5d058e04ce52f823914ba0cec19e8a5480bf29945378563031e0b9409986d70eb60e441c9805f001a00448808cea989b02ac05e823d047e295c52f8a5d15da0bcc528806b189a29526f9c0bd04521604536901d14ca089c1728563031e0eb46f98a6b082642cc52890f3072137ce0d781a914a201ac52a4cad94ae08f411c852d94da14b452e473f8dae1d6c1c845978b2e1cfc52a45978b2e29b405e814314a2297c6568a5905e608b41138585090232a2656d0a1028629442458a65019e063c530829b0356294c0388d0b0e0e34146568b430726018482f4cad8ada330a39fd0a1017a069c0d28a5114a6298439f8a5f14b21f3c06880d314ba37cc534459794be42842d185d3017a32b452c873f14a20bcc113822d03ea122c2cb4cad8ace08dc14c818f195a29440d38a55019e23cc1d68cc389162992656c299031e050c52a81a50352294c5358a6100e20b9c10f8ced0e12034439d8b4b9986297239fc14314aa297c05580bd0e7e0344656473f94c20a6c0d48a6b0cd6105c0d28a5300e2063c05e80a50d921cec39f85e10ac608b478882e51696296a6bfc3c91ae132b66268a5c86c30b948168a5b052a01cc05e822703d2295c116806b195a29b420a858714c90cf60358a6d019e29840c780bf015602f41b082e515da40b41168a5f14ae296c2c38581047229945378a5d082a4334355903f07420eac5348e1d067a3114222436180d629b40678a61017a06b452b823914ba14b4537829b06c229942c382291e22296c249807314d6105c677452d815616047038f1105050d860c7829b082a1e3c67780730363003452d83930ac63c420d6c06b14da033c05e8f631e0a29942b1858114de10545cf855914c501ae0678a61031e02f40d88a6f0a5a01ac11e8a5715da3c2c88182e50ac629941d68fbb14d606b45298edb1afe3c3c36b8c6714c61d6c3568065000e1eac1c68a69081a3b72035c52d036229bc0678a61031e02fc05e806b05ca32c452b803b204a089c81680630ac616442c981dd14b61a9c3558ca914ca0a4c8668d1f1cae104c5338a6b06c216d4125406b819e063c0358a5700764364031406b836229bc0678a61220629941d68fbb00d629ac35381ad0d9a35fc529452d836229bc0678a61031e02f452e823f18820b942968cfa988308fc5308333051a033c5768a570076355c12e825f14b607c46208c3704b629942b185c51cae299a0d8c0cf14c2063c05e91010362294c0d68a6b0cd63f8c52e823f1b821f44172872515da1aac882d03514ad3f8e06781b114a606b45358417220229840c780bd016e02c4882823d14ae297c0f48aed1f763c2c17282f505de29942c6861702063b645318d531e1e3f8c353510594d6105c88282e51962295c6569107a05a01cc52d510594c229ac067818f19f6)) (q (ReplayFast.packedGroup 6 0x294419581a117d10cae07f8a5101d204d2124c0ff14a23eec074802f04920a7c14e8a5914c2296c0cf807319ce342c0698a69077e0e7c2b18f5306071b4c538424981fe29447dd80e9005e008c013805f01861f0406280e114d229540a18193025e33ac633807100021ab452980650202040c1d083b50b0629b20a7c07301fe29447dd80e9004e00b402f819f029e29741248a59053e0c0c6ca80e114aa050c1958ceb065f38e4537859304510cae14f802d21fd0c0e0a78a5d0492296414f80ff14a2067c0398fbb005a100c2138421085202946388a6b14ce29bc39d87890b7635bc33582e50bc6158c117424981fe29440cf80731f760b9c1248403084e10a40528a6b14de1cec6b7424981fe294417381e3029e29740cf80731f7603a4011802700be339c38a87391a16092c19785b50cd2176453782a1018617e4070857f14aa29b40a182370e15053e07f8a51033e01cc7dd80e9029e294c1818a67049229641738ce70e72342c195832f1c96101420783310cd229545348a6b03ae055c6244249829e294c081810101fe29440cf802d0b2a09240608403084e10a41178f0714d629bc172873d1add09260a78a530202040c2ca830314ce01cc017802d073e432c1d08411049229bc1728b2c8607053c5298103020201cc017802d08420c0c52c8595073e432c1d08ddf049303fc528819f1f7603a47a986cf0daa319c687873d0d5a0cac19783cd0496092400282b100cd0f3633485b50bb23abc537430381fe29440cf8fbb01d2078c1738ce70e2a1ce4122832b056232e43848c671ea5053e07f8a51033e090c07486e5029e12ac2c68a59079a299c63985b5046a0c0a1e6c0e901fe29440cf86e5029e3eec03984ab0b1a296417381e319d235541e687b88b1b01cc7dd80ff14a2067c121814914ea02946338f070f1200b463b8a6f2196158c2c68edf14ce16ec2ee50cb81fe29440cf904b9f7603a40168ce91bbf0b941154c77854e164c6ef4a7581fe00b453a8b2d05ae041253aca6f082e10445358a671dbe184c63b46e581fe29440cf824300e63eec01786e119be1aac67880a508061b9452c8a75054e29bc2058a6920960e7c62583c120bf298c7248a6ca0970a9c8714a75880603fc52880e90046009c016805f0186377c2c98a6f08163bbc53a4ddf845e0b946aa46e58dca1cf438c86e10e0e078c1738b3704320ac46ef503f89b6130a815c023004e017c06280d30186107c53440ff81fa03fc18c45958b1a165430b501d805a08a27ddcfbb220229ba801c13518d223627f1cb4d14a13eee013828700461e1c017801b005a3f2c22e82291e1f162c8014da3853229bc02f841f1b453c0e3b790b49ac7065c6b14e39881610542088a6914ca299c03e87c09b8319a452a819305ca03140538a5d054e017c0a180e714c243e41998dc1065a29b439c85810d563c148824df3833e050c6f990d91c0b034c03283ab076a29945368475211537ce0cf80d30002001c001803b025e295c36b8cf11e161d6c2b187ab14ca164c5378d6d88160a6c6854d5d94b601cc35387931a47297c684ca61033e29447de82f1062d202611a880899bb42ec52a4bb38542348a14ac2950eab068c53042958756034c20a829500e602943c986c918ce1a9c3ad8cdd0eaa15b452c8f0b15b6295c172803b00ce43c45288bb310e11d560398295082a034c3aa4cdd81a61b243ad90f6965f158c1c84a7b874634223e7c29f0586097421186c514ce36043a98d0f0f9e296c14a85bb04911f3e2118a671b021d6c35883ab01a609d48168a570076019c53090cb053629440cf8b46848f0a5412346c58ac61b1452c878f853e420416146c58ac6101c069805f0ada29bc21582a10be614c42da866914c2165c6cf80c314b601e40f186c514a5165e14b805514a2067c1738a5f165e3d2c52a833102860cb439c873b19e243ac052421d8f1e0e2a0d7ccbd14e1017e2cb83a1043a29a406981af14ca017c52c80bf07620ed45318a6d1c36120c2b1857f091629ac5378a5106c20a64361d0e514c1165e10e8a690b2e102453581af0d7f120c53245978f9e295410e8a6901a6017c52c859700e200040048a5303562944530814314f638e22cbc21d14d2034c361805f14b2063c2cb8a6d046e166435f4597835e29942cb8a6f0afe297c1e18d6a8b2f087453480d3035e299402f8a59031e165c14c8d0b0d5601940018cc918991f3e10e8a6901a61b0c02f8a59031e069c0d28a5114a63b6c5308071052e0b9c35f8ceb046a297c2cb8a5d165e29ba361c563035e29940c780bf0f9e1b0c1cf8ec106960d4c5338a6300ea00f4685874d06d51f3e02f87878b322962361c563035e299402f8a59031e0f0c1dd8a6d14c608dc361803d14de35d4039807514b629cc53341af80be29643e78a5114c20a5c0c781ab14a601c410e8a69034e295406b81af14d60eac20380a50f0e342c6828513017e02f466e84fa9ab70e8c6fd4cdd87222d0c33485630bee29ba3e7c21d14d21f3c52a8cad81ae101c71e4b4b8ed610ca3e7c21d14d2101c02f8a59034a294c53080d30f9d0d86209836114c90e2663387b086c3105c2078a6f14ce0d6c3e5421d843a29b41e480bf01560e2210fcd7114a9087602f8a59043e0d840678a55034e2944530821d1ab6299210ec2e7046e15a41d68d5d0026) (ReplayFast.packedGroup 6 0x67c0398d6c86c3017c2e08d9485f3297c17c8a5d052601cc33b80cf05ca0bcc2bb8a5114d233bc072805f08063f446ca42f98526090c039867721ba033c172805701fe0aac17c823f047229b452b90df03d2100c36186e500ca0d8453180530da91b96201805701fe00d401e8a630dab3f9c5888a67081a2992361c6a70e6e392a1b0c3a1074e0d8484f42f994ba29846ff867721ba0b9406880ff05a6392c39c873d0d5633ec86482f914a119de0a190c48b832b6c0708a5501ca29a42beca5f0aef0b9417982ef14a237cc530452185ca04f2246c5430abd078601d828f01a22c540338a590d4e015c68f81e0889b296c0ca90cc83c3017c14781e1162a296c5508a58845b04f4240848d1f69040e290844d14ba29b420f8a5f092608b452c82350516295406880ff00be17042b1857f0aee15f453281030d220e9c531855914ae077c10d8cdb0d4e40d40a190d514a20bc47c64103820629ac04e90aa8b8329b47188a5e845b02b42c0822d0bee0bcc6e08a508a43107c536805f0cee113452e828b14da170452f849314aa034420f83c90ca611142d985210ac615fc5358a650206065c36945c1883e017c2e0823514b119de52c85c1854e16047a3449381c6107c6bf43bd86a60ef2226ca6d083e039415083c907ce297c5808e1c87cf13842224303819e29540688a5d01a629a402f8a5f04930cec68b41b1a17a08a20d7c75111b104de02f80571542296c35787270d4e1d7c7e880c31b2a0a9c52e8a6f14c2034411f84111cbe04dc1928ee0829f065c77e41359fa2016402f843a8207104c53283c106c104060728bb2813b295404e810114ba0164532840d14ce297c1f38b02813b3f4402f809d054236c2080c0570205027652a8a5d020a100c02f80c30202296404e8dc10a420b9452a81050142100c02f850f026a12ac76d8a5307d6353204eca61066604140a1809d014631045768a6d14ae16046ab8c37218104d63478a67081a29942c9849304510416153810394b204065278a6081ff00bc0a78a65020a294c080810301fe100c20a8413081a101c5378a6b14ce29a425f83e30b82185c33b85210d1d03fe0828a5301fe29447dd80e90046009c02f81b114d604d40d78a6f0e7610ac061824914d23bbc6da8a5514ba050c2174249829e29941d581af14de06c4535830301fe29447dd813504921cec6cb832f833e2982181c1af14de0c0c52c81b114d6008c013832f14aa405411a8a5c865f04d40d88a6b0492053c53280ff1c7a29420d7c135036229ac07f8a51060629641248fbb029e06bc5324135860629640a78a6501fe29447dd8135089a29bc0d7c56d0d8504d6060830314b2053c53280ff14a203a404c80d301a229a452e832f05420a7409a8a6f14b61b542b681ae889b0c0c52c80ff14a23eec07482a514c2296c0cf82e71b550c0e372856301fe2944181829f14ba03447dd82a314b601cc530819f1a1634140828a53020604040a78a65072218ec1d6844c8dcb0c0c14f8a5d01a203fc5288a61033e0a8c52d807320950c0e181814f14ca03fc52880e9005a0eac80e856307221d5c633822705ca3d4c530444d8c2e15ec5364303836229ac12480ff14a2008c0138a691aca29540c98143029e299407f8a511f7603a46648ad900ea0e9c8528a668493008c013805f018a034c061841d14d106c61818a59005a11340d880d114ba0a7c1248563045106c653081b1029e299407480ff14a2113443886d70eb633c41818a590342041452981011f7600b467490cd001a296c1c982a30ac63aac11741b1829e299407480ff14a2113443886d70eb633c41818a5903423eec3728ce9219a06c2372c10514a6040c0688a5d053e40f42b18248889b0c0c52c82e501fe053c275810514a6040c016844d04550c0e07f8a5115161c2c52e814f14ca1b94537856d060603fc52881a11f7603a41248b6119d10c0e07f8a5101d20a7452d8a6105ce0c0c43846e58e16297407f8a5103423eec07482a120561b9439dc10514a600bc39d47898ada08d4369470b81a203fc52881a1029e29940828a531f7600bc11a86d30ada29bc385873b80e601d452d8a67084a17140ae83e28e1703fc5288fbb034203a4372ca8b19d11b4e730902907250416013802301fe0524017801b1f9604122eccd8114cd09260a78a6501fe29440748023004e017c06280d3018629a420e841914d62d34533414f81fe2944124814f151629620a7c24905ca00b4696902d14ba296c068814f14c116562c9845da14229ba197c0ff14a2009c02f80e514c236541738a588657050c52a424981fe29447dd80e90492100c2138421083629ac5338a69034201d40698ce88493092452e832f14d200bc195845d073e03fc52880e9090629ac0d0813518ce16540a18a551dde35c22cac0d10ac603fc5288fbb1eb629642ca8593020229bc5298417164d09261978a69005e0cac1cf8023004e017c12480e50f822ecc6cf90e2865f2fa4069802f06560e7c2b1845d01fe29447dd80e903421024674807116c2294c52c81010b290cae1958c670d5a176452c832f14ba0eec1e1905e8bc72c44536432f805a017c124829f065d17661958c670d5a1b5465e83a11f760f342ec8a5d013a09222ecc3a11f76001411b858d878629b2002c00500cd0f3611a8809000b001410c432b81fe))) (q (q (ReplayFast.packedGroup 6 0x297c13a8a6901a629741238059036206bc536805f14b601cc1488bf90e0e32f418582c70186100c2138c710eaa29aa163ca5b00fa21241638a668617296c03980d3054229bc5308d091ad90b1e2bc857f0b9e29bc2dd884a852b1ce452e427594ba017c0d78a6d048e106c14a8a5904ea01646cf8a5b03c60f0422283e703620b0412e8a61058e1c146878b36858f29c41728a5f195e0c2a14ac29f0b0e3d1a13ac1af14da091c20d83c1058d091e0d78a6d04ea0a5412383c9058f0f9c1b042478b220a54532824714ce0f9453183a714ca06bc14a824714ce0f94531834d020629bc20a81b1071a341429882c714c2295414e80cf089914c60d7829514da09d46bf424794ca06bc14a810314de105413a81b106a214c40678a551b920e343a98d0f058e0b0414e825d14b6078c123453180ea06bc14a810314de0a645328415058e0b0452f829d04ba342452d8c710b76078c6d9429584ea29940d8805f14d20a54533853114b601ec6cf8d9514b20154528832f0b322d1a298ca65036229a414a8a671b021d6465e859714b20a445388531168e166e1728fbd14a1165e121827500be015c14f8ecb1e5116466998a58852b299453484070756034c13a81b1052a164452d8a5f14c2342484790cc8b23017c7a58d9e852b09d402f807d1b2a2964532840701a606c414a8a6f0542030c02a8a510a62296c43386690b2e2982298c40701a6090c52f8a611a120b9c866870714e10a5620383ab01a606c407f805f053217641198a5714be0cec52a8a61032a1ce452d8d5d219a3414383838d166a001c17290d500c909d653280c10a620b1c6c78403036206bc2c88a5921722954067867914d209d4537842b084a166c5358a671a0a01d439f4275853217641198a5714be09d452d8d09052a2d1c3724679a17229540678403018202ec05a805f020636c420c8da314de29ac533819700ea36222ecc0d3214d166e08184250bb229a22c8cd8f035e06c420180c114da42042c08a6f0b2229a433c859b19b919e68168cb10505166e0678677173e0fc4531459181821f3c535829514b640b485d858d8afa2952298c0c1058e0d865808a5e865b00f401d8a630607156452b4249875642da0d8c1b114b2158c12486d114de15b453283031d820d845348c4b08360cb21b0c24917060d821fdd0d514a90d860d78a6d04921b4453781b114b215b4532856306063b045338a5b0656298c70d80c1058d0cae2dd8411007a0ec47b44249836229642b181af14da092470382c314de030414e856d14b6299470d8a6306060e7c760834b14ce0cac534832d87ce0ffa195c41101a60ec48424303835e1632124c1af14da092418183c314c90c0e12481af0362296415d830314d21b145358a69080e0e84069825d035e29b41018a570ab209d45318a5b069a01cc5308cd71df109260d781b114b20aec1818a6904ba158c53685b3049229942b683ab0d8a29bc1018a5704ea2dac29885ef084a37d2101c23303be00ec85b82030e021aba124c1af14da158c2d981b114b20c0c534805f1d820924213832b085229ba195ca6b14ce101403a80d30662174c14c867914c219ac0d18c710e7a0cb410989868493016412480c28607158c536805f020629bc2b68a6508361f041e0824980560e7a0d8c5630f1d06be7e882490ac616441958a5906c23c2c1818a57007606c45328565075a29bc03384250d4e06bc53341b1853e06c2195c2491fa2017c2b3856914de2994150879884930cac02b8a59046e211c195805714b208dc02c8a6500aa0c0c52885a301fe017c530901f052e067c3dc8f9d080e435452f8a6904922952195cfd101fe017c1958237047a296452b8a5f1b2a0a7c65881e905ea100c17783031db2298c1fd8a65173e19dc6278a5487f7108420d83fa86570cac53785a300be293c53a8a590b3621c46cf8a5b060601cc5fc8a610e0e120c8508ef914d529d6527832b1fa2168c02f8d9508060e745328a1314ea29a420c841d21f6299c5358075075a1d54181869894eb0eb47e880ff01a629d452b8cb103d218f476c8a630a4200f43ad86b1216d293e7e88a4f14b20d8414f8f0b14ae0c0c53a81b114c92a2e654822894eb0eb401d84031ca5293e1958a6f00be0a644388d9f14b60c0c5fc8cdb0d4e293c53284150f71293e8748067007a298c1a983bb073d21c614c8fd100be030420183030f7229943e08427084229a45358a67076a1d5484b47b9875a1a42195cfd100be04041508a690186034c2018429084a10ac5328a6714d6360403a8d050656164472b803b14ae3c2c39f8a588b2308dc11e8a591e16295a195c05f1fa20404534842514ce10a45328d810eb61ac46828075085629ac20183b501a60a8439f8a590b221ee4877806514a2297c627832a8f7303fc001803d0076298c52b8cb103d23b6417282f71fc50ebe019835306b6298c53383af20451cee52e8a570e730a746d3470b8586097412346e5a1ea299a290c4070746378a002ca6514b20a2c0698403215229bc212842b14ce29ac03a83510756336407f805f0342294446c87590eb632f4358852100091b560cb8a548d8729bc2128a67085629ac1d5835100ea034c20181f114b60a243aa8cd8847729740688429084229bc533822903d207c452b8a5b04763bb22bbc0d305460a9c5308a5b14de) (ReplayFast.packedGroup 6 0x29bc0d68a6b0812103c5348a67077e33d4082821e835b001435f41379986001600280a1035900160d68005026e2982002c00514d206bc068803514b20a2c11a81b10f72040c5378691074e298c67f8edc836315b40eb41ad835a01540f0840d0362299a0f0c00514d206bc01a8a59051608d406886d30f12075e2b4810314dd06c60028a6900be33d40d883a7214906c60028a69035e00d452c828b046a034458a8a6f02060a942b48a5b17f21c3466d875b0d4e0e3c0038808835b001453481af006a296452881ad0ac606c45378103075a298411a82e720921c2466d8c670d4e3d4c0018808836306bc01a8a59051603440d841ad835e00d452c828b01a206b453781b1882a1e220d6c00514d206bc01a8a59051608d4081856919fa299c539909c800b0e1c0d7803514b20a2c11a80d100be42a400283ab080e29bc0d68a5b00f60a94061805514a20cbc3ef8d96835b298401a8a5903c601cc20383ab035e0a2c11a80d11b2e101c1d581af006a29641458235026e08643868cdb0d4e20240038e2a826f067c2cd4035835e03440d68287054e0a8c5378a5b14c201cc09b8a690816075c53283ab075206c45368a570f4600d42b185e10bba19ac2dd8a6b14ce15648488a7b14c500d60d781ad054e29bc09b8a6903ae29941d48a6d006a35ac52f41d7806a04dc53481ad0546296c1538a6f0182075c588858714c63b041958a6683af00d40d7813714d229b411f83b512d900d60d682a714de06bc09b8a6908160a8c52d807314c20a1c059805701a20e840d88a5703d2075c0f08a65078629b45f480ff03460c7c3c980350ece0eba0f0c3a1081603440f08563155a0a540f4805701fe00d401e803306e2298a0f0c3a914da091c13a41d7835e08fc53683c314ca0a6453181af14be08fc53680d1035a0a9c53782a314b60e840d88a57026e29a4205834d03ae2ab41798a5119ae15da0ebc0ff00be158c2bd87ab045a34142bb8a50826f06b40d7813703ae08fc1e48a6c83af0a1c1538a6f0546296c53081d70182034402f81e104761c843e882b714aa0cc468b423b80e6034402f8d1f0e921d7c3c990cf0bbe068c0cd8a550cd229ac52985290a1e092c34784ab00260f4c53341e1854e11720ebc0d1074201cc07f85b50b76299c1f28a63007a019c35386af0e4e0ad43e882b704ba297c52a83310e2629440cf8793082e29ac294802103ad06c601d823900ce1abc39390da826f06b41518a5b054e29bc0d780d1036229b411f813714ae1c8c86d85bb0e4a299c355909a826f06bc0d88a6d047e015c07f81e9026e35dc53183b312d904de0f481af047e06b41518a5b054e29bc14380c10166015c07f8a670b7604dc7248a6300a600cc1a9835914ca173c1d6896a836306b41518a5b054e29bc0d781b114ca161c7128ec106be299c2e785bb03c22ab402e8ab514bd078652d82ab14ae09f411c823a836306c476e81ad0546296c1538a6f0b7606c453080c1035e034415582990ab2295c38881e10666372452a429984720c0a0d8ca63074e06c40d682a314b606bc1558299155a438452b4299835a0a8c52d8a6105f2295452f86530a6a079a14ad0c71ae906c60d682a714de10541518a5b00e6298414381af01a2158c2bd829514ce0f94531803d069a0e9c0d88e54852b29bc52d807305560f2c2dd83510b9e06c44b583a714c6156452b827d0477097c4ae41b18ac6105406880ff00be08e452b8a5f0ab2298c1d3838d1a0a08b4685819f14a106b602b81af01a2017c0d68a6919ea299c03a823b14ca06c42068351047e08e40818a5714be29bc7828aed05e60a3c2b18a6114a2067c665423b835a29a402b805f08360a520d8c1ad14d2015c02f81b114d6107414a41b1835a29a40d781b1075a040c5378755051e0d44206807501a2342c6828393051e034472f87210d4e03fc02f85631e0a295c81a822f14aa19dc86a422f851e347468b41b1881a01d40d68a6900ae06bc06881b1020629bc14787550d3235d42b1803b1e0a295a0d8c1af00be3f44061841f14de1594147875519f906b602b81af0556017c0d68a6d1fa208fc1da80c3036208ec53283a914de1b0c2158425045e29ac53382e50eaa431480188d900061d6c3588248836329b41da81af047e06c4532839712d906c62b18403076a06bc11f80d100be0ea4537842b084a179c5358a671b021d6468287270ed642d43ea851114aa076419890330572296c12e87c2835b06bc02f81ad14ca101c0d885630b0216142bd8a6f051e091c13a823914ae297c3d18aed05e617842ee8a6105de29442da866b0c2e067c5358b4714ce108c25d899c84eb0cb412442478d4e1d4485841b1835a29940d782ab00be3c1452b803b047209243578727218608a43618f46835f29740d78a6d048e06c452c829f035906c613a8a6914ba091c02c805f053206c4205840514de299c150807d01850a567e880c2836329740d8829514b60a4413a8a6901a60b1c0398d0b0e0e29c417280ff00be0f06530836185ce434a185c5bb04950b1e14a8d2285330a5452d81e3052209d453480d314ba091c0608403084e10842148a6b14ce29bc3aa807318e21c643854295852a08cc39d429584ea29a40698a5d048e01640d8805f058e367c14a8403084e10842148a5714d6299c53781df00ea0a643aa8cba858f)) (q (ReplayFast.packedGroup 6 0x1ec204ec01314a21044207809c800729540f18a59002629440a181d7000a039c52e81050016040c53280c500c606bc0018a631896158c1c48f5a83c7041400280ad215a004c528814303ae297400280c5206a1abc39381d714ba1f4453040ff83ae297400580ff2125075e005800501ca075c53441e187861f2a082c00b05ca041452c81d7002629440028a691dde039452a87ad14b9041617280a10026294400280c5020a295c0eb8a691dde039452a8a5d02863dbc81a41d782062994099c40917d1041600280ad020629940f485950451040e0098a51000a101c20a841314d23bbc04eca6f013a29aa07fc1e9000a02b411480ff14ba08fc5368f630b0204cc53240ff800a02b402f80e51c7229a453784070b262992005c01314a2001406280af14c2067c0058a5d01ca03845348a55028603fc52c82e71f3a08dc5ec8a6d020a295a07fc00b14ba040c530800f9962295c01d8005002629440708a5502860394534819f018a34b481681f314b643343558e048017040c0058239046a078c52b81e914b1002e00280c500262944530819f0016342c3838cf101fe296417381f1001e3d4a07fc10301fe00ec52b81e9000a02b411340ff8206004c5288a61033e0014062800b0f261a9c0d78a63015a03fc02f8ce121aa29547778aed03ae295a0d7c03d03c1002e0818a610026294400280ad015203fc03980750002002c52d8a67035e295c0f58d7714c6078c0f086a719b607c45768a5883e30b9c10c41e3800a02b411a822714b1078600280c501fe017c09b80631dde0fea0d7c103002629445308239035e29641738834835f441c081c01314a229840cf8005018a02a407f82e5020629640f0807300ea002452d8a6703e2078c5318d7714ae06bc5348eef01ca295452e8143025d06be07f807314b607c403a8a67000a02a46bb8a5700120004172801314a210b40d78a5d01ce075c35386cd1ea5075e11c8005018a02bc03390bf03ad04be0978cc12069078e0f0800900020b940098a51033e001406281e314ba03940708a6914aa0ec40a18f0d00c9078e0f0807314b60024172801314a2067c00281e31dde29540a1859f025d078e00280c50762078c3a88d61000a02b409b8e49047229b47888a571ec6086a0f1c3b121290786172801314a2067c00280c5015a1e4c68586a71a0a078c0d781e114ba298c09b8e49047229b452b8f631e0a086e53285630a41078e00280c514d23bbc0728a551c4e29720f0c01314a2067c00280c50f261a9c05780a9014e03fc21681af14ba039c52f82ef05ea06c452b803b047242fc6ba81d794ca0ed42f141b183d23b620d7c00501c21632082c1050f26342c67586a70e0e000c0078f9300ca088453183ab0ac6386c5324105800a0394534801314a20314004812f0ab2319c53186ad1f25040e009820b159500d625183128027001406280ff00be004c07280e114d2295401a8751035e040c86a867714b2122c5308a65032a0a5c1d58aa68207040c0828a58835f001424a8012835b144c27d4103a166004c002810514b2170431d8102820b330c01a8751000a004c0708a5501ca29a406283ab080e2d0c46c839114de299c2b18a7314b60a4456c81972119040e01a8751000a004c0728a69015a17042b18f590922299424a8d7a806b1d9c002801301c229540728a69018a122c2438a6514d60eac2038d4e8027330c52e810514b20a2c11a81030d4e1d4466d8035035a06c410d8013071d06b608186a70ea200d452e810514b20a2c002823519b603fc53480e7080e0e2c009821905ca373a01ac1030d4e29740828a5905160eac53481b1090e00d4535410381fe017c09e8a5d020a2964172908d051608d400284130206065c52a8eef075609241e680071c561c32081c005018a1b4c0d88a690756040a082c0ff00be42cc09e41039b2e0004124403588261d4400280c507220e4c1d5800d1dde1b543c94005835a040c5348105035e00d452c828b046a034407f805f000a298c01e83b1026e35d4353800b19b6086417283c0800b078452d807b020629a4082800514ca01640d7803514b20a2c068805f06a6075c685807514ce10840618a61054a29bc873800514ca01d45338421006a296470d88d50ace29b20ebc1e114b601ec0818a69000a299402c81af00be075c0f1839f0186298415290e683c729840d7803514b20a2c0688105000a29942108a6700ea1b243c58235084e29ac77e8721085229bc15b83310cd61f4427d8a550a223d820f0c10314d204140028a65035e00d452c828b046a034403981e31a023c1c68585630e321aac09b8a6306a6075c7608f6514ce0c2c53741d7835e00d452c8235020629a4355813714c600141dd8a64826f00f41d890b6820704140028a6500b206bc01a8a59051608d4068805f083604dc0818fd101860a9452d8073035a342c68086ab0ac639246258a62835b00140d68a64826f001453281ad026e299c03a81e103ae29820f0c1af006a296414580d1026e299c03a810514de397c390800514ca08d402f85631896298c01e848b19c229440a1822f14a9075e08281af006a2964145823501a203fc02f8ced05ca0d820d6ca61033e068c84c4137800a299419e8563006a001453281af14c2041452c828b01a243946264105826e2944201800514ca01640d7805f2142) (ReplayFast.packedGroup 6 0x18fc1868eac906304ac24b4809806a203c2688685036618dc81088c30cfa13ac28b878d0ee631fc43b47f3806a1a1431b90210cfa22b42758eb88fbf00d424f88c90046005c3ef8123061e221c40787f90fe620247fd8810901330e43da877d030e052423a8b050ffd1f7e24f812b1f09137e56f823315a50bee26f8dd880b7136475b403585f6016c01a88a48fa3101c1c546cb80ea01c459146c589fa3cfa30fc2cd0d890ebe04a82848133026403242fb8d960bec40487f885f70bec36587ee85f71b2c3e887cf112e187c24f812b1192118c02b8055101e3d243ef84eb075e189417d43af89a232543da87b30f7a1dcc3be8c3d0f2220c440890210ffe11244018367075d1f7e02c80550fbe125c7d187f308b21fd43ff81fd137e0d9c2af483180ae015459582fb85f61fca30fc7cf0fa21b2c24f880f0c3e2322365c7d10046005c4048123093e1b2a404c49b0fa11f7e02c805700aa0fec75647d190121f7c01180170246225c43287cf1156016c24c889110621f4443e48098f9e22ac44b81b300b620c4404887c9063015c02a82fa901321943e8cc390f7e1d1c3fa833903fa0aac3e847f788f23a323efc055154a1fda3e8c05710711f3e25183948f8b185439387c384b20c723e0cfd1056d11b641d846d186503ce309860f0c2a16740798a128f733c4457147ad86fe139442847ab8a0607f45b947a38a8e07a42ae479980f22e623c7c2d305fd1e2e2058b4e8197032c54c80d9151d032e06580cd17e11e261698eaa843b102c20b84111869003683e800d04391e1e037807514f91d7e4d682b113fd16ee2dd90ec8eb30ac44d54755880a10cc69b80848e7f115c23d473d80ba402239dc4151a0d1c9e230845f006510e620584388e4b387406086d48e472274841855e8e3329244e78e9314451c4e23c81208e23148480280628e1b044c558470b932228e2384c07b16191c1e05580bf08891c162848e768e0730846798bd08e03086c477811312051b9e2058bde80c700e4067814500c501a61d380688dcb0b045f846db80e60a2468546d581ca11121c4c389149101a66fd803d00d11b4e2c38da111b10ff6129886084230ff410883f88da318e427f88d28d8f061428146c58c4a3282361c3b719ee1c0a35fc61915651abe1bc8e0a8d430ce464987410bfe227a34cc4eb2025181630285708d233de401985511e891a3e31185a70c8519e608989d88cef16bc2b746278f1a06fc51285168c3714fc3e245e386f212322f0c9431366042c4874337866e34c469245df818e3c722eec4cf02da1bb43748c8b19222d722ecc10f11dd173e2e7893b021a042c4dd45cf923223c4089890484330864493422182161354110860718c517063308791076a147214bcb970dd90a4e14b82931775167e2a085b2879b0f344fb894f036e24722cdc91f121e06f4477459994762d944ab459782923a8a226c1910899109e0d18426867b189c19e423b85ae08ea173c19105cd1656039904e8083032402045938352385a2c8c40b142905c626a81708b1b08d477d4587881a2e222c2c4071ab515f60d38d168af713945e045778a9241422b9c0c7196d14c601b90468a531094433452182c622f228ac4d91cf509d60ba827489f701bc53b44bb86b63002257c4db1fbd12562a28f6688eb13344bd408981122ed2214c5c90b9a10a4585445d809e327a226c0c920e110d6130903a884f0a6c6a54423854a171473743fb8c1a2a0a1f3c1a30cd61b1a1e9ccbf18210f3e270843f06f20fe21e6c3cd037206fc4a043cd9a1a24321e0cbd7194d0ebe28a84af085a0f2c84443a98252125a1cbc1bf1be107ee11281fa871f3dac1698c2a871b150475342218c3608821c4ca3f0baa290a1b0c4db07b20dd41ff43599abe04f219ec53f0baa15ca0a9c50902a50cbe2e685c9054a17da196c0e103b10cae12c81fa863f2df40a18b32861713b465343038c4a191215bc2b71e350bf628382f988b23a7217ac40708690bce0c981c285cf051457340e78a8603fc2468b4503d6012c13c80e6858f160481242b986f2158215bc685068a0d0c80a867a805b00b40188e50856b09941308ba6854713545bc42998c6a19f214ac40f1dd10a460c48049030d0a2e03a8f2a84fb03dc0af427581ee06940af424b9da61054350424784a60a0a11ec23d17c608cc5dc423d846e08f45d2423b9ed63b2c07e8f11060908be1c08830845b19240a386db0f79088626a8220844f1f0c82d4221821a3a4210fc02f003e047210dc21b021a043c49c421b9292042c4dc421992ae042c4e641f3887e076a0f8cf130b95078e3458e9e83af18cc34488a11cfa0bfc1a184751f1906c60d281d2835f015c0d84135859a405a099c26d1ba60b72082c3211fb1040e12985cc81ff0f742e640e7812e02b406f8c8104b5028e309860b05f9027620481a30f25001e20480cd095a05343738cdf0eca1ae41e780070105017e06b8e188027136c200400f8bde17dc21285cc8017037413b8ef2800b0f5c723400380061e1c0058a550006028c00280a700be298414690f914ba29a42be800e8017000c00280e114ba0a345304003800a002c0818a650026000c0998eee8027075c52e823501fe2962001c00b03ae0014073809d14ce29540818a650026294405681e314b2000c35386cd19b604d4760856321a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c357490589361692357c9050d5d26764ce894909a6286a4cec4d109aa25424c8c49f0b49260e4d88e93127925ee32c89e9143e23944e4496b8b4e27924aec3991ffe150463c88f292b7056c4ad84c50c2a414a4adc15b098d253e0ae88cc87cf105c1f348f38c763cba2d2c8f30b4912461bf8490928b13540898e8088cb11944214941861e1f0249dce1513d924661da83ad182123ce2a085a31fae23cc0d785410aba1ebe0fe87ae91e7168c2ae81fd035e16ac3fa896491cb18946ac8f550cb2044c4aa486b941617444c747af8fea274a175c625059a043c435413f90360bac09f8bb088cb11943d748d3839e0082464c3750ab50a7e788829e918b25dc2d38a1c917b012c027818c80bb00cc423805c916b3f544b1489d86ee22f23d6c37f0ab5124627385a30f5a158408c889c87f7248c2e8890086af195c32c8a44835f0d5c2d2849f035d0d5e3208357062637440d743578a82168c2ad88b50a820fec1ab8d5087f73f4402988090b46212c1fd82250e790fee24883fa81f703ec74648b58b4615ba357c8c9118906be0d785a5093606bc2d285a30d5e06bc469891911ca3f442d182d311e622d47ff8207123b155c39e48b585a606bc2d28fd10b4623cc7ff82070ab622d4693860b060923ce0d788f29233168c0d782b90b4924162d38953138e3a4c50e48f39192008446248b5805e007c45a429f84520a7c13f48f18c462902472c1af11bb3c4476548c5918a25da464c8c90b4e28742688a3691a7169c49089c7143a221c51b48c9930213444bb48c592c6366449945a58b4a25b42d38a088b4b16ac2d28982835f168c2a0855d0ab60b4c0d748c38c8212a245ec541070a228244ec5a3200e3f442ad86110c16227245bc5431dad07c678881f0916b3f442d187f1108e156a456c139060922ae4048f44835f150431e8fd10b463b5c84581af1eed2296228849682a711640a9450f815602bc287422785a600847b58ecb1852089a450c4571095227e31084cb09da2682248c6110922400244ec45d08f5225e26a8ebc91231f74139488f964a25f2446cf4108562c7a444c2252001221e2688ebc860303d4180445b88b61f32440c54b0ffe34ea43fc09509d2062243ec68b039e0d1a2f4c4e90fbd179e2f385e9018521e616990528b0730a4182435d86ba160a2e1c6391e822c7c2e18eca82df05bc25a467fa08619ea31ac6350a96185a2f2c6350bca19fa43bcdb9103607f40838ec91b7a0eba438cdb704fd21b67f48fc68f8b09944ad4017802e1f1239fc0170e7d1c2600b87088f33005c3cc4727802e1c9a3e0c0170f811cf600b873c90cf005c4794691802e1a4222ec01708b910a600b8428856f005c15b402d802e00b22a5c0170a951f3600b87cc90cb005c76c4851802e35da080c0170201213600b90689097005c7ee4849802e419a423c0171cfd20ee00b8ff09073005c8354831802e2fda2fac0170be920ae00b901a903f005c6174817802e4052408c0171fcd203e00b8ff2887b005c21e4809802e3de221dc01708751ffe00b8fca8ff3005c7e947f3802e39423f8c0171e6d1fbe00b8ef48fcf005c72e47e5802e3592061c017018500ce00b803288af005c22b47e3836e0ce23efc0951c26062c1e58f968c0302541414515870a3d3c23d44d98856370a186c6571422145418686811f12136450189b50cbe180c300894702263c8a28ac30d0a2a196426c8a0104aa25144e481130fbd145628a830d09fe234c3068e9c8a2b12a426cc30d0a2a18dc26c47e18f9e185a26cc4d90fe2114c3d6801708f63fe41c2855311e5145624e85148f9f005c6ea4515820e0c3426c84530c6e141c526851502b61f3c3ef90590a9241923efc65f0cb219744e48b9b14191f3e28386371e7e3314618851b94e63b2a1cac5e50fc10c3632d8a04842b141c4e141858c6e39dc7f48f3e825f141c5b5412b802e3f3205dc1a502ea074205bc0d1025d02a61298f3d0205015e0708b82802f1f3c00b4055830a0b8201ac34d06d1008e0fe87f4802f21341ca849f0256005c7c2830e802f127c01a80b70152008c00b80550936048c5c0888680ab00d4264849b0fde1fe44078d9909d21f9a01ac49b006a0154186805680b3319c5a940578046005c08f80a9093e02dc0e988c900ae0c3c7a48ae116f608dc1e48afc80ab00d424f8023002e047c7a480a9016e074c27588c900ae0154415880f10ee06e46538ab90f1a08cc7cc40559e920164268805480b3008c00b811f103e1fe40dc83c10b463e1a02ace8300aa309c40b40559b32329c3f74035893e1f7c01a8055162e222202ac1b3119202ec05b805509d6143c0ac8f6b10fe223441c888e80ab06cc4648b25061a21fc446888f110218842768214806b015401a87df0366127c4648059101e1fe4408862513ba085202cc0550fbe06cc24f88c9006a01643128c390f7a1e4428d821509d62c944e188c5191221e228dc7f3116d016645a880911c9015646e849f0fbe0e8461c87b30f7a30f43c880590c5219a401a81b3119202ec05b805700aa13ac28782151932146c3f181590fca0c9c1948feb0dce38a459e4059893e23243ef81b30ffe30e43de87911d761ed43b9805900aa2c9445684d11062111c234810f10d91ffe314880f0ff2085427584ed164a1ffa41cc62104290c3602c805700aa) (ReplayFast.packedGroup 6 0x133450d416d836e05b250acf5107ba0cba506cec11bce1722500cfef058927fe69583fe93ef288c6028a1e93cb02b405785f693c70f6c2e649d193ce32524d3c39b01e525d62b485ef047925762bc908a927f152422d459da1161672475c21311d5116e5fa845b00650afe1fc8ec1057d23fe20d8444858f40b416388608ad323fc5054567a1fa35d40638a988acb15942b38569182d15965e4856517a524965e483ab1799003e00785ca92472e8454482631775246605680bd03a51b5620d86d4922b359c0e94003807200dc001446d819e071a15fc2bf08d923e647c83b507623032486c91912190f4e1e98cbf1da1243660f83ab182918be2d6862e91ff302450848f9983e0ecc60548ab942e133c4a4473f908e22aa04bd06d20f60dfc2728ff91a2a012c39f8af7012e02bc06f83e3190523b61d78f3916623b1c0f5807b00a60d5409548e593b6135449f48c580f601dc78c48b5a0da0dfc57b82070e7d221e4dc8503138117a62818803020e17a243bc07b00ee0a0a436c5af11891f7e1c180328cfb19042d945e18ba226222cbd0130b2e2dba1e6c4870cf90ba61bf805a846319644f1413f827e27a409f865d0c4a190c3da872b05d223e411885e111fd08c609f82e9121a1f7c476865d0c4a190c3da872b0462245427889c8846304fc174890d11f2197431286430f661cd43da872b139208c4190892505f6197431286430f6a1cac3208311027e0ba448688f90fbe27246dc81fd0f7e1d1c1e681d514291f7e4e4865d0c4a190c3df87470f6a1cac43b42e985d204fc32e86250c861ed4395892313910ba6174865d0c4a190c3da872b027e27244bf87df14023e544ba47df85d232d2323cfd9134d0ba609f89c90cba189432187b50e560ba43df874710ed17867ca89c8895f0dd425742e993f604fe09f890b05d204fc32e89d112ca26c44c586490f7e1d1c69e81ff028a3e2a174c65d05d2178409f89b10c921efc3a3893d12ca1f8c08582391f15178609f865d0a66178483c89b1192e28322f0c5e10cc223944d8888713b1178632487b50cb218644ae87a085d3274409fc2e9027e197431286430f6a1cac47785e1122e13c448145e1920628bc45a44678a8234ea1cbc8cb1cd220a2174c13f0cba189432187b50e560ba41cb85e109321c0440d84668bc3197409f849f072f190418886250c861ed439585e105d20c0c1cb84a913fe119e03089b4872f07545c986250c861ed439585e10f7e1d1c1d083c707920f0c5c58b91171a0ce401e834d01b2101c7454303836e23ca174c9331046258a09fc13f0cba189432187b50e5623ec17489011f2a240a174c6250c861efc3a387b50e560c0a118c6251b721a8c11882e88607243c43b8902827f27941cb84e310da197431286430f6a1cac09f86470cba189432187bf0e8e1ed4395865913ee0c0c4b189b91312133469e84671381191e4bf89771f2a266209fc9e5072e21b42718dd90cba189432187b30e6a1ed43be87730e5604fc4dc8647192e2702323c4cd0892191c401810706ce1f7a09fc97f027d27964d9839710da18944f98c9713c90e5e4368a4f14a6197401086250c861ef43c889b9138a06fc1cb8ff709d610b459289c1137e0d9c5984a53949e26ca528c3af00ae1802527c86d0cba189432187bf0e8e1ed43958a4f10ee0082527c6410c4a27cc4f282550d1a3e22436c499149e197431286430f7e1d1c3da872b14a621b44e281bf1a7a14cc4c4486d8cba1894321864106221efc3a387b50e5636e440d81fd020e0084273886d154a06cc528833894a727fc4b14a5185562eac816827e949f26cc32e8a378c4a190c51b87b494831c0455f4a378e5627fa517c81b03fa2896083906c942b0ce4155823104fe40b45be4a13823604644234811966220447634a0d921627b44ec8c8913bd248e491882312a9280647f897f132d1c06380821b122d27fe40d81071d6117864d985e1103504fe4dc8a23027e245a4fbc5d111460fec4bf8988931b17444c649e5921e32244fa44678366119a4f1c5d120c5085e29f85d7042d27760a48b6e91e7250c0df89508a67139c299443981b210e221ac0c7086900b6014802c835b10240d641c581ae07123f9c8c90fe511ce2d788f281f711cc07d49d589ba3aca2c9c0e30b2523262a288c88f0f01c43c3457b88aa15ea0c0c18108ee04824e3c4d1187d09ae30e826a83af0c1c0eb4839814e20e2259c31509651b9e14786e6937702f480c41358c4a04d24d7c0d5219d017e0cb805e835b065c0d64007833a001a424cfd11091268630e8e6a838b065c0e2484d9fa221324c8cfd10be925ee00f809300a234524b5c39b1bdd25764f184d113b1242632e8b5888cf05645828467120b03e418c45e986ce17a2472c909135e3af44ea48c591e6308c517465d8b4a126c32e48b592161fd4481470d82ae391232ec1af0cba16942d1870d13222574010470d918a25ac38682eb11691c3649085a711f51abe0d78c391361197648285a50cba127c4ce465d8cba272432c86af035e26244d885d11de11976357865d0b4a06bc2d1897b0e1919762d281af0b461974386c2b903fa1c3450f8d9912a91c363868937129224f42e888e48e1b18644d086630e6636e430c870d13b1268645185d10226210c4c5496b835e25ac4b246af932216940d785a312ba)) (q (ReplayFast.packedGroup 6 0x2cd44288a0d0c2a0bc45178eac8153003c7ff80b912da18cc45485ef0ad20b4c52f8b35047a151445682a6801f11ac50489d312da084c331898f01720e1c0fe8207040a0b841fe89d30172284431489b50e5230f4331898f0c6211ac50488a9061a0bb43368a0b09d6150c12980a91062003c05e84ba85c324444e989b505c20ea60878b12870f0c24344846b1412274c4b682131222198c4c78631136a02e4508830d048e282c2b4853f05da208c4a3849d1f12280c502844913421dc463f42ed8a7e18a4166872f0e521e5c61e8735134215d475f82ed088e0e1c1d443fd8ba60ff42b446639222274c4da86930e621ccc3bb849d140626d412e861d061a194c2508a0709a2198c52c8be08d2725fc589446b8b5a15bc0fe89b508d60d9c250849d1222281c501810f16ed0dde54a8974817326d4316837713a60b3405c89ef1e36244424e850714061a4c50240b986ee274c05c898f168a168c2d68a0912da084c4ee4b4598f60cc41bb830894b32d1443540b986620ddc05c8681093a280c1bb89d30c5a168c2d68a0912da29642788b79988e251a52cc72f0f2e19ec52c85d30c36282a53aca590cfd27767ca82b11a510dde4ee89ef1c2a0dda4eec62d060e1f021bbc911140e1a04316862714060ddc0858e2d128d0dde340862d12da189c501837705c61cc43788a751ed627744a3437785a622a40fe81ff131e41841bb8e6c8c4f1344087862705931cac3b982c8962712745014a83821e280a15bc307056d29d63408e2c94b3377454142c985be181c771426f859209ba4fcc6150c1a29d24adc99f056225f2479cb7912d91c26103884c854f081c10280328007000c03240f3854e40f4787858105de03ca181c075081a342a159c0d504ca36ec0db82b2842323cc0dc830313f1040e26d81030421147e26e83dd14b22c4c4ad86110a3e1c225c4c54304a62e8c5474ab18c3a2ac22b5c7b50f661df461e856a89b313640734b8382422afa5c0ce871dcd2dee2028c5287470e8c17a48fd96f623f4158890096f70ac44874b799a7a263a475c0c11b0923a647588e896e70cb405e8d3886033d84612421f843e0474404830096df0dfc2b043498cca0d22209cbc908262f3a5b2c5ad0ca92d8e0de8ff683f7093c0fd4b6190121cf25afcfff0066081c3f94a778c7e202453b803296b7081c1c28cd496a7136c7624b4f9d76326c28144f986fe13e25a6c2d717cd2d1e09482fe968b0d9c705469195fa1a4259ec45316792d0e1bf8cd4967b3c5c7cd4b3780a600ca4fdc5431f3d098e1318be48853108421441f183d207c24c6c98d13f52cd62ad855d00a61cf2596c37507062022593cc8d02e52c8e158898883af0b4c0eb4b1f843e15ea3f0c1190fc12c5e1ed8e12962b136c2cb4b1185a641847364b0d8c722b8a585c5e70b950b161628c5120b90a0603d807705012c0e7b688cd15fb0dcc1ed908895f713a40488bb686f713a4048837a819303246fc4af784a21802002c5e700091c2662e85c90b9a02343844a2f945e1722573c3db00652b7e33a84d994b2184426c467589d2199c0ac867486df0f6c1b7854f06c52b662208ca495a70f5c20f90889597106c6124ab582362782559c4570fc12a9e2748c6e954b331c7468d1495430f1c1e48b308be317c42e58259006529661ee8d7892a3172c2e48cd314b1136627483dd1c7e2c4c0ac895b09b1005e0ac84dd1d360a4400b48cd92a204aa09ecfe9119a04f254cc93909aa26e2547c9e31321091e129824713c6024c4c84a63859639c251ec2471ce2024c3ff495184b226422b5cf730ad63cea425c3dd01511afe35f84cb099e254235fca2709a62532195c2d9065518ae2a4884a8bf713ac2f245518d7e17ec3018ca08657154419542178c56085a299cddd0a6507ee2a681fa93c7153c4f143e7899a28f20b7c4cf02dd0e9614d83e684970e94125488d81ae358a41cc4e5107109a633082688b87170c7b54879911a3d048398ecb10f209344158a6305092a0e1298b631a9129f631289da875313ac1d4489d885a227a24bc2d31f7238021bbc5410abe0ddc57d8497113929ee1698e008f730c4c3dc4a7782720bfa111c223053d1d5606687548ad7174c2b547b98c721ee47654a75844a0c12509c61114264132450c685114123c63218d2511e11cfe1c283770e7d22760fd889c94e73f0476548a18c7219fa24bc24f114107ee16a81fa8737116c01986150736125a362c13909ae1b1215bc639056d29c63428e2c94df096409544f989ce157c50984f894db2d6c4dc45fd822617f45af864294d72664278893694d31ffc2334a6789322602532c63b2071298e342834718da362c3f3410387ba040a530c4990d19279631d883084230f7471f832f13ca107c1084871891a2a5432083c70b65088e788822310e1160e2c1831894bf3c4418b4a5d9f820c5a4f4cfad13d1296e2d18a950cb9268e4d184d113311d663ac8984845310ec20041f583ea211c0598228879b18e41e683048eb31d644fe42a984ae0aa252cc3d7018517b61ba8cd4802b0d4400a85868bd717b42f580c28ceb0f7426d8e59098a184433a8e3e85d318442e4409785d2025a52bc5a31c16197252acf5707fd294e60a83a71819293e1c1855e84930aac6c1403b80760922517c42b065d22ae45584d5099a2532403c807144e) (ReplayFast.packedGroup 6 0x45e7d482e305a21d1c7ec8d3d028a065408b84d10fb9073e0ab8b6f0e02073a101c92f12c2042c47b41cf82ae2dbc090855d0c1615842b78a951ffe097415e8667188a073c14f84db07e20aec33f8203130e25dc49988fb13020ff44be4203952a17bc4b3823d06ee0cec101837b0b521c2c49081b912a50dee56e823315d10af60ab8b6f0242157430985610ade09743338a5f188a073c1f887c904060846108859a84072adc5648ab9159a0ed4101401580ea00520e7c66707ee0a120abcc4702ae3b2443f80f7039e18042998ee6839f0af40ab8ec910fe03dc03c81cf054e0dd4178ce13062a3d5a0e7c1571d9221fc07b81cf00f20bc473c88470a7a157a178c15702b221fa15ec1571d9221fc07b80790c1a183c3058ba3057a1fcc2af864b06f21f342d942bd82ae3b2443f80f700f20a9c464864b012a0d841028b070c162e8c307860d011609340a882f106f61a3431a85b2839f073c2a18ba318be0a9c57b8032839f0dd458b41579bba055c29b8c4682af022c04a84e91e2a3d8415e845707c6073c2358b5f02ae24140c5446b9662022c2ac8a50839f022c2748f150b2618240e74457812a13a4018802f003e23241ba881117fe2a844ff42bd9d8e038c22b41cf854e2942045c4b7011615647098b3108320af40e78aa118490af62748ec5011611ac1038205096e15642aa8aa11c2621fc59884190b660af479c831508b50af615e820e811711ac04584e9075e13e471484ba8a7b0dd4294c24f006512ee764887f01ee02542748159154912de2358fff11922d7c00d812a88d701f405380b50ffa115e7638e1306f21112124c1bd0e8e1bcc19c824918250dee21d837b10210ff60dc8b4e8753134c085882303722c9a1c8c72b0efa2d721a2c0cf199d0b866fe85e68477001401041cd9bf60e44607856d178d021e0e680c2800b3b2c12c8005068a150c333863f05a6297c68c8f6b04762b8c1828617067e06ac02e8f43010e30ea07dc8bd0411022619b830c810f22f419b4005800a152431e834505a63dac30b808701f602240bd83fe831b046c22b40899e8a0482043cf6b05a618f40028e47075241840438c29060a16047db40879ed60b4c2a480051c8e0d1476582591a3205442f381cd031a021c39e40059d96095c1698d1920c23dac04483fd05c2001406144479efe3e021fec3a905a6152431e86171ed60ff482a868b079605240eb84471492273410c8957124e28cc51d81b909da1772223c4470a920b4c0d78f450d7e1c0432487b50ee61df423484b5142d0ff67b582d30a923b2c68c90550d160224294815112a10f4e1e9800e81130ea42a4863d068a0b4c68c8f6b03ae02ac333868b0c2e3d5c61d88cd0112073455a84a88753116431e82d30a92185a1a2c3450cca3a121a2c665188e3dac830866505c20b4c68c815f1876006c017862b0c7e08ea170cd6917b502a632085ec802f00ac4d3845a801f005c00789b50b46283c0d7865d0f5e2a5200bc2e1002e28440548947001e283c45483451c2a0e1c4e9813f0a86123456f8ea706ce28144df8a02870f38547b58ecb1632055419b830d04b2093c01043458152251c00b8a1120f2005c50880a9128e003c4da8a0f03fa3c944e98ecb03d63dac0aa82d30c7222a4503805d040e012c010854320ca3d1422389c714050b8600b8a1101522a9c4a34017802e27bc4da800f141e349417081fd0152251c31084e91cce281c1a280210a66025450189c71a3611240838eb514090d1650387b50e5602a44a3800f141e150c56f8a05190a15aa170c00f141e02a44a384e9002e27bc69287b3187a1eec3cb87b50f361dcc31086691cce281c170853d0a82150c5048569141600842b88f730c021b4c176c2430b7d0b86054894709d2399c50389b51d4e157c50183671f7e043c4884017801e283c69287bf0e8e02a44a388a905c2005c19089d305a62c6418b8319140a05540a882ed05e20cdc423830d1d4e0964501886b099a2e1a19bc383091a39e2186c8470d4a04aa178cddd049a093c73c843d10210bb605489470642274c169831902aa0c5c27188a903d60bb4103805c85db02a44a3832113a60b4c18b81eb06320554454805d117a06cc47940d58ba619ac75083cb096d005e054894705c214440078a0f1a4a1efc3a387b50e56188445388a90f4a1f4c19b8335051e105c27581b3032e035466782ed141626d400b8a051912126450142ed801e283c19a82ab066202a44a388a90b6a302409f896d1fb2263c4da82d31c020ebc0fe8205040e0b8c22b8a8285c3003c19886690d1a2de4054c0a9136902e626a85fc815305840078a0f01721974054837f012e041c7c581fd19a902e60548543001e283c75387ad03fa168c79289fb13a502a60078a0f1d26280a007c911136a128450380a903ae27bc0df82d3001e02e4508849d1406043c5a78a05145204840ea8abe815312744e980b914221284503800f1406043c31880a913de1a245b28a0912da084c1a1834515b6060657081810ccd02a616683210f8d003e0548541001e244418389ef136a128450381bf05c102a64da800f01520bb4503868718890bb618389ef12da263c0ff8911037e23cc3a0872b07520b8a054c65301510b8616980b914223e7c7a18a03140a043c5a740a9801e02e44548fff0152150c45b8a951c16))) (q (q (ReplayFast.packedGroup 6 0x2f3213cc067179a036c5be81cd89060ab45e44131880a2f2a01dc27d16d100061ae8a8900ce2f3413c8bc9080e000405780ad014e0e945be87ef177e073401d81310747019c5e680c507461dac682858480772efc5d0803b1a7e0eda1d2c067055a2f321aec067179a000413c8bc901b62df4156c487195a2cca13cc4830003019c5e680af015602b45e784090002144c5be87e701c22a245df805f179207341e1848908fe0d720e6c04d00ce2f340628d6106bd017e5e7805f179602ac05680af00ce2f342898b7d0fce2a2403780e1177e102402681cd04ba09941308ba11776108c7378bd30b6a0a3c3738b4909e637a43b641cd815602b40578067179a144c5be87e7151203845df804d0f521adc68286ab06be00ec2c281318ab22f1a02fc067179a144c5be80e1177e02ac05680af0fce2a24204804d06a2017c83b87a880bf019c5e6804d018a02b412e826504c22e845dd8e6f0b6a0f443a48d7c8003019c5e68bcf081201340008bc900be2a240e68b7d01c22efc01b80df179604c43aa82ad16ad037e01b80e1177e037c0338bcd08120134062843316ae1da45d586b50f52097413084ba839b019c5e68409009a03145a581ad836601340338bcd1a0a1aac2b9831f028a2b8407a8585026f1fdc5e340df97a6037c5df80e116fa01340338bcd026e1f543b58767039a1e142ed81ac839b013468290ae826f2df40378067179a013444640df80de019c5e6804d018a0a3c06f843880bf00045e48bcf00be2f2c1a88067179a2f3c02681cd026e2f1a0e6c03d1d122dea09bcbcb06a2036c5be819701ba2efc0338bcd0812013406281371776335c36d4137979603740338bcd015a04dc01d82791cde15647db403b975600ec5d0413786a2019c5e68409009a2a8a02fc067179a102402680c51c1a03745df8067179a102402690b501b62df40338bcd081201343b587671a0a04dc54f805e826f03745df828917760a3c5e98067026e2f32000cbcf039a000209bc08f07da108c5e38bab026d07360338bcd081201340e6876b0d560ddc5df80dd01c22a24235857286ef0a345e2435f8b1a14c20e6c04d00ce2f3406284328003019c5e68bcf0812064c54480dd01b62efc0e68b7d00ce2f3402680c508d61dac3b386ab00be000403241cd809a019c85a8bcc8327019c5e68bcf08120134062806f09162ccc0d08538826301bc0338bcd08120134062843301bf1d9c04e8bc4809b019c5e6804d076a2f42026c0df00ce02bc026857f06ed013606f80af0262064c5e38e1b06a6158c4ae80a7039a2a2402687fe839b2f4c5e780c500de0e945e2419380ce0ec45e641318906037e4928067818a039406f8bbf151200dc033813100d601942ef8ba10326115c7994193839a2f4c0728bbf01be2a2403381310bbe163401b80c500ca038c5be8193074201ac5d080af015a120c2bf87cb179e122c2448ec10be616cc1a5835f16662f2c2da849d081e2e041e88ae115ae1d8a098c1cd17a6038c5be80df151203945df80af015a029c35386a90e921ad409883a1091e2b8425f8bcf088212dc5e383b317a215fc3e58ec10be60d2c5e585b5081e0f4225bcc4b06a60ef42c785890ade11fc25b444180de104c22044bf89062f2479983ad17a20edc2ac8ba08977108c5dd413181c62df40c98131077e003a247c6a9085f1ad4555413197921ab437d86a70d9a019c0718b7d01ca2efc062842f081a104c5e58487166637840988b6901d21aec0b08dad178910be35387511bf623645e383e51795019e06f8a89006e01bc0718b7d01ca2efc18f848b090e104c217806708821a9a217c0e316fa0c7c0a28ae10823122c07a837b8fee3cca033c0c500ce16341e4800e839b037c544803701c603141bd81cd179e10bc799841100ca1056243831e882310bc5e48415039a2f3c0728bbf051e037c544806f01c62df406286a708221e4c0c88b68885f0734159c483179d07361bd80e5177e0a3c2e980df151200dc03780e316fa031420b819716a233443c98d050d561ad437a81cd1e66123c67082b315c205a459f82b103810ace0718b7d032e037c544806f082e03140728bbf051e0dec5e38b510d56174c68281cd1e66123c15980a7009e122c599847f091210bc0f780e90066390c12e8caa891f038c235c48b063d07362b9831f091607345e444118d4e03945df80df151201bc0718b7d082211064d78bc48823039406f8a8901c62df423586a90d6a02bc05580ad014e10542088bc917960d6c85184bf087a1104555850f1d8231ac570848f0aee15e425bce8708b911ae35486b5177e0edc5d044578ab21632159c06f0f261c8466886b5006e2efc5d58ba1056633821bdc0e316fa0dec0c9c19703260ff65e783f7890e2cca1bdc37b179210540728bbf051e037c544803700de038c5be80c501562d4435583f719c2018c18f833b15c204e43fb43f781ca2efc2c683b98ab22eaa1bdc0e5177e0a3c06f8a89006e01bc0718b7d018a02bc05383b906a631ac241848b08fe2f3c599831f082e065c670842f175603a40f78b3686ef2f3449283b11c362f1a19dcb7d063e05146628ae0822f0ac40ff86610f6a1efc38d872b022e09ca128c251100e097415e899c84a309444d142bd95be0082128c157133908f6048838307fd03fe073854301fe094475483830e4d) (ReplayFast.packedGroup 6 0x152481c4085800e00345be805715c201240bf8001010a069c62c84a503a50216003800d16fa015c5708ca304ba05fc0268bc7007a034c21680011666371c1e18bcf17a210240d0808107de08340d28b69178a01c40428bbf17e60a3468940859a2209dc4b382930a590206024817f1b8a0fe2026c007001a2df40268ae100af050413e404d82fe1c4a003ca89001a2df400381a516d2037c5998085178e0504570847901de2f1404080b1009a0334090816103922d5402b8bba800f02145e3808101be2ccc544800d16fa00040a08ae100a203840e8832d017605842928b69179e03bc0038bcb06aa1fe2070c085178e037c599814115c211e402880e103c6049a070c081001a2df41a080df166600040a08ae11d9a074a06fcfab001a2df40d3813c810310b406f8b33010202762458924810302740b08a89006e2efc0408ba1175636ec69f90b6810302740b08a89010a2f1c01b8bbf019a014c2ac835f0d521ad421a80e10101037e04e8161151202145e38037177e03340068b7d02822b84028817516d2066406f8bd117e60ed485b86a90d6a36ec21a8081174203865dd825d1a85037e54480df177e01bc1de855917a62e845d589f081bf0f1c2168925177e2a242ac8ba117560a143e240c581ea1fda04ec085178e02745e883c7018a0376030800e818b00345be80011b8e2f3c204809d17a202145e38bbf15120334037842d018a24941de8bd3051e037428882ad0d3903760e981d5031e0cc43c540c5806e03346b090b6813b0274053c3b5001d02761d08bbf010a2f1c544806f085a00345be80011c4600dc85b86b11b8e0eec3b78413216a14440e9818f06ed02161d88a89010a3f440068b7d009a027412e8e350d7a1dbc629851116e60d040538d9d034e2ccc0a08180814f00345be834104ba38d43598bc5009a072441580a705362f4c3338ecd102e10940bc8ae1179e2f2c5548b68814f2f14066806f0f26067c0cd8b3316d203f47f482d306b102760068b7d178a0134066806f000202740b08b410d660b0c143829d0f26067c0cd8b3316d23b2c7f4409d801a2df45e2804d019a01bc00080a70ed21d9c3b082c3050e0a741508793013a2eec5e9819f03362f3c2dd8b3316d222c45e540a798a6144448a408595122efc053874d177e2a2404280a78d6e1d8c3b587a9076e164412e826117422f4c5dd81eb08460a9412d8bcb0b6a43b2042cbbf008601bc68286ab06be16145e4848b1666019c3738bd303c20d2c1b5406783420aca02fc48b17910136205840917a6205c5e7400d801a0c640d9800d028a2b8418f80f503560d6201dc92508650036169800d151206cc20a8bcf032e0514570831f01ea033c19d8fe9091602f45b48bc9082605941bd8137178a00dc03780011bf61d4c68286b51a160204146825d05862efa006c1b3082a2f3c0cb814515c20c7c07a80cf009200340d58b69091631d42098bc900e22f1405f80bd009201dc30986150002058402681f700660d2c01d838b1a0a342c146829b177e2f4c13b8e0904b607e40f189c30b8a0dbc2548c070bed01365e48bbb16aa43340088d05071600ee49283f31e650036169833a8003029c05580010c1e017c5be803b151202140b0800d028a0cec5708049043d003601d8a8901ba2efc0068bcf00be2df40338bcd009a037c0628bba81bf01cc144888c818b00ec54480dd177e00345e7805f16fa065c0338bcd0a26102400086130c1e1854062906516d22f1403883331999021601d8a8901ba2efc0068bcf00be2df40338bcd0a26102402680851e061bf2042c03b151203745df800d179e017c5be8067179a07141998bc4807700345e7805f16fa019c5e685130812013406284330ed21ad4775808515c2017c5be8193015605840b2803a810b019c5e6800d179e017c5be851308120134062803f02d22864041405f801a2f3c05780ab015a1f9c0708a89177e06b4570805f0dc2021413c8b69033a059c70f408580be1adc05580ad015e1f9c5448037018a021202fc1ad15c202ac05680af0fce2a240068bcf009a3414355857302822ccc2458bc900be236406f41ad815602b405787e7151200dc0708193001a2f3c000860f0c2a01340338bcd014e03e413a8b69033a06b41ae81ed08ba0d2c1d18bf30412156412e8bc71c6a40c41b543a3815602b405787e7151201bc01b80e1177e019c5e6800d179e1024026837786ee159a1aec0ab015a02bc3f38a89006e03845df804d018a2eac5d0853104ca1aa435a8084835b03845df80ab015a02bc3f38a89009a019c5e6804f00a22eac5d08bc70a62099469f8e34832700340008615207e019c5e6800d179e102400080ab178a0c5416981a31776064c54480dd01b62efc5be85950a260ccc37d833b08d9064e0008bc5062a0a4c5dd800d179e068c0338bcd081203141ae8bbf01c22df42898193219a06b45e4435d80020c545dd8bc5052600345e781a304c2019c5e6800d179e1024062803719c90ab60d0827d89162cca06fc0df179509e600086130c1e18541308278801b00345e3848307462f22006c067179a00342038483179109e68328bba801b2f1405380af015a09f45be87ef177e0a3413c8a89006e01bc000804d018a120c2438bc91666067c00686c91aea05043ad8bab15c223640f680f910a22f2a13ec067039a)) (q (ReplayFast.packedGroup 6 0x1c0b08035151205fc0bd8b7d16d206440168bc7006e2f3406b81c30df21aac4a540379f060032016c03515120fcc01a8a8902fe2df40bd8b69032205840068511000e2f3406b81c30dfa1dbc0168bc9080e00ea016c035151205fc5be817b16d206440068511000e05845e680d703861bf43b7802d07da04c4219402d86a600d4544817f16fa05ec5b48191001a14440038161179a035c0e186fb009201dc02083b517a2148c2ac806b10fe00b40194035806a2f1c01b8b69007b03dc3fb4037807a2df401b80c7001a058428880071bee1132020c53b0906249201ec03702c20034003817516d200f45998535013a021201ec0ef0332001c6c98037018e1acc0414035818e003401a8b3300860584288800716722f3429a8b7d1bee0bca01ac00d02c214440038487179e2ce45e6853516fa065c0e186f90d5610442b9400d8082014400383a101fa058400683e9151201645e380430109003602c8bc700a201041d0800d179600d407a83c9007a047c024804f00d22a2201ec059178e00f402083a1000e05840458a89010b02142b9408b806a121c5e78bcb00a2001c1fa817b16d21314256891a806b014402083c9166600d45e5406992ce2b0201ac059178e014402083a1000e0efc5e4840d002223640348a890eae2fcc4b38c67006a344202cc051078a010201ac17b0069015e7278de080a32f3402880fd000e015c5e3894b0d5a1bec5be80d702c22ce4544817b16d206440e18513039a2f3a02bcb7d00ae0314599405780820eec6568bc880a32f3402083a1001a001c0008057178e01441dd8bc90116371c08f8c59179e03a459980590369022e5e680d3000e05840bf8a89006e384202bc00d0242001c0b0817f01c10106003800100822f1c05d8b7d00ae2f344a586a70ea21b342c28bc909162ccc6f08b6902ea06c202bc08b01762df40208bc7000200f447f8bc900ae1a9c3a88dfb18ae104a02bc00700ad02ee05d80fd801a048205dc041178e02ec06f8bcc81c32ce454440df8762003a05dc001019e037c5b480bb01c21a9c3a48c55088a0fa45e7841b1796402c5e440e180822f1c01e80070116019205dc041178e00f40b080070175037e0208bc7007a0584003817b01772a2404186b70d5615cc045c041178e00041d88f3311fe2f32020c041001a022c5e484a9000e18c474385530aae2f444b383ad11e9022e006808b16d202ec84180e901f203d459980df0a822fd206fc19906a6001c7608fe117962f3c6f084ad07d501ae2a9806a817701040ab806b0a860082035c4891d0d01060068e8c805b1ab435c80cf00e2001c0008ba1005a010403583bd15122efc5e983f307da0b0c10e82870149022e006805106a6001c000807901ee00cc423808b16fa120c5e78197024a0584274817b151241bc01b847f09120e74784845d1246111437b85131799022e07b81750e4500360068bcd08f22f1c1d88463000e00f44a586a90e960db2026c8d9179100d66f08b68801b118c0038479178e00f4006804d17923ccc01a874f0d62015e2b98065151203442938bbe809b0efc565400d978e00040068b7c80230d442068aa30ae50036067800d002223fc7994011819e00f400380650d4e1aa4366874b006a0da45e4801109161ec4599400d807a001c1d083bf00ca2f24354874b0069001e0268a89018e01bc0038bcd001a2df4000853500ae074c6e3818f178a022c1d083c9077e0f145e88bc908262f1c1a6838b1a0a1d6c68586b1051a0a4c2988bbf0e7224c2045c00d16fa00040038bcd0a6a015c38381d280af00345be8007179a14d40268a89006e031c000816100ae0c042228403083610645e48bcb01060d44359874907a216d4045802080af001c5e683c5178e0efc5e4834d07922f447e883a102c200345be8535009a2a24063806f000202ec1af8531177e24c45b980570e7207245e28b69052604040ba8bd315c2092c0a081a307f902ee0268a89006e02160638e0e81031ad404140579fa22f240268a89018e01bc0038bcd001a2df45b981c9178a04040cd8bd30aca0a6c39d404d800e2f341f48bcb001a2df4026817716d205fc57080ed030605840a08b330afa02142438e29179e2f145df840f095a0a340688694809b001c5e6800d16fa0004026853503a501360038bcd07e62f1c0068b7d031e06940d481a716d22f3c5e28b3300e205045708527177e0fa4068828d17960d3c20786c10529001e0268057001a2df400080070a5e074a003c04d00ae001c0068b7d034e02ec59981d5028236fc7178ae0809b000402b800d16fa013405d808103a102ee0068b7d034e2ccc02b814115c202c624c8120810300040068b7d00ae01340e5820c809b01345e4800d16fa000402b81d3034e2ccc0d28b6900e22f140c78c6d03aa24642038007085a2494069814115c238bc6378bbf0dce0a345e98d0b0bee34145974057809a2f242038007085a00345be800102c205fc0bb818315c22da4076892501a6050401c8b33034e015c0ec808501022f1c1a68487179e2f141c580710ea6341436f8d0b1ada05341438bd3095a1f9c2128bca810b06742438bce810301c47148bc5177e0a3487e83b917e5015e003800d16fa060c3ae404d800e10b40068b7d0002013402b8ae102fe01240428dc701020d6c76083ef084218ec10681a51dfe) (ReplayFast.packedGroup 6 0x26e4224877314da0d9c30c865b04a21e840268e0b0b46271c0488a8f1a8a1232028c03f0d0a014433a813e80a32c6401f404d9392055c2f0403f8cd219943428683138a00fc49c89b308b20bf432e86490f6a1ef437587910e02165a01fc9b3127206f44dc8873138200fc17281af0c923d343de87bf0f221d1c5b190130672102406c84ef051a010e6e58c70807f26cc49c81bd136204fc3128c9317122c8c4b1403b8d0a04fc2a1866510ea00ec22886370a2a2c7c433403b8d0a04fc2a18ea702ae19d44e080390c1a19cc6718d4310c100e62488681139a1a0c4e286851366240c0df84cb0c921ef43c8851709d6147421687bf0e8e1edc32d861910ea1a7c19c82ab007200ec4e488ed0bc100ee731845119c6179457e869102723c8201cc875160604fa01bc213000100d6308855708f500b622485e880233e9451c400d9f5600342a082b903d221b424b82f71f4d003615c88dd1559001e56a823915d5000e5168a3909da2912000c001074200440018bcb000e0efc1dd8bcd178e034c4a586b10ede408a000c02d179e00345e38011006e2df40038001006a319c356894b179a106c6b8402d89060042006c01100062f2c03a800d077a2f4c0168bcd01a6120c2458bcf166600d40d08cf11ada2f12016c0010022106c01b8d7116f900360088003179600345708039179a106c01d8b3307e62a240638483179e103c0d0803500861b3c5b486df005900ee24580108073004413e800717a20ed40068ae10072034c03286a70d9a00440338200802301440268161006e2df401d81a717920034570803900220eb47998bd11a2e124c1988bd3007e0fcc54483f10106121c0c586b3179e3fa45e2873705ca109a01fc0c7007d00460068ae100a201340018bcb179200dc5be800700222364544875b0d623a540688d03177d01464928bcd01a6000c5e58bc911b21d6c358800d15c2001c74a404d9792000c5e5800d15c2001c0268bcd124a00e40698058809b00dc5be8535006e2df401d81a70002074a020c15f003600bc4c8403b96662f240018bcb001a2b840038039008200ec46c4041801a2b8401c8b3301d6000c5e58bc906a2103401b8b7d00ea001c1d08925075a2f442498bd300822f3c0d081b50d361b3c36b81dd0ec21d6c1e883930b6a3cc42eb8cc901a2031c5df8a8904ee3f0201dc7570eb6319c3588099040100de0268b33006e122c01d8bc9124a000c5e583511a0a00ec3e88bcc806f00ec01b8bcd0a26035c0018bcb0ed6316a026c00d15c200dc01d8bcd0a26035c0018bcb081e10dc843876a807700ec0268bc91e660142026c04d00062f2c01b840f032e01d401a8c67019e0292028c04d006e065c0018bcb019e41d4181404d81360034570803b178e011c0018bcb000e0134599848b17923ccc02c404d801a2b8413d8c670d5a33c437c809b050e0034570803b178e011c01b8197000e000403280631e660e8420d84450a22015c0e3403b806e065c0068ae1000e014401d8b3304f633c463386f90d5a017c143809b03820cc4026806280bf00dc01d8b33001a2b8407580031796103c0cb8075000e1fb201dc03b0742000c5e58037081e065c067806916d206ac02f8bd1091602045e484ab06a230a403583031a0a0e4c2b187db0b6502062458bc900d22da404080031796033c01b840f032e01d466887610b0d02060d5806b80f2000414380c3083e2f4c14d8bc480bf0eb402f4069819e0034570805100062f2c01b840f032e01d400384ad0e22148466f86dd014a1bd414381c100af0cc4026c2af1c3a2efa01dc05716d201e401d81ab00062f2c01b800d15c2001c0008039019e01943538751029e0a1c061841b009900ee01d803e80af00dc0018bcb001a2b8425682e680a300345708169007f0fcc5444037979e120c01b8925179e00fc020c001083a37b201bcbcf09062f240018bcb001a00dc570403f89062f240018bcb001a2b841d08037890e236402b8b328007000c01b82b280070144544800316fa0034570816900822f1c023800700d100de0018b7d00a22a240068ae102d200fc01a86cf0d6a00da02bcc6904f5000e0018a8900a30fa45e68041178e001c02886a7129501460208bc70ea21b342c280571791000e03f806f00822f1c0068ae1000e0004063805102ce2da4001842106b6120c2458799179e2ccc143803501d606846338cc90d5a105c6a98bd303c22f42001c041178e0034570800717923ccc00186a70ea21b346fd80a1082608041fb4051818e00345708041178e011c003805100d33ccc0424051801a2b840208bc7008e0142020c3ed00822a2202ccda900c900fe5e680cd001a2b8401f80071dd6021435b892519e2015e2418035179d01462418bcf006a02043674035801a2b84003848b006901060068ae1000e0144020848309162f3c59981a10402319c356857280a301441f28bcc80a32f2402880cd000e0034570803f00ca1ac43b782f480a310b4492404189062f3c020842107ca0fb45e68a89019a1024021809d1665010e037800d15c2001c00080eb0342332410082870d9e1e6435a8aab16f901060068ae10072001c5b483e507da2f3404e8a89019a2ccc0b38057010500ee599800d15c209ec21786ce806f003457083e915562a2201acac5166500b62568f5e801b0034058800d0a22)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c0d78639168e08b2028c0d709d23b143428985130e03444bb82511d1e1ed439587730efa036c02840d181ae13a476289850026260408c811b1d1e1ed4395805116323b2c11d897d049e227440840518026041c068896280273ac4009402d926603644b1401392c625dc009898501a600b44b2813f0fea07f44b2896301ae3a4c4998adf12fa12341b389be805b035c1288963002626144bb89811d2624cc42781af0c921ed43b9877d163225f4224880306ce271c01680910042123472d805081a7258c009898501ae25dc749893304a2034c4b281af0c921ed43b9877d01b7035c58c823b005a25f2069c963002626144bb82eb11f5004e251801281a3206c4b240258d8e206a009c0d7130223ec00981bf037225a40fc8932802723ec4bb89630c62035c4c080130d02189c4b48025025e25f2012c963109e009415b89648027003c06888fb12ee258c08780d71302261c5a7897d01b6259406989690d123e244b182cd11f6035c4c0893318da0ea44a28c2500fe0d9c00940db81ae26044bb800f12c623ec0878987169e25f406880db03ae075206dc15301b61a247c440db81ae076406d89d481a323ec4bb8963021e035c4c08abf0ca2194c5668165130e2d3c4be80d1060e25a458280e881a3035c4c0897712c623ec0878b4f12fa292c4b28f89126603442e0822082cb18c4340896312ee043c06b898104a2189c55f8969060e194c4b28acd059a0ecc740405f8262017a0a7c4e9047905362a081f4828b00146e64137899a388209ac54d111104c628f8ade813b41ec04e412780722732092c63b0735047e1d082be8203404411440fd85de297a077c005044d035e47d896301ae24cc6e8896901b3042c07440d781ae12644bb88fb1c2a261c0778ec301b103be087896281d7128c00740e181c223ea074c0e909420382074c933036e0cc4070898103aa134c074897702422afc525865304422b34251800f0b821cc43a282e305be0ce40fe80e70c0e257c23482490ef103a624e80e081cf134c13282671f1d0386499898512c6042c07081af01ce25a40db80e91302134c32485511f161a843df826703fa09244af40e9930a03a43da8d251c2a261a074c9691266258c4c286eb0e560b8c16f82cb0bfe190c73a87bf0e8e0ce414686c31dca05aa073c9851266258c073897701c203a44c380cd0f6a1bac7b5814914ce042c2698f8081d32614499896301ce25dc07081af1e8213ac1e08a6681cf24cc4b1889713090386499813512c9036664b897c81a7034c0df898112c60bac06bc4a11309034e06980d7093225da06bc0d712fa133425089851d7a258a069c0d312ee3cd43a187b71d1e12744c240d789fa2c94499872d12c5034e190862908c6260412881bf12de13ac276897d08b22c94499810d1e6a1d043a286eb0f222c52068c73109e2258a00bc5411ffe02144f2845b05a6005a067c62517860c840fe8a5b0d4503360d78d24818f1a043168b10818b199416240bb897a4192059c75f130d02c647e88fa8143194c57c409d89ca22d202ac10f00aa2f8204dc09b09fe1a0c14c409b8da213fc26b849f03090266002831316190036189800c8117013c3d340859fda1572041c2d30b0502064eb8973136e3e544ca406b8a8a157a033c0b3016a17e2031c63f1fe901662b2870280af0a1413f80930a5101363d6803f86fe41ec509403980ae00fc01c8c46807f015c02689c9139e016427186670a8600fc4dc8065138221d474787b50ee61df4536888706ce041c24680630a6e22f40c3814902aa054473285f105c20f2c569832e80b3150c03289c1007e26e44e280591d1d015e01f89b900ca270402b87b50ee61c04281404d807e16d432e89b900ca270432487b50ee6140c033804d0e01019e03289c1007e26e42da865d0c921ed4266865b16fd019603282fd00ce01942a1887509b20e0c1ba8459142a18ec43340679d4a019632e89c909b6190430c887500be24e40328e670cce271401c89cf1a4a1ed4118898900ce056c38240679ea2136c7338067010201ac061882b011e1c241424081849a0c6a033c4db1cce057403380ad0182093415d827f062e0a9c3098375095e0f641b1844480cf057426d8e6700ce2134035c4db095e0f641b0843b1c763f0a034c4db05a63dac765815d02b6093c126805d00cf007c1c1809317462d7c114859e80cb00fc02f8a991392196432e84db0c8221d409f8b590bc2199c01c868d00ca056c7b5406585a60c5c127824d087a12bc42483830126076a02fc157057a366c58c813e80b311242b5403f807e016402f403f893227141bf8a5710ea19243d98c3d007e01944e780671382114c754406786fe295c32487b3187a284c75384e5113e3dcc21685d3080235142e54065807238b2031c4431949017e24c8097020e0dfc52b893909ca27142698903163e06e432483c10f6a13ac3758f8102e6052403f88371a2901661bf8a570a86123407389c10932271432487bd0f2224e475889031bb60c2c7e789ce808710b4257403f893200ee0ab8020807321cc33486830d0a27144d9803f00760b940d786490f7a1efc3c88747007224e426981bd20263d3428e833903460a3420480d9008500e601f803b0c722c6401c89c0807f00fc3da80578d5e1922028cecb05a6096402e403f80a2270434189c5007e) (ReplayFast.packedGroup 6 0x1904036807100ea055c6e888791196238c034812c812b010c320806f00e6174413881ff01a50166429885902e2399440a805f10b5010e02c8899012a010c42f4095812a21cc0ff8012812b21cc04a82b100250256086806f00e609b438e8c8b05c6042c4054077859a01bc03982b103fe04ca021c8df093a025402180c500b201c403a806f00ee21bc4318819138a21a422481bd02dd01de04a825111be03fc340862d0086031402c807100ea01cc09781d5024201dc4578a1b11261fec73481bd02161ba45578abb158e32442598253183619ea03bc07711762254313880080ef01c403a806f00ed04be04a8043018a01640388075103a20944108e650f061bcc1cb40ff81fe025446540ff821a016402188df00e201d403780ff118e226c0de816f0892127445c412d967622fa07fc07100ea03fc73486e919222cec45f8043808604b443d812f11bd04b646f805900e201bc0a6817702fa1a040968e03112605c40898296825b053409688df02fa39a437987950d322daa096c8df02fa1a0404d8177029a01c4037812d0e621bc40b88e03143504b6096881a82fb05dc0a6804311be0634468868702f9063603783a9102505de021817711c505f626b866682ef237c340866702ee222a0a6c04311be031441786811c0605320bbcf6b097235ca0a6c059018a2074021882f0136209c46f86810c5a208431387e8825b026c4e2810b1009043606288288087212c02140ff80b22262021c059113211644a7812d09d6237c26d8caf01fe031441488cb072e04340de86f30f2a010c28c412d91be136c6578d8d09820f64086c8df018a01b403a807311b60e5c377879f17aa0a9c08640c591be016425085b9018a22640ab812d11a2217444289c506420b347678844825b055c44c814d018a05dc42d888310de04b41668ecf108105de44588e3064201c403a8b3b196619c2096c8830642231a062c2d3018a055c0108ecb0b8e060c0c682d30c6603147ab815700423b2c12c806d006604b44f0817d1ed503167b5889902ae01d403780c5152e2a6c0bb8a8502fb05e4719417780ea01bc0d040c59d963dac0968cd31132055c03a817d02ee199c062865118062e3c1998bee831b04b40aa8b4c825b055c0108ecb04b20b4c319806d025a063408d87e0825b055c010814d033618cc44c807500de04b43c3827515362a140d0c33305822a4a096c12d0a863a1a0cdc15700423b2c16985c703061944623414d82ae0af2086d02f11a9016602c80958942237a03bce650ef605c202cc07700b2237c04a810d093a22ca086cb21029a240c08681f91031053603a80711cca1dfc3ba8b210d1231fc0898c470fd10256344806f10de20040eb88830752311c412407780b2233c45d849d138a286c402810f164101665a988de805706fc75d402989d242242008091033d009e48c8346803700d418740198032094c22884e5048e278c78089908033127401a86370032250409f40198032095400c84990936006c0138f61060202547938b3106e60f8a013c8e10032009c31b84511d9221fc79c83af023211741b982f0804f006427384990936009c07280951d9211e44ff402780323b2423c8b30803729c400cc0190c6e00d44a04019806a0c4400c801b163e01e424c81d50b321ffc01480f7004d00a6228884719f1006e24c849b08a2006c00f84e50702024c2008f01107227fa00cca4d003201640cd8019893200d4188801900522c7c3ff401983aa00ac03b801914fe20b2014c45119f229342338b1f09ca126431b849b012e211c1bf80f51a2a4034452808f18c2142c2228c82804f086455f40198052009c00c411f85c6049a033c63f11590166272897a806b126c01a887700ce04e439f805880cf0b4c7a280350a8e11446a0863f053e0c1202cc49d19a900d61698f45006a127403380591d61019e2ab84e714261bfc1404059806a126c24e831305a63d142ab855508a2350431f8d8708ee0c1478280ad0182083c08f800e806b126c272863f05a6114417f81391e8a016423d803510ee1cfa02cc2d31e8a151c2a2849d16b6016453b8e671189016631f82d308a2350417f81391e8a151c2a2849d20c216cc5ad8a77029a125400c8c6f11ae019c02c419f80fa2b9a0cdc451045d0066019801902390666486800e832f04e416b907e83272cb448e41918c46190c3da87bb0e561e5c30282dc831f228c75e83fa831706bc32441858cca321a0c1cfa71d55060616e8126826b0df41b88809073216bc2a0813508b505fe0ab8fae82f7060c1a44175a05a2b6c13f4173988e04820b5c0ad1a8d05a601b816795b60d0a0b2c4df047208d4568415384722eba0a0cb2902822b0a07fc49d04a103a60ab80fe81c317fc0d7864281b716b400b40d984060434087892a81af2dbc1c6849b0b65034e02880e0802700b44b180510026041c069881b12ca075c07040d380a2004c09087330f7e00b42728c6f130e3b147478984805b01444b4802d11f5034600981071086258a028cc470026041c4b180d7130201444b480d1130a16e44c380d312ca206c1908729187a2cac33884eb111d034e02880d1130a16e44c3896901ae260447d81bf05a6004c083896301ae260458c831912fa052426584ed1d760e443c640d192c625a4009810701ae2604320868d11f60c4c0df884312ca)) (q (ReplayFast.packedGroup 6 0x1a403685e303fa0014037406d80ea267c0118069146627040078051000a07fc2d5806c80d327045198069146a197469287b50e5601d4011899f00a2002c7ca89de80eb055c011400b804221f446982d31d963dac52e800b02aa126464e40238046027c5194023938201d424c8022813f1284011c09f0286253401189f513821cb448d414393be01840078143094628ca030c01300c2246a0a1c1b5030a00d40da818503161ef43c887b5004606bc30c86bf13ea289c4cf894d046206f428b851d145a13ac21681431862146c64141b5929a1904011868d024e3a4c7018a168047008c00280230c7e0b4c7b5838f18520c1407e80f51ee101de31b87c0804706d451989c113be253403b802314b501de51b8076836b246c0d8c4a3035b003c030801282c71ed43df872b0e8e0b8c0b18d3c83530b4c7659079070e0c646a180790041069e11f8012834b08cc00041a3991224020b4c56302d106861288ef0833716cc02641719e4a05c40c6c0b9127903fe2a1864110e216cc07f41438bf6050a0c2c6411c2a01a4080818182420c4c0ea8211148101f603d807d0b9905f6274808d17fe0622048c2d90f8501e604884e902a201e40298afb117a0ffc5ff881f0bd6334c79e8950826b13a40aa8079151e096418a81350065053e03c81550f9e157c547837514dd04060be8e15030205d403486370582317c0c682c7055219d4623818502aa05440808a8f04b2350c186410189d2053c1c1833701222e5445e83d7020230920c2c1750cea06340cd8185066d066e0ba82c718be150c6f5832b177a02a4418418d8a862a540428d43151d06066ee817482fb05dc7658e1519a6150c76582591ed605541698c7d20e618dc274838710ca00bc061808d17fe3ff20bbce15004201a432080f50f7105d6034813e82e33c944ec406980d2190431b894080d301a4342863905a6319407a8a7481ef049c09981ff01ed05be05c88031299057e4cc80b9126d0536128890880d318dc3e080690c820c3a0a1cbd70a2d04d66d78a54826717445358fac825f190409387f513d104b616581808217224455840f581ea15041699073020b2e8c39e40ff810a350a07bc9350172265a07ac20503f503ae0c587b5035e18643d08b870cb628d2071c9bd099a28d2070c1351e5903263308339066a09cc0ca80c880831a1431b89c3191e085401089bb0a1a057c74b8040801300241a240d180124112052c009014903360048696816f2ab40ba409f923601c4030897c812b1284128408392b627d2038ca3500e203ac519407180e227043428aa71c0601d203bce93142d01d650b8e93129901c60388157001e30b45c4813f0c720b4c52f808280e7045c32240719382003c4608c2d06f228ac52b86230c861ed4395807115b2385401085430bc607c40178a0103fa0aa416e80c3059631f2038c9c1129a3a4c24d8a1680df1fd44ef406d9e4a277a034ce150476170a02dc10f0591016613082651751010e5de85b28013010c00487b50316016441a804301a2016602c88e3008601a400487b51116189432185ab012a1a3c46a85490fae1d0433781050ba639cc2e580ff10ad016604a8069008600243da868f11aa0e5401c885f00ee222a004c12d0012010c02d8059019a042a02dc04303fa296c004864880b30024395804310a636e416e80e110a90026439805906fe01643958069001207f4171810705ba181c097871b00de01cc02d806d00e2216c7e2884080e31df438d807100ea01bc03984b50cc2133c138881480db15ec04a806d009a2334018c4e500962bec55a80e31f060f244ff402f87ae2b4c2e4400980b20254004838109190026036872b00b204cc04a8009006200bc22a83db0a9e0dcc1b28489156500263958059025e0534836806d012a05bc12c8033059a002404f807100ea041c08c80f701ea0b8c0b88ca31eea05dc5b386cb16e2050c05b4177812a171c753417180da025412c803301ee01a419880430c8201c4037878714f2171c7cf831082df0254036906d02e205bc27d80f70f9e3a9a0b8c09500da01c403a807316da173407b87ce82df02541f6848c829b01643958a2505bd04ce30a82cb05be041c2bd822f0ffd04be395809500da094c4f18a3d012a07f453182dc80b31ecc61e8059025b2e2404a40cd83fa1c6c03480430c8201bc039826d0562034a02cc77d0dd6010c038807500de016438d806900de01cc06688691f9220f2066c0950efa01c403a8e65019a0bf445f40cd91c601d4038877d1cca010c04a8ef7117d025646d8095008601a4198813f025a1e743db80cd11c504b60218069066204fc04a812d11aa01c403a88e3019a1ed43be82d31c02116445f8e6508ce22ca096c07500e62f544714095825a1ed43be871b0dd601a446d8873012a04bc42f82fb02ae0e5a097c04300d20cc409f807100ea01bc45988731cca05c445f8b19105104b6021810d8cba1922085ca5b0c9103fe8168472818b0bbc7b84069818a010c03480131116189432180430b56295c1bc800e818b010c0c5806991321ed43be872b0e361bac034804310e6222c062885f1f2a0342062c07100de36e440d81fd020e055c836882902e222ca034c06d000a0b4c765887311b6025442f824f00d207f410380c510522fec09540c580e201bc0b882e31166041c04e40698086) (ReplayFast.packedGroup 6 0x4633086411d7a1a3409f818b0f6630f448f8e9312a63a147be802280073a4c4aa8f890046000c1f3400d8c82001c00681270022228c7498021126e17444aa4011801a2634003801100be04fc0c587bd0f220454011802b07f5003632e805f170e001c12884c9027e1904006405f800e04fc0c587b50e56190400c80130c323ecc02987a109920944006cf1509360dfc66a80f10c7e11446558e5b08b9001e270812d00be0de40f9807f001a01b40038019002619040c587b50e36049c03282ab10fa02ca032cfb3135a07fc139405f801a019402f8e7880cb003424c8019000e01b47d984e100261904037806519aa02a41b380971cce022a04bc7170e1a025a045c18b0f6a1dcc01180eb1006038c4cd811713e50196006806d0c823c7c6558209101207a46cd8062801b126400c800700da3ecc0098619001a04343da872b0f42014e301865913523ea44e5400d8cba00343da818b0c861894472400d8cbe3ecc4ac90411445001e036808b00ca001c011813f0c82126400684cd01b2063c093400d8cba228c4558b86800f01940068641093e33541c180a901ae01b404582c1027e004c189812102662eac00385530b6608943f58b60801b00342aa808b027e0b4c7a1400d811604fc320814300a60034045865d0c8204c20a1c08b027e01b478f8cab1cb6025e40488471e85022e04584c91ccd022e03680650cba00e45c3818f00e7035c045809680db374409f82d301ea297c320806280cb05840ab803900ca008c24c84e30cba349431086570a22004c0368e670286053c451807313e5053e169865d1a4a1efc3a38621191203641f3898d0ba213dc27a86471a7a0c8c00441438046055c24c862103462662096ce67027d00c624d803080cb197469287b50e56004c096813f1b36019449b8f95127904b624f84d70c8204b40548cd5070604cc2a98717101d04ce26b855d0ade1844305900f0d8a1fca096c4590c82396c0fe865d1a4a1ed4395863f1c6e07bc4288133025a3802099c4d70cba19042d98e6702630c4c0444115822a126c018863f167a035a08ac49b006a00c200cc185022a035c0ba8639012e013c00c84511f35035e32080d6822b05dc0ba410f89ba05647f2410994ae0de42d2410185f2008a021c0430ab903ee0d48fa081d313947ae40e78982008a06dc18b13a1036623181850956133407540d182364132064c0c704d63e3a063c66104d2304c37686f119161d1417180e7067102e603c8a8e810702e4169803501060e840648a1b185a287429f80c7144219740c581850c461ed43dd87b3144627dc3cd8797187a15c47b986d305da0c5a063c035185a032450d81d7018d032625380f5006a28741698a21031606143da8a230f360c5c1e7824307962f52041c0b9006a0b4c04189f3019203d450e84a11442062c0c287b514461bac3cd85bd02ae19844a48f6b0292245c380816c819300d404190730192036c50d80c793e6031c2f789f7122e06fc0ab80cf82421c0456740c9943628840c580f5030a1ecc51189f70d1a30f47b98e850045020e01a81d7010502e601a8a1e814b093c765409f9312044c4cc409d81b2239a04dc09b00450226007855b11f2294c2a285411c4901be0228641006207f42548641024e24ec3fa8d1b13b2043c485403180620114320800f06fe139458f8a5700de025c6ed8471061e35042d9900d14a501be1bf8e0b0a8616cc0378b5b14ca0272037c37f093201ba034cf1f041216cc0f687cc806319040cd804506fe41ec02681571cb632ac0188880808b01a4022406d9b3604fa034c0a5004612341b385431d4e296c23789d9013e296c2a18ea7001e12341b380a5004611bc05c87bd0f221ecc61e87b50efa022403486410192286c0d0812700da187a064c6210a86293c753848d09d2296c6cd89f30cde0c842e98e751d4206cc1f6814f0311027e52d85431d4e12341b380a5004611bc04f40b9830a349453e8642814b04c404440698cb601a204fc1851445022652d80450a863a9c3208127011206144f686430f6630f43da87730e56150c7538185091a0d9c62f8a5b013e25244ac816f01d2057c7ca8012813f296c166872b0a863a9c05c89771f522e244cc4089831a2762022c089071a19f45b7401582ea279c32187bb0f2e1ed43cd8641024e0d5c05c8955127a254c4ac82cd1e4a187c29f82170baa0cf454e8045021211942b881df089611240668b59002a1c542e882450b7d0226320813f01073744254407582661782038c4db004501be04581e680db132c27686711ee6227c75d8329064e409c21880d1014a1d9466f8dd7167612c42db844f07a101a6098802280c30564011402d846e3052011c023005a055c4cf402d805a01a42d88061001d01a6460806904ba008c01085431c163edc0428355119901a601680230d0e311a028c1ff05621874137402d8046055c4e0802d004600844cf802300d207fc0284069946601a4016813f03161ed439589f5133e0b8c28887d90c323ec43d087bf0e8e1c6c01181610932285c087811501060322016c06d00d228cc4fa802d13be01bc0418071019e2702038c023146a01c408085ab146e2702037cddd004501b60118ddd00da01a44fa406d9466008c274806918be020c0c587bf0e8e0ce40d982d306320c5c0aa825901f60222034c9c11466))) (q (q (ReplayFast.packedGroup 6 0x3f4403d818900f20fa404883ed06320b6c014407980663f4403d81870522055c0298fd100420c6430982db0ffe0cbc04e812280133f440648009015203da004c0090192199c72680230a560a4407087f880130324333805302ae0084019800901da02d407b842b05d100ce669831a801303240ab802100f20244043818705221ffc019831d0012032c07b85c7090a3a1a043c68d00f707240434079819a038c07b40538c6e055c02990790042150c03d8c7d06320c5c6698259017200bc2af80c300f2023409a407b85b201ec05cc375070604aa03dc2d905b641e401085430abe00a403d8315017101ee83c80210a86157c01784e9063605f4643844504b201ec3f88deb091904c6011811781ae036441d40fb822e306205ac061019203ea057c0bf015e02d4214412f8166399a096c05f146104960078af4823f040c2a0807e822f30742568b74822b041c7bd41038206004a088c109183d043e31f8006821b02a4073400f874e003a084c3ab001d041e1d6800e820716a400740ff8766003a011c4c3004503ee262802281ef131c01140f187aa008a077c3dd004503b61ef802281d7056c01140e387c2008a070c3d90045036e280802281b3141401140d78a12008a06ac15d0045033622f80228197118401140c989ba008a059c4d7004502a622c802280170014005409f800a29ca020ce150081027622a8c068107152c092405981060164546825f1521016602c82628133027424c8098813b00ec26a8046813301142698046812f048404e8af28117141c011408397522a1c1308bac810306f406440038006249a03fc003147d01f60018b9c80eb000c3ac407380061662037c0030b9d01b6001821880d7000c1c440658006291a02fc0031f5d014e00188e08097000c4fe40478006255a022c0031475010e0018a488077000c5104039800605fa018c003148500ae00189ea8037000c4d5400d86ea01aa004c6090045001e169861680070034001849b0309000e0048003001a178c0038379087e07cc5ca8d45151d001e00d80070045006e001800d0bc600246ee810e800f001c00480031bba036c3da87730036140c255872b001a178c0fe802b0936001c00980810b4e3e2c443402b8c8200240018ddd18be001407d401b8056001c00180db0f6a1dcc0068543074216d400d88030796011c19784031ed100ae083802b0012000c6ee800d0bc613a47f2402b805606cc32080090006377400685e3000e150c0f8801302f2199c346833f047600044f38c950f6a1ef439587910936286c0408ebb0426276a015c0090006377462f800d0bc632ac41989e11a8a17d200dc64100120584003880306ce295c47887b50efa399409b8149033a03b40a586e119be3e8400480031bba001c1b38a5711e21ecc11d800713ce1ae400183671c16011c224865b003600342f1854303e200246ee81610c8218647f5800103ca3f941e483c3019a05ec065834d1f21006e001800d0bc600246ee8c5f1ad236442a18fef018603946978e40803340b47ed822a801b002400380030c82150c6ee800d01fe16cc04289908013000c5c480390036004c0ff803103161ed439582e305ba0b3c16885ff0c0e1efc3a387b3187a1df438d81af0056000c2a180070b6a190401d80190206086c01188ab008625644a1856b05623f6469e8323064a1f74004826d0dc6310a021c01303fe1ed439582dd059e0b4430382e30f7e1d1c3be80070006044c0888a1d13e6288c7ec8d3d02c60c8c19281bb096a035414581908077000c2a1800710e207c432080988063000c2a180070c8200c400c8184806304240038013003607fc00185430c823c94478893d0f6a1cac00c867905c500ae0038003000a004c00d81ff0a861904084801902e1006e0018543000e004c3208871134a24dc00c81fd0d1e027c5fe4019893616cc3d640158a9201f405680bd0031001e00180150a92001c1c18a4f00963e0c0ed401984ae2c2a003c003000e317c07088b70a92006424680a9165a18ac00d80328033006445b8c5f0a92156401582d51012067c4b5402b98be18f42a48617127e006e7d389f8803318f462f8549152a382c0428193165a08942ce40158006317c00380e10a923e7c461400d995602a2003c03b00dd000e003800d000600ac00a40118936066a006c0110032005400386410042006c0064019802a004401a80730021005601880118c82049c00880150032010c0fe865d1e4a27640ab8982808719dc0224019802200540038019008600ee2a0803a808701144e481fd04a2197409789708033004400382510cba196401080191a4a1ed4395807516b10066003865900323ecc0a6403b977a21b40f48472802b010c0ab803b0022197400a40438022001c00c865d002623c43da872b0c820084128865d0c32010c3d080f7025d010e395865700a500ee32e801911e21eec3cb8011002627dc4ec8a1f0c362872008c00700060044015c2d30a8203d47a180ee8023000c76582d31ed600440098f1102421c047d5803b0056182c1828c2909b62c040b2403b8c821c040c587b50e5607f408f402b8c82010a008c007007500361698a5f1f55000e3208019000e04fc346800d0006004401a825080233a140754003801a001c00c8641024e1a3409f818b01ea020c16984630006311c008871912b1) (ReplayFast.packedGroup 6 0xac00d401d82a62fb200ac011003a05cc00a401d805a0032005c01d0015000e8178002809700744754049803a1c92023c01d125901165b5800280872c7400140418d02000a01fc633000500f600e89f2807700740ea4039803a243a01bc5ad000500d600e82c08067007418440318ca6000a017c64f000500b63288002805300741084015800600a42d181a715de2c6c00a8ae5046e004a00ac01d001200b42a08fd1058200547ff8483010a34b42458ed7010500b600184a3003a2c6c00a80ff161223ac6f2402981422c6a011c01d1365007e00e8223016d003600184a3003a000c006801f0942075200fc01d001a004c0148c1f047e08dc5f88d3500010036011800d003e2be2011c00d004e3b2401140298fb6000a006c029183e0034016847f005e03fc605402f8fee03e46a0402d800600a460f800d09063b0431886550cca03fc0868c0b007a03ea014c0030c9e00440b9400d982200341e987f7000619342a98e86804f00240d64023803a02c4372401b803a1c0400d401d8006128c0178003003a009c01180110d121c04333802d0f5601c200ec003004e004c01483070046004400e802f006224dc49e81ff11de025402a40318006004c01483070046251415182cd03fe262a017c011005e004a00ec011002600bc00880270e02008c01882e30e621ddc281801c8063000c1b380290ca607f42b0401d80e20072016c0030052194c34482b9039d00a6001802d0052009c008812100ee1a2431884a10946195450d803501ba20fc497897903722afc6368919006e009c0088121006200ca01bc003004e004409081b9157e028424987e515e100d600186890052004401880131226075c0b489068053000c2518013004e00a401181130bb100a600186890c621954250802700220484018802301ba00a405081d702ce0004119823511d22bac15186d5024900a600180270022048401886890c62195406f802915e611fc70d855901822b5454581a48067037c0148e1b012d00c63178002805f037448b402d8022009c380402b8942000a014c10915e9009e0fc8002804b03fc0a04023800606c4481401f80221c0200ecec50005006e0ea82111705002e000802d17e61c9400640098946000e0088002800b0f2c3c080ee8007002c00280090005001600580051ba2006c61684a8803701fc0158013016e0c3c01b40099c2a0024005818100ee0014187400d820e0442002c0f503ae3b2c1268005114201ac2f7825d00723dac83982d300360044037812115fe03f400e82070019006e0eb8ecb04ba00e47b582d300363c4400ec63f00ce0c140d5903680373b2c1278f6b20e60b4c06a805c801b003407583190c2a006c05980db0045006e00680eb01560c6430a80bd00e204c2006c003001a0aec126827e801b000c6e8800d0c2a000c038801b01c203dc07383151daa045a00dc07105b618543ff8057012620ac14180f1062a03da006c00300e2003400d882b062e0c64078824f04ee03543ef83fe803701c41428057011e035406580c301e203da001c011003a2e240258157008e029483982d3020a15042f7806b000606dc06784e10035007601d804308c6049c0ab804700fa012c0158e99008a1384333868d0037002c0ab80111ba201bc09080030626199c29b8abf008e06dc025400b8012002c0938099002201f400d804700560b3400e804b003e01140398e990102031c021865b00e2009a00fc04b002200ec00f80430e5a000a00fc025013500766e8800b0056004401d812700fa00a400f80250039007e093800b0056004403e803b004a007a014c00b00560044093807d01320104032812c8017049c04c80110c7e0b4c00580051ed605140628149000601bc1828139027640dc097804700be111c022400b85a6049c04c806d0036011c009804b00ea07fc171872f0e561c3c38f87411fb234f43f18073032a06f4031800b0216082c02f82410b46317c2a187a31669009e008803b20ae196c32c80a90116039c0778030803f150c08080ef00e2035c06c8dc31bea28bc31d80ba803b022c4e140159636041c58740119d62127424d801106fe005400e830f0111007600a837f0936156c24e811e802b005400e8ddb093a126c2288d410b65007624e8015009e126c22885330232009a00ac49b093a2d0a008c49d06fe114401a863f00223e6c24d8cd4802311441c280d1093612641c2801d002a00d422880110cca3c0466a4015806a005424c8eb1009e012408d849b00e607541c2848d003e1394074838d20de27fc05680e5132600a40078b8515020ad400d402980b2006a00aceb1032e0052013c0690099005608e8451007e043a008cecb000a027c013825a8017195c32d809b0085002609380151b3613a401981490022002c01d800900a600e402180d3005601147ca8bdd08e90056025812700720054005802b06420b3476780d2802b014c021400b82ae002c0258011007600e401481268023055c7e880511b3600842a1837f00223a9c0178cab002a01ec55a8a6880a338b40298a608073055c00d402985a60c640aa8151062e002419884cd0cb600a402880128053014c7e8803904ae096462380b90d1a10f4014400980c20022019c03302ae01e405f8f6b00420c6409e86150c1e184c0578da50b9101e60ab83d7004100ce0ab80210066)) (q (ReplayFast.packedGroup 3 0xf4128805b0db2051c0948031159a00cc0538115004a005423f835314f63892000c02b0002002c0068003001e0bdc2a081830005003e001803f0146122c2d0400d8f12000a005c001000600fc1698ae30b16060a000c00b0026000c01f800109161e3a000c009001a04241e981990ab22ebc00e8233006a007c000400b80260024001816b00921e240048003007e122c2408a8b00022eac00582350ab2003a001c019003600ac0048013005a01240b5803700062bb45f9402d806e055c016803517e500b60018157172a348200cc0090026006c0158c47003200bc0058bf31192012c1cf400f97da003c5f5401b8022) (q (ReplayFast.packedGroup 2 0x2400b8103124100167058fb706ce0012003c007001500060188000800f003c02080070c22184c00683cc800f00fc022847d000d003e2418044801b00040798042801700cc000400380061c0412e812100260ac4015803b006a00a455e40038072000c00480dc800700ac01d81210e02008c02380090002) (ReplayFast.packedGroup 1 0x802b0022001c0138929122e247c004890100060014010400982ae0044013880d024200ec0148701159a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29830 : (runProg 6 (evenMask 217) (s29830,get4 s29830 0) p29830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h93 h94 h95 h102 h107 h108 h114 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u114 (R u102 Z2815 102) 114) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29830 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4019 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,Z5668,Z885,Z885⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z7734 u28 28) u95 95),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R u57 Z2943 57)⟩,⟨⟨Z268,Z4338,Z268,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z6938,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u108 (R u107 Z2219 107) 108),(R u126 Z3291 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z7138 u95 95),Z1391,Z1391⟩,Z2431,Z3495⟩,⟨⟨Z691,(R (R (R Z5175 u56 56) u84 84) u120 120),Z691,Z691⟩,⟨(R u102 Z1756 102),Z7418,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2646,Z3739⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4083,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u3 3),(R (R Z5786 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2016 71),(R Z7768 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z315 7),Z4494,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z7038,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 (R u107 Z2274 107) 108),Z3328⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1560,Z7181,Z1560,Z1560⟩,(R u108 Z2485 108),Z3545⟩,⟨⟨(R u7 Z723 7),Z5290,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z7491 u28 28),Z1818,Z1818⟩,Z2665,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4159 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R (R Z5867 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u102 Z2069 102),Z3071⟩,⟨⟨(R u71 Z332 71),(R (R Z4640 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7073 u95 95),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2342 u125 125),Z3384⟩,⟨⟨(R u4 Z548 4),Z4987,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1652,Z7241,Z1652,Z1652⟩,(R u121 (R u114 Z2535 114) 121),Z3615⟩,⟨⟨Z779,(R (R (R Z5394 u56 56) u90 90) u120 120),Z779,Z779⟩,⟨Z1850,Z7581,Z1850,Z1850⟩,Z2757,Z3866⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4254 u90 90),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1079,(R Z6892 u95 95),Z1079,Z1079⟩,(R u121 Z2128 121),(R u62 Z3191 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z4724 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R Z7097 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u126 (R u102 Z2388 102) 126),Z3445⟩,⟨⟨Z652,(R (R Z5078 u84 84) u90 90),Z652,Z652⟩,⟨(R u65 Z1703 65),Z7290,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3663⟩,⟨⟨(R u1 Z817 1),Z5489,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z7625,Z1914,Z1914⟩,(R Z2850 u56 56),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5699 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z7741 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u102 Z286 102),(R (R Z4358 u56 56) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1132 7),(R Z6961 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u107 Z2223 107) 108),(R u126 Z3303 126)⟩,⟨⟨Z450,(R Z4806 u76 76),Z450,Z450⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7147,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u107 Z2440 107),Z3503⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1771,(R (R Z7444 u28 28) u95 95),Z1771,Z1771⟩,Z2651,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4111 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5821,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),(R Z7780 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4504 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1177 u95 95),Z7046,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u108 (R Z2294 u76 76) 108),Z3352⟩,⟨⟨Z493,(R (R (R Z4902 u56 56) u76 76) u120 120),Z493,Z493⟩,⟨Z1572,Z7194,Z1572,Z1572⟩,Z2489,Z3563⟩,⟨⟨(R u71 Z740 71),Z5309,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,Z7505,Z1824,Z1824⟩,Z2676,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1047 u29 29),(R (R Z5872 u56 56) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u57 Z2089 57),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z4662 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7077,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2348,Z3390⟩,⟨⟨Z599,(R (R Z5018 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1658 u94 94),(R Z7255 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2544 121),Z3620⟩,⟨⟨Z787,(R (R (R Z5412 u56 56) u90 90) u120 120),Z787,Z787⟩,⟨(R u108 Z1861 108),(R Z7590 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2766 u118 118) u125 125),Z3875⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4275 u90 90),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1092,Z6896,Z1092,Z1092⟩,(R Z2159 u44 44),Z3211⟩,⟨⟨Z387,(R Z4736 u76 76),Z387,Z387⟩,⟨(R Z1363 u28 28),Z7105,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 (R u102 Z2394 102) 126),Z3451⟩,⟨⟨Z663,(R (R (R Z5124 u56 56) u84 84) u120 120),Z663,Z663⟩,⟨(R Z1734 u38 38),(R Z7322 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2623,Z3690⟩,⟨⟨(R u65 Z840 65),(R (R Z5503 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1954 102),(R (R Z7688 u28 28) u95 95),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2864,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4046 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R (R Z5706 u56 56) u120 120),Z922,Z922⟩,⟨(R u7 Z1993 7),(R Z7749 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u102 Z291 102),Z4422,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),Z6985,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2230 107),Z3318⟩,⟨⟨Z457,(R (R (R Z4846 u56 56) u76 76) u120 120),Z457,Z457⟩,⟨(R (R Z1445 u76 76) u84 84),Z7155,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2454,Z3517⟩,⟨⟨(R u7 Z707 7),Z5269,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7448 u28 28),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2657,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4126 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5834,Z971,Z971⟩,⟨Z2048,Z7820,Z2048,Z2048⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4578 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R Z7058 u28 28),Z1193,Z1193⟩,Z2318,Z3359⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4914 u84 84),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1606,Z7210,Z1606,Z1606⟩,Z2495,Z3569⟩,⟨⟨(R Z754 u95 95),(R (R (R Z5324 u56 56) u90 90) u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1831 4),(R Z7526 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u114 Z2706 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,Z6884,Z1056,Z1056⟩,(R u121 (R u107 Z2112 107) 121),(R u108 Z3116 108)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4671,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1245 57),Z7082,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 Z2360 62),Z3425⟩,⟨⟨(R u93 Z628 93),(R (R Z5039 u56 56) u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),Z7266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z3642⟩,⟨⟨(R Z805 u76 76),(R (R Z5440 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1894 u38 38),(R Z7595 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u62 Z2781 62),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z6909,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u108 Z2166 108),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z4749 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,(R (R Z7128 u28 28) u95 95),Z1370,Z1370⟩,Z2409,Z3456⟩,⟨⟨(R Z677 u30 30),(R Z5150 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u114 Z1741 114),Z7347,(R u114 Z1741 114),(R u114 Z1741 114)⟩,Z2634,Z3707⟩,⟨⟨(R u65 Z849 65),Z5612,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1961 102),(R Z7692 u28 28),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R Z2873 u120 120),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4059 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u3 3),Z5767,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2007 71),(R Z7754 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z304 7),(R (R Z4459 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z6996 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R u107 Z2269 107) 108),Z3322⟩,⟨⟨Z473,(R Z4866 u76 76),Z473,Z473⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z7164,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,(R Z2478 u64 64),Z3524⟩,⟨⟨(R u7 Z716 7),(R (R Z5274 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1799 107),Z7463,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2661,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4142 u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5847 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2055 u56 56),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z328 71),Z4587,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u56 56),Z7069,(R Z1208 u56 56),(R Z1208 u56 56)⟩,Z2325,Z3376⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7222,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2500,Z3609⟩,⟨⟨Z771,(R (R (R Z5379 u56 56) u90 90) u120 120),Z771,Z771⟩,⟨Z1845,Z7566,Z1845,Z1845⟩,Z2731,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4215,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),Z6888,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u121 (R u107 Z2121 107) 121),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7090,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2380 126),Z3433⟩,⟨⟨(R u93 Z635 93),(R (R Z5055 u56 56) u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1695 65),Z7275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u114 Z2602 114),Z3649⟩,⟨⟨(R Z809 u76 76),(R (R Z5470 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1902 102),Z7607,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2839,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4310 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z6922 u28 28),Z1108,Z1108⟩,(R u108 Z2177 108),(R Z3258 u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z4764 u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R Z7132 u28 28),Z1387,Z1387⟩,(R Z2423 u43 43),Z3471⟩,⟨⟨Z682,(R Z5156 u84 84),Z682,Z682⟩,⟨(R u114 (R u102 Z1750 102) 114),Z7377,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,Z2642,Z3715⟩,⟨⟨(R u65 Z856 65),(R (R Z5635 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7707,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z2877,(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u50 50),(R (R Z5669 u56 56) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1977,(R (R Z7735 u28 28) u95 95),Z1977,Z1977⟩,(R u57 Z2944 57)⟩,⟨⟨(R Z269 u38 38),Z4339,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6939,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u108 (R u107 Z2220 107) 108),(R u126 Z3293 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u95 95),(R Z7142 u95 95),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u107 Z2433 107),Z3498⟩,⟨⟨Z693,(R (R (R Z5184 u56 56) u84 84) u120 120),Z693,Z693⟩,⟨(R u114 (R u102 Z1757 102) 114),Z7427,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,Z2647,Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R (R Z5787 u56 56) u120 120),Z954,Z954⟩,⟨(R u71 Z2018 71),(R Z7769 u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z316 7),Z4498,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z7040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u107 Z2276 107) 108),Z3333⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4898 u56 56) u76 76) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1562,Z7182,Z1562,Z1562⟩,(R u108 Z2486 108),Z3546⟩,⟨⟨(R u7 Z725 7),(R (R Z5295 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z7494,Z1819,Z1819⟩,Z2666,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5869 u56 56) u120 120),Z1023,Z1023⟩,(R u102 Z2071 102),(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u71 Z333 71),Z4642,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7074,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2344 u125 125),Z3385⟩,⟨⟨(R u4 Z551 4),(R (R Z4988 u56 56) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1654 u94 94) u95 95),Z7243,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,(R u121 (R u114 Z2538 114) 121),Z3616⟩,⟨⟨Z780,(R Z5395 u90 90),Z780,Z780⟩,⟨(R u108 Z1852 108),Z7583,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2758,Z3868⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4263 u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1082,Z6893,Z1082,Z1082⟩,Z2136,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4727 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z7100,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 Z2390 126),Z3446⟩,⟨⟨Z653,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z7297 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3665⟩,⟨⟨(R u1 Z823 1),(R (R Z5491 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z7632,Z1923,Z1923⟩,Z2851,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5702 u56 56) u120 120),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z7743 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z287,(R (R Z4359 u56 56) u120 120),Z287,Z287⟩,⟨(R u7 Z1135 7),Z6964,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u107 Z2224 107) 108),(R u126 Z3306 126)⟩,⟨⟨Z452,(R (R (R Z4810 u56 56) u76 76) u120 120),Z452,Z452⟩,⟨(R (R Z1442 u84 84) u90 90),Z7149,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2444 107),Z3505⟩,⟨⟨(R Z703 u94 94),(R (R Z5219 u56 56) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7445 u28 28),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2652,Z3757⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5829 u56 56) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),Z7798,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),Z4506,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z7048,Z1182,Z1182⟩,Z2295,Z3353⟩,⟨⟨Z496,(R (R Z4905 u84 84) u90 90),Z496,Z496⟩,⟨(R Z1574 u29 29),Z7195,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2490,Z3564⟩,⟨⟨(R u71 Z742 71),(R (R Z5310 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1825 4),(R Z7512 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2686,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u29 29),Z6111,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u57 Z2091 57),Z3102⟩,⟨⟨(R u7 Z337 7),(R (R Z4663 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z7079,Z1235,Z1235⟩,(R u62 Z2351 62),Z3415⟩,⟨⟨(R Z620 u29 29),Z5019,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1659,(R Z7258 u95 95),Z1659,Z1659⟩,(R u121 Z2547 121),Z3633⟩,⟨⟨Z794,(R Z5414 u90 90),Z794,Z794⟩,⟨Z1871,(R Z7591 u28 28),Z1871,Z1871⟩,(R (R Z2767 u118 118) u125 125),Z3876⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4276 u90 90),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1095,Z6898,Z1095,Z1095⟩,(R Z2160 u44 44),Z3231⟩,⟨⟨(R u1 Z389 1),(R Z4746 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z7118 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2401,Z3452⟩,⟨⟨(R Z673 u30 30),(R Z5134 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1735 u38 38) u50 50),Z7325,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2629,Z3691⟩,⟨⟨(R u65 Z843 65),(R (R Z5506 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1955 102),(R Z7689 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2865,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4047 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5763,Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z7751 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u102 Z292 102),Z4431,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),Z6986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2232 107),Z3319⟩,⟨⟨Z459,(R Z4863 u76 76),Z459,Z459⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7156,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2463,Z3519⟩,⟨⟨(R u7 Z710 7),Z5270,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7451 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2658,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z5835 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2052 u38 38),Z7825,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4579 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,Z7063,Z1203,Z1203⟩,Z2319,Z3372⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1614,(R Z7217 u28 28),Z1614,Z1614⟩,(R u108 Z2497 108),Z3570⟩,⟨⟨Z758,(R (R (R Z5349 u56 56) u90 90) u120 120),Z758,Z758⟩,⟨(R u4 Z1834 4),(R Z7529 u28 28),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z2717 u84 84) u120 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4191 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1058 93),Z6885,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u121 Z2115 121),(R u108 Z3117 108)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4698 u56 56) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7084,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u62 Z2364 62),Z3427⟩,⟨⟨Z629,(R (R Z5048 u56 56) u120 120),Z629,Z629⟩,⟨(R u65 Z1689 65),Z7267,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u114 Z2589 114),Z3644⟩,⟨⟨(R Z806 u76 76),(R (R Z5451 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,(R Z7596 u28 28),Z1897,Z1897⟩,Z2825,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z6910,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2171,Z3242⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z7129 u28 28),Z1375,Z1375⟩,Z2411,Z3458⟩,⟨⟨(R Z678 u30 30),(R Z5152 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u102 Z1743 102),(R Z7355 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2635,Z3708⟩,⟨⟨(R u65 Z851 65),(R (R Z5614 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1963 102),(R Z7695 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2874 u120 120),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),(R (R Z5771 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2010 71),(R Z7757 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z305 7),Z4467,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z7003 u95 95),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 (R u107 Z2270 107) 108),Z3323⟩,⟨⟨Z484,(R (R (R Z4880 u56 56) u76 76) u120 120),Z484,Z484⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z7165,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,(R (R Z2479 u44 44) u64 64),Z3528⟩,⟨⟨(R u7 Z719 7),Z5276,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),Z7469,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2662,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4150 u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z983,(R (R Z5850 u56 56) u120 120),Z983,Z983⟩,(R u102 Z2057 102),(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z329 71),Z4623,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,Z7070,Z1210,Z1210⟩,Z2332,Z3378⟩,⟨⟨(R u107 Z538 107),(R Z4950 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1649,Z7224,Z1649,Z1649⟩,Z2504,Z3610⟩,⟨⟨Z772,(R Z5380 u90 90),Z772,Z772⟩,⟨(R u108 Z1846 108),(R Z7568 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2735,Z3862⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4223,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1072,Z6889,Z1072,Z1072⟩,(R u121 (R u107 Z2123 107) 121),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z4711 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7092,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 (R u102 Z2382 102) 126),Z3437⟩,⟨⟨(R u93 Z641 93),(R Z5061 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1698 65),Z7276,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),Z3651⟩,⟨⟨(R Z810 u76 76),Z5472,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1903 102),Z7612,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2843,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z6925,Z1114,Z1114⟩,(R Z2187 u122 122),(R (R Z3259 u95 95) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u95 95),(R Z7134 u28 28),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2426 u43 43),Z3472⟩,⟨⟨Z683,(R Z5165 u84 84),Z683,Z683⟩,⟨(R u102 Z1751 102),Z7404,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2643,Z3733⟩,⟨⟨Z859,(R (R Z5647 u56 56) u120 120),Z859,Z859⟩,⟨(R (R u102 Z1973 102) u118 118),Z7712,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u57 Z2938 57),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4023 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z897 114),(R (R Z5684 u56 56) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1981 7),(R (R Z7736 u28 28) u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z270 u38 38),Z4343,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6940,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u108 (R u107 Z2221 107) 108),(R u126 Z3294 126)⟩,⟨⟨Z436,(R (R Z4797 u76 76) u90 90),Z436,Z436⟩,⟨(R Z1393 u95 95),(R Z7143 u95 95),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u107 Z2438 107),Z3500⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u114 Z1758 114),Z7436,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2648,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5819,Z958,Z958⟩,⟨(R u71 Z2019 71),(R Z7776 u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4502 u56 56) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1171 71),(R Z7043 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2279 108),Z3337⟩,⟨⟨(R Z491 u90 90),(R Z4900 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,Z7183,Z1563,Z1563⟩,(R u108 Z2487 108),Z3547⟩,⟨⟨(R u71 Z733 71),(R (R Z5304 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,Z7500,Z1821,Z1821⟩,Z2674,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4163 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u29 29),(R (R Z5870 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2081 u120 120),(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z334,Z4646,Z334,Z334⟩,⟨(R Z1232 u120 120),Z7075,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2345 u125 125),Z3386⟩,⟨⟨(R u4 Z557 4),Z4998,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z7250 u28 28),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,(R u121 (R u114 Z2541 114) 121),Z3618⟩,⟨⟨Z782,(R (R (R Z5400 u56 56) u90 90) u120 120),Z782,Z782⟩,⟨(R u108 Z1855 108),(R (R Z7588 u28 28) u95 95),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2761,Z3873⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4266 u90 90),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1088,Z6894,Z1088,Z1088⟩,Z2143,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z370 71),Z4730,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z7102,Z1341,Z1341⟩,(R u126 (R u102 Z2391 102) 126),Z3447⟩,⟨⟨Z654,(R (R (R Z5099 u56 56) u84 84) u120 120),Z654,Z654⟩,⟨Z1706,Z7300,Z1706,Z1706⟩,Z2619,Z3670⟩,⟨⟨(R u1 Z825 1),(R (R Z5500 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1951 102),Z7636,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2862,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z918,Z5703,Z918,Z918⟩,⟨(R u7 Z1990 7),(R Z7746 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u102 Z288 102),Z4362,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1137 7),Z6975,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u107 Z2225 107) 108),(R Z3315 u120 120)⟩,⟨⟨Z453,(R Z4834 u76 76),Z453,Z453⟩,⟨(R (R Z1443 u76 76) u90 90),Z7152,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u107 Z2446 107),Z3506⟩,⟨⟨(R Z704 u94 94),(R (R Z5244 u56 56) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1788 u3 3),(R Z7446 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2655,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z5832 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,Z7801,Z2030,Z2030⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z321 71),Z4558,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,Z7050,Z1183,Z1183⟩,Z2310,Z3355⟩,⟨⟨Z499,(R Z4908 u84 84),Z499,Z499⟩,⟨Z1578,Z7197,Z1578,Z1578⟩,(R u108 Z2491 108),Z3566⟩,⟨⟨(R u71 Z746 71),(R (R Z5311 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u4 Z1828 4),Z7515,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u114 Z2694 114),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),Z6149,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u57 Z2093 57),(R u108 Z3105 108)⟩,⟨⟨(R u7 Z338 7),(R (R Z4664 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),Z7080,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 Z2354 62),Z3422⟩,⟨⟨Z621,(R (R Z5033 u56 56) u120 120),Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z7260 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z3635⟩,⟨⟨Z798,(R (R (R Z5415 u56 56) u90 90) u120 120),Z798,Z798⟩,⟨Z1885,(R Z7592 u28 28),Z1885,Z1885⟩,(R (R Z2770 u118 118) u125 125),Z3877⟩⟩,⟨⟨⟨Z194,(R Z4282 u90 90),Z194,Z194⟩,⟨(R Z1097 u30 30),Z6899,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2162 u44 44),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4747 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),Z7122,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2404,Z3454⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1738 u38 38) u50 50),Z7337,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,Z2632,Z3694⟩,⟨⟨(R u65 Z845 65),(R (R Z5507 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1957 102),(R Z7690 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2866,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4055,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z932,Z5764,Z932,Z932⟩,⟨(R u7 Z1996 7),(R Z7752 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u102 Z293 102),Z4439,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1145 7),(R Z6994 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2233 107),Z3320⟩,⟨⟨Z460,(R Z4864 u76 76),Z460,Z460⟩,⟨(R u93 Z1490 93),Z7158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2475 u44 44) u64 64),Z3521⟩,⟨⟨(R u7 Z713 7),Z5272,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1793 107),(R Z7454 u95 95),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2659,Z3764⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),Z35,Z35⟩,⟨(R u4 Z976 4),(R (R Z5836 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7834,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z326 71),Z4582,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),Z7065,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2320,Z3373⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4933,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7219,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u108 Z2498 108),Z3572⟩,⟨⟨Z761,(R (R (R Z5360 u56 56) u90 90) u120 120),Z761,Z761⟩,⟨(R u4 Z1837 4),Z7541,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2719,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4195,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1060 93),Z6886,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u121 Z2117 121),(R Z3119 u122 122)⟩,⟨⟨(R u7 Z342 7),(R (R Z4699 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z7085 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2367 62),Z3428⟩,⟨⟨(R u93 Z631 93),(R (R Z5051 u56 56) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1692 65),Z7272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u114 Z2590 114),Z3645⟩,⟨⟨(R Z807 u76 76),Z5466,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1899 102),(R Z7598 u95 95),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2836,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z6912,Z1103,Z1103⟩,(R u108 Z2173 108),Z3245⟩,⟨⟨(R u65 Z415 65),(R (R Z4756 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z7130 u28 28),Z1376,Z1376⟩,Z2415,Z3469⟩,⟨⟨Z679,(R Z5153 u84 84),Z679,Z679⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z7357 u28 28),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,Z2639,Z3710⟩,⟨⟨(R u65 Z853 65),(R (R Z5629 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1965 102),(R Z7698 u95 95),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R Z2875 u120 120),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u3 3),(R (R Z5780 u56 56) u120 120),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u71 Z2012 71),(R Z7760 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z306 7),Z4474,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z7011,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R u107 Z2271 107) 108),Z3326⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4885 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7170,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2480 u44 44) u64 64),Z3530⟩,⟨⟨(R u7 Z720 7),Z5285,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1808 107),Z7472,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2663,Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4151 u84 84),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5851 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u102 Z2058 102),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4638 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,Z7071,Z1222,Z1222⟩,Z2334,Z3380⟩,⟨⟨(R Z540 u76 76),(R (R Z4963 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1650,(R Z7238 u28 28),Z1650,Z1650⟩,Z2507,Z3611⟩,⟨⟨Z774,(R Z5381 u90 90),Z774,Z774⟩,⟨Z1847,Z7571,Z1847,Z1847⟩,Z2741,Z3863⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4227,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1076,Z6890,Z1076,Z1076⟩,(R u121 (R u107 Z2125 107) 121),(R u62 Z3181 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4722 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7093,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 Z2384 126),Z3441⟩,⟨⟨(R u93 Z644 93),(R Z5069 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1700 65),Z7278,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3656⟩,⟨⟨Z811,Z5481,Z811,Z811⟩,⟨(R u102 Z1905 102),Z7613,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2848 u56 56),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z6926,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u108 (R u107 Z2216 107) 108),(R (R Z3260 u95 95) u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4771 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u95 95),(R Z7135 u28 28),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u107 Z2428 107),Z3475⟩,⟨⟨Z687,(R (R (R Z5169 u56 56) u84 84) u120 120),Z687,Z687⟩,⟨(R u114 Z1754 114),(R Z7413 u28 28),(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z2644,Z3735⟩,⟨⟨Z864,(R (R Z5650 u56 56) u120 120),Z864,Z864⟩,⟨(R (R u102 Z1974 102) u118 118),Z7713,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,(R u57 Z2940 57),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4030 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z909 114),(R (R Z5690 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1984 7),(R (R Z7739 u28 28) u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z284,Z4350,Z284,Z284⟩,⟨Z1129,Z6952,Z1129,Z1129⟩,(R u108 (R u107 Z2222 107) 108),(R u126 Z3302 126)⟩,⟨⟨Z440,(R Z4803 u76 76),Z440,Z440⟩,⟨Z1427,Z7145,Z1427,Z1427⟩,(R u107 Z2439 107),Z3501⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z7437,Z1765,Z1765⟩,Z2649,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z5820 u56 56) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7777 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4503 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z7045,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2285 108),Z3351⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1571,(R Z7192 u28 28),Z1571,Z1571⟩,Z2488,Z3550⟩,⟨⟨(R u71 Z736 71),(R (R Z5307 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u4 Z1822 4),Z7504,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2675,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4170 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5871,Z1046,Z1046⟩,Z2083,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4647,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7076,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2346 u125 125),Z3388⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4999 u56 56) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z7252 u28 28),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,(R u121 (R u114 Z2542 114) 121),Z3619⟩,⟨⟨Z783,(R (R (R Z5409 u56 56) u90 90) u120 120),Z783,Z783⟩,⟨(R u108 Z1858 108),(R Z7589 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2764,Z3874⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4274 u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1089,Z6895,Z1089,Z1089⟩,(R Z2157 u44 44),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R Z386 u68 68),(R (R Z4733 u76 76) u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1358,Z7104,Z1358,Z1358⟩,(R u126 Z2393 126),Z3449⟩,⟨⟨Z657,(R Z5120 u84 84),Z657,Z657⟩,⟨Z1712,Z7301,Z1712,Z1712⟩,Z2620,Z3689⟩,⟨⟨(R u1 Z827 1),Z5502,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1952 102),Z7668,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2863,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,(R (R Z5705 u56 56) u120 120),Z919,Z919⟩,⟨(R u7 Z1992 7),(R Z7747 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u102 Z289 102),Z4366,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),(R Z6982 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2226 107),Z3317⟩,⟨⟨Z456,(R (R (R Z4835 u56 56) u76 76) u120 120),Z456,Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7153,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2451,Z3512⟩,⟨⟨Z705,(R (R Z5255 u56 56) u120 120),Z705,Z705⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z7447 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,Z2656,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5833,Z969,Z969⟩,⟨Z2035,Z7810,Z2035,Z2035⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z322 71),Z4559,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,Z7053,Z1187,Z1187⟩,Z2316,Z3357⟩,⟨⟨(R Z514 u3 3),(R Z4911 u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1579 u29 29),Z7208,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u108 Z2493 108),Z3568⟩,⟨⟨(R u71 Z749 71),(R Z5320 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,(R Z7524 u28 28),Z1830,Z1830⟩,(R u114 Z2695 114),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),Z6151,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u57 Z2100 57),(R u108 Z3114 108)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4667,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1244 57),Z7081,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u62 Z2358 62),Z3424⟩,⟨⟨(R Z625 u29 29),Z5038,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),Z7265,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2550 121),Z3641⟩,⟨⟨Z800,(R (R (R Z5416 u56 56) u90 90) u120 120),Z800,Z800⟩,⟨(R Z1893 u38 38),(R Z7594 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2771 u125 125),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),Z6900,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u108 Z2164 108),(R Z3233 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z7123,Z1369,Z1369⟩,Z2405,Z3455⟩,⟨⟨(R Z676 u30 30),(R Z5149 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u102 Z1739 102),Z7346,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2633,Z3696⟩,⟨⟨(R u65 Z847 65),(R (R Z5595 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1959 102),(R Z7691 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z2872 u120 120),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R (R Z5765 u56 56) u120 120),Z935,Z935⟩,⟨(R u7 Z1997 7),(R Z7753 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z294,(R (R Z4458 u56 56) u120 120),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z6995 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2241 107),Z3321⟩,⟨⟨Z462,(R (R (R Z4865 u56 56) u76 76) u120 120),Z462,Z462⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z7160,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,(R (R Z2477 u44 44) u64 64),Z3522⟩,⟨⟨(R u7 Z714 7),Z5273,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,Z7461,Z1797,Z1797⟩,Z2660,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4138 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5844 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2054 u38 38) u56 56),(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z327 71),Z4586,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),Z7068,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2321,Z3375⟩,⟨⟨Z531,(R (R Z4934 u56 56) u120 120),Z531,Z531⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7220,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u108 Z2499 108),Z3606⟩,⟨⟨Z770,(R Z5377 u90 90),Z770,Z770⟩,⟨(R Z1839 u44 44),Z7547,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2722,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4207,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),Z6887,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u121 Z2119 121),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z343 7),(R (R Z4700 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z7088,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2377 126),Z3430⟩,⟨⟨Z632,(R (R Z5054 u56 56) u120 120),Z632,Z632⟩,⟨(R u65 Z1694 65),Z7273,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u114 Z2596 114),Z3647⟩,⟨⟨Z808,Z5468,Z808,Z808⟩,⟨(R u102 Z1900 102),Z7605,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2838,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z6920,Z1105,Z1105⟩,(R u108 Z2175 108),Z3254⟩,⟨⟨(R u65 Z418 65),(R (R Z4758 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z7131 u28 28),Z1381,Z1381⟩,Z2417,Z3470⟩,⟨⟨Z680,(R (R (R Z5154 u56 56) u84 84) u120 120),Z680,Z680⟩,⟨(R u114 Z1746 114),Z7370,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2640,Z3713⟩,⟨⟨(R u65 Z854 65),Z5634,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1968 102),Z7705,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2876 u120 120),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u3 3),(R (R Z5783 u56 56) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2013 71),(R Z7761 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3018⟩,⟨⟨(R u7 Z308 7),Z4486,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z7017,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R u107 Z2273 107) 108),Z3327⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z7180,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,Z2482,Z3531⟩,⟨⟨(R u7 Z722 7),(R (R Z5289 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z7481,Z1814,Z1814⟩,Z2664,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4152 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z989 4),(R (R Z5866 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u102 Z2067 102),(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4639 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z7072 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2336,Z3382⟩,⟨⟨Z547,Z4965,Z547,Z547⟩,⟨Z1651,Z7240,Z1651,Z1651⟩,(R u57 Z2518 57),Z3613⟩,⟨⟨Z777,(R Z5390 u90 90),Z777,Z777⟩,⟨(R u108 Z1849 108),(R Z7578 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2745,Z3864⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4243 u56 56) u120 120),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1077,(R Z6891 u28 28),Z1077,Z1077⟩,(R u121 Z2126 121),(R u62 Z3182 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z4723 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7096,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 Z2386 126),Z3443⟩,⟨⟨Z647,(R (R (R Z5070 u56 56) u84 84) u120 120),Z647,Z647⟩,⟨(R u65 Z1701 65),Z7285,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3661⟩,⟨⟨(R u1 Z814 1),(R (R Z5485 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z7616,Z1911,Z1911⟩,(R Z2849 u56 56),(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6936 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u108 (R u107 Z2217 107) 108),(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z4780 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u95 95),(R Z7136 u28 28),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2430,Z3491⟩,⟨⟨Z689,(R Z5170 u84 84),Z689,Z689⟩,⟨(R u114 (R u102 Z1755 102) 114),Z7416,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,Z2645,Z3737⟩,⟨⟨Z875,(R (R Z5651 u56 56) u120 120),Z875,Z875⟩,⟨(R (R u102 Z1975 102) u118 118),Z7716,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z2941 57),(R Z4018 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29830 ok29830)
