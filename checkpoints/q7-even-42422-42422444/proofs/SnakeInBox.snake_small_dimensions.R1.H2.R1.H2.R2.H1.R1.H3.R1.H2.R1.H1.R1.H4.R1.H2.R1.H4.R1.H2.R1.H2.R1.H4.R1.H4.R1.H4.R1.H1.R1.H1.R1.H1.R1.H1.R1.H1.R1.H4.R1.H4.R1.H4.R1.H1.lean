import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s40007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 1071984267011932264) (lf 57349)) (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 1876163) (lf 9150639008433912496192) (lf 1876163) (lf 1876163)) (node (lf 57731273482311) (lf 8191147077034557440008) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 352267) (lf 3178841) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802504266) (lf 1117015860944044118) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1062978719843958954) (lf 8560262104693537964044) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 936845489248239752) (lf 102263641554955) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318457409680) (lf 128649974693928) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531274456747122708) (lf 1103512759717183496) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 8121147479) (lf 828755800259641370) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550660251) (lf 12482723851) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 136350985551916) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 1103512761730449446) (lf 69825364418639) (lf 69825364418639)) (node (lf 1157564758855778496) (lf 855785095410728998) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597573) (lf 3473717) (lf 8781623067663315697738) (lf 1597573)) (node (lf 125355869642884) (lf 1144050653854679160) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687883331) (lf 1117004865827684428) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 666609712812425228) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1144050653250650198) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1071938082556870676) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1035913685262712860) (lf 1220629) (lf 1220629)) (node (lf 169328146415636) (lf 16643981352) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287348821) (lf 1103509461450686476) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360920) (lf 747687700647411744) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 846763051944411276) (lf 13690830855) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696719070832476190) (lf 954865381355978810) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332555800657) (lf 118759604838488) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 1044936280029069354) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8264916049926136627228) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638077639) (lf 136353133035596) (lf 15638077639) (lf 15638077639)) (node (lf 66527500755045) (lf 6051225687487578062860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 3309935) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1008900880973791272) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9150639028225121796196) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 8191102048734865047574) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256777031044682629126) (lf 128652189450280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 8412634126500250615852) (lf 16577454231) (lf 16577454231)) (node (lf 14832787659) (lf 134701180551200) (lf 14832787659) (lf 14832787659)) (node (lf 2007277) (lf 1044943972181000224) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 14227767303) (lf 6375858207) (lf 6375858207)) (node (lf 17114325151) (lf 9371954898024021098554) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214430691536) (lf 1103503968455868496) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227927) (lf 7969849220534656024624) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 8412580074508629049372) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663051) (lf 8634103163766457532500) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 954875276826345512) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 8560226081394077073430) (lf 2007267) (lf 2007267))) (node (node (lf 101165137297544) (lf 1116987274916986924) (lf 101165137297544) (lf 101165137297544)) (node (lf 11585104751532957909018) (lf 1144008871808516140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843421) (lf 1103490771363348516) (lf 1843421) (lf 1843421)) (node (lf 141304358887615) (lf 8560081973902582349860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225552) (lf 136348502523990) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1153027620231119024) (lf 954868679890862144) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139264549) (lf 738665108095631368) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211553) (lf 999907981276201030) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548869) (lf 3457325) (lf 8560262132181328658494) (lf 548869)) (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (node (lf 1745101) (lf 954875276960628812) (lf 1745101) (lf 1745101)) (node (lf 61029808365639) (lf 936849886690279432) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 3211615) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 15301640278) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 6272586620770541846548) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812127763) (lf 774704900767711243) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1026943867054456872) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 1103472078054785036) (lf 14832803989) (lf 14832803989)) (node (lf 17114800375) (lf 909828290133966874) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236565) (lf 954868679756480523) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 7822284280641524072506) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 134702523875376) (lf 15101321423) (lf 15101321423)) (node (lf 3252619) (lf 972878685722574886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 918820090991149084) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027736550504384708614) (lf 8634085144969901506636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526567) (lf 6493920523659648335884) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538449985582) (lf 8560081965106489327636) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5704491029) (lf 10469212171) (lf 5704491029) (lf 5704491029)) (node (lf 12416606359) (lf 837764094462738476) (lf 12416606359) (lf 12416606359)) (node (lf 1549291054346977364) (lf 1103478675661520916) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445854496202495295672) (lf 999890383049900064) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414155484147122316) (lf 1117004866834595916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200686117051) (lf 8634031091878768312378) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 1103490773108179006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 7969903260431649685546) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 94568469331996) (lf 57727649128485) (lf 57727649128485)) (node (lf 15637995657) (lf 1035944469373567060) (lf 15637995657) (lf 15637995657)) (node (lf 1621353597059760168) (lf 7453178237092054122508) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1144008871808172072) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 128658296356966) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007735) (lf 972878684648833046) (lf 1007735) (lf 1007735))) (node (node (lf 1237139) (lf 1138728) (lf 1237139) (lf 1237139)) (node (lf 1107989974287270038) (lf 954857684774584364) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14161633435) (lf 134703462531104) (lf 14161633435) (lf 14161633435)) (node (lf 1941693) (lf 1071975465952673824) (lf 1941693) (lf 1941693))) (node (node (lf 12819095703) (lf 1117009264881107028) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 9371972912422530613306) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1044953869060997208) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 8560199074089963962416) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 7822338307344378200092) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893214411) (lf 8634112170965712289876) (lf 13893214411) (lf 13893214411)) (node (lf 109412288167125515646877738) (lf 7453277316283856453644) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 13690830888) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 8781695096670051434518) (lf 2023635) (lf 2023635))) (node (node (lf 118759605059720) (lf 918836583665713163) (lf 118759605059720) (lf 118759605059720)) (node (lf 105016045559963) (lf 123156845821996) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1103503965503078436) (lf 15101305045) (lf 15101305045)) (node (lf 140203773386943) (lf 936849888569327652) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2886000675) (lf 15033491552) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 116561118134336) (lf 5570617411) (lf 5570617411)) (node (lf 13134568226422340206628) (lf 6125057697579801018376) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309861) (lf 999910180299456586) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 8560226107782356140102) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1117021359509012586) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1745029) (lf 8634031101774372962380) (lf 1745029) (lf 1745029)) (node (lf 108203214782563847118798886) (lf 1071957875511640072) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 1053928081825906716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980237) (lf 15435874390) (lf 13758980237) (lf 13758980237)) (node (lf 7315497005) (lf 8559982885914686996500) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 918820090991050763) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 1144037459110920232) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 1103478675124649996) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 1044936278955327514) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521685) (lf 12885426187) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356244511) (lf 9150449853951027707962) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862815) (lf 1103496269726875696) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326211) (lf 8191210143922015158310) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1026906483658653724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 8634103159368411021388) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 6936768500368374268044) (lf 9371981903129110954012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 9371981940512506298464) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 8560226080294565445652) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295408787) (lf 1144000075715018763) (lf 14295408787) (lf 14295408787)) (node (lf 12416508055) (lf 7527136367765052981292) (lf 12416508055) (lf 12416508055)) (node (lf 1777877) (lf 1103509461987557396) (lf 1777877) (lf 1777877)) (node (lf 1007725) (lf 108863999754272) (lf 1007725) (lf 1007725))) (node (node (lf 2214846487) (lf 116557292945492) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117039) (lf 1008908577555529786) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212113) (lf 1103500669249847366) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 10920940892388331913224) (lf 837755298369716252) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1908953) (lf 1144030862041071700) (lf 1908953) (lf 1908953)) (node (lf 16712016103) (lf 747674506507845644) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 12482723880) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 9372063008604333998182) (lf 14027448525) (lf 14027448525)) (node (lf 1007715) (lf 7969849206241004863510) (lf 1007715) (lf 1007715))) (node (node (lf 14563860629) (lf 837764092583575563) (lf 14563860629) (lf 14563860629)) (node (lf 1581241) (lf 116559775957036) (lf 1581241) (lf 1581241)) (node (lf 120960373571738) (lf 134705073340448) (lf 120960373571738) (lf 120960373571738)) (node (lf 69826438225983) (lf 8560036937906308562980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528793629) (lf 123154631229526) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691389105) (lf 9371999934020294885434) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (node (lf 3326235) (lf 8560262124484747264048) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061023700435124228) (lf 3391829) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 8486421093999130017820) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 9150639019429028773972) (lf 15772278987) (lf 15772278987)) (node (lf 131407546245291) (lf 936849886958714892) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 1008922871206674472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 134702523547656) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 855768595756744730) (lf 1728691) (lf 1728691))) (node (node (lf 10404224882845128286218) (lf 954865384912748602) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 105015911211163) (lf 125355869110316) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 134702523793446) (lf 14832803997) (lf 14832803997)) (node (lf 1153061708313116862) (lf 1071957877390688292) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12013838499) (lf 1035953267949748324) (lf 12013838499) (lf 12013838499)) (node (lf 1859779) (lf 12885606464) (lf 1859779) (lf 1859779)) (node (lf 15638241507) (lf 8560027915313891016712) (lf 15638241507) (lf 15638241507)) (node (lf 3260711) (lf 999913478834339920) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 8781695123058330501190) (lf 1106053)) (node (lf 125355869642914) (lf 16644137080) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369609349) (lf 1008918473160179788) (lf 15369609349) (lf 15369609349)) (node (lf 128108608643239) (lf 8560262102494514708488) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511147) (lf 8412724189696705167388) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 1117021358502264918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 765693303332274196) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 85770967367708) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1144039658134208552) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1103492968776024076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161192) (lf 7969903251635556663322) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10478164982626875768844) (lf 954875276826345483) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823216705567) (lf 8412634134196832010298) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690051161) (lf 134703463465030) (lf 53332690051161) (lf 53332690051161)) (node (lf 3383707) (lf 8560081977201117233194) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 6862963500321660567580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777863) (lf 126457528238156) (lf 1777863) (lf 1777863)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 139648446742556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 139653010145376) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 972859988789952534) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 116553870016523) (lf 14295408773) (lf 14295408773)) (node (lf 12819259543) (lf 105564659515436) (lf 12819259543) (lf 12819259543)) (node (lf 16711950553) (lf 1103486372377247766) (lf 16711950553) (lf 16711950553)) (node (lf 2105589) (lf 127555697704992) (lf 2105589) (lf 2105589))) (node (node (lf 4228112411) (lf 1026937272333533268) (lf 4228112411) (lf 4228112411)) (node (lf 17114325179) (lf 8412724206189379584058) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764496) (lf 1103496271471706186) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326223) (lf 972878686393663536) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335753) (lf 123159530176596) (lf 14564335753) (lf 14564335753)) (node (lf 61030211084331) (lf 972854491231813644) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1008911876090232872) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 139654620758136) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 8560181045397803286550) (lf 811059) (lf 811059))) (node (node (lf 12416360585) (lf 1026915279751708683) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 792723702625468452) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 828759099465662500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53330676293649) (lf 126452897726550) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194305118384) (lf 7822338327135587500096) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772442819) (lf 828744803935240200) (lf 15772442819) (lf 15772442819)) (node (lf 3473693) (lf 999903583229689918) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1187977) (lf 3359063) (lf 1187977) (lf 1187977)) (node (lf 8633913991695816810634) (lf 9371864809538799108124) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51132727140427) (lf 9372062998708729348180) (lf 51132727140427) (lf 51132727140427)) (node (lf 129207851638955) (lf 7453376395475658784780) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 1117009263874179112) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531274456747122770) (lf 1103496267042521096) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2007253) (lf 6272640667264605274138) (lf 2007253) (lf 2007253))) (node (node (lf 10671595675) (lf 1008908580172857402) (lf 10671595675) (lf 10671595675)) (node (lf 855787295844155546) (lf 126455380754476) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701911) (lf 1103496269055787046) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067201) (lf 7969786164642314584102) (lf 17249067201) (lf 17249067201))) (node (node (lf 15235080355) (lf 15301959780) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 15638241445) (lf 8191102041038283653128) (lf 15638241445) (lf 15638241445)) (node (lf 3457321) (lf 1044953873154637912) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 8560181067388035842110) (lf 90117)) (node (lf 2751766563) (lf 15435874315) (lf 2751766563) (lf 2751766563)) (node (lf 14295867587) (lf 9371999937318829768768) (lf 14295867587) (lf 14295867587)) (node (lf 61029942616135) (lf 8560081958509419560968) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3227993) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 8634031075386093895708) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601153036) (lf 1144037459110920278) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1071985919098699946) (lf 8559964871516177481748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1204243) (lf 136348502523915) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 704552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916693) (lf 1103463281961631756) (lf 14295916693) (lf 14295916693)) (node (lf 8523800679) (lf 7453250302382673575962) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 1116994971229945914) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 139649520484396) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393488019486) (lf 1103496269324222506) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138823) (lf 3506485) (lf 8560262142076933308496) (lf 1138823)) (node (lf 1368103) (lf 774704900767809564) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144026463994560588) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 6051198665889813790732) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552835717) (lf 3506533) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 9371954881531346681884) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 6493992585651732906004) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1946329107) (lf 1053928081825431559) (lf 1946329107) (lf 1946329107)) (node (lf 20669825044) (lf 17046683688) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882133) (lf 1103472078591655956) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 792723697592205344) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990878240020267148) (lf 13691314252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575611) (lf 8265096210403906191418) (lf 12953575611) (lf 12953575611)) (node (lf 53332555800609) (lf 134705074077790) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 7969849217236121141290) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 8412490002516081475612) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027382921) (lf 139651667968076) (lf 14027382921) (lf 14027382921)) (node (lf 57731273498665) (lf 6125012663782550487052) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 1026915279751708712) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 9371999957110039068772) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 8560054944608236683286) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1252047976952643590) (lf 327687) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16577257623) (lf 8633995055385167888428) (lf 16577257623) (lf 16577257623)) (node (lf 14967005387) (lf 134701985955872) (lf 14967005387) (lf 14967005387)) (node (lf 2007261) (lf 972888576092618784) (lf 2007261) (lf 2007261))) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 8634103149472806371386) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859683) (lf 1103509466014089296) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 8560145030894435418160) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 8633941003393546321948) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 125358553464916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 109412288176133265261609034) (lf 7453250294686092181516) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 112155958018088) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8191327228716233981974) (lf 2007251) (lf 2007251))) (node (node (lf 118757323341960) (lf 1144008872412823596) (lf 118757323341960) (lf 118757323341960)) (node (lf 11585104751532957843482) (lf 8412724198492798189612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810645) (lf 1103492970386636836) (lf 1810645) (lf 1810645)) (node (lf 140204310388959) (lf 8781442902787499622436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1335331) (lf 139647037456470) (lf 1335331) (lf 1335331)) (node (lf 1153027620096901296) (lf 8265096213702441074752) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 59930162520101) (lf 747672307484590088) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244321) (lf 1044943977549987910) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 8781623061066245931070) (lf 155659)) (node (lf 2751766533) (lf 15704580202) (lf 2751766533) (lf 2751766533)) (node (lf 1876173) (lf 8265096220299510841420) (lf 1876173) (lf 1876173)) (node (lf 56631493189671) (lf 972878683709308936) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 3244383) (lf 1663115) (lf 1663115)) (node (lf 59926672416781) (lf 1008892084881113116) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 1117018059967332438) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 7010456383720266088468) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570224147) (lf 837755301658050588) (lf 5570224147) (lf 5570224147)) (node (lf 483379) (lf 1053965465221333032) (lf 483379) (lf 483379)) (node (lf 9003002018649834406036) (lf 738667312957390860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 105562176667712) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044787617948) (lf 864793388808405050) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 17114603743) (lf 1103486374122078256) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 999900283486847014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 954848888546983964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504854511622) (lf 123158993305676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 9371972895929856196636) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 8560145015501272629268) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5704425477) (lf 10470121500) (lf 5704425477) (lf 5704425477)) (node (lf 12819308711) (lf 8633913990591875072044) (lf 12819308711) (lf 12819308711)) (node (lf 15101272277) (lf 134702523645972) (lf 15101272277) (lf 15101272277)) (node (lf 1040507) (lf 101166881308704) (lf 1040507) (lf 1040507))) (node (node (lf 990895282651824268) (lf 1117004867103031372) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575599) (lf 116560715481146) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517664) (lf 1103500668712976446) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244301) (lf 8560199070791429079082) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 9150359765465805717532) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777873) (lf 1053958868151484500) (lf 1777873) (lf 1777873)) (node (lf 1621361843598311464) (lf 7969687071156861091852) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1302667) (lf 3424627) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 954865381221548072) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 9371999958209550696550) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 999900282413105174) (lf 974947) (lf 974947))) (node (node (lf 1302679) (lf 136348502523944) (lf 1302679) (lf 1302679)) (node (lf 1107986675349635222) (lf 8265096202707324796972) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122060556353738) (lf 134703730999328) (lf 122060556353738) (lf 122060556353738)) (node (lf 1810621) (lf 6494001601647080685604) (lf 1810621) (lf 1810621))) (node (node (lf 14966579351) (lf 1144030862645379156) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028256) (lf 126456320278586) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 1103509466953613406) (lf 15504023779) (lf 15504023779)) (node (lf 3195163) (lf 7969930285327948841008) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 918820091662532636) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 126458065109076) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176132714901618730) (lf 7969786150348663422988) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 1117004865827602472) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 738675003700281370) (lf 2023603) (lf 2023603))) (node (node (lf 118759605043336) (lf 918836587893719098) (lf 118759605043336) (lf 118759605043336)) (node (lf 103916399648939) (lf 9150593961442522431532) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 1103509463061299236) (lf 15101305037) (lf 15101305037)) (node (lf 1153061708850118878) (lf 972878685588357156) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6644097059) (lf 15033171979) (lf 6644097059) (lf 6644097059)) (node (lf 1630403) (lf 9371900858127027437632) (lf 1630403) (lf 1630403)) (node (lf 1603338648727339044) (lf 6493992579054663139336) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162407) (lf 1044946176573243466) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 8191327255104513048646) (lf 548883)) (node (lf 125905692565667) (lf 1117021359777448042) (lf 125905692565667) (lf 125905692565667)) (node (lf 1876101) (lf 116561923440716) (lf 1876101) (lf 1876101)) (node (lf 108203214755541699262988326) (lf 8191210127429340741640) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 10469687324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 1117019159478976598) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 8781343814799604269076) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161191059) (lf 954848888546885639) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1035953265466703912) (lf 1466531) (lf 1466531)) (node (lf 65426915254343) (lf 792710508485935116) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023655) (lf 7453340374375221149722) (lf 2023655) (lf 2023655))) (node (node (lf 10478164982626875818004) (lf 1116998269764829248) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823350956091) (lf 9371810782835944980538) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587343) (lf 1103500667773452336) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 8191327237512327004198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3244351) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 1053928081825529884) (lf 11745419427) (lf 11745419427)) (node (lf 15503843527) (lf 125358016593996) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 7674512144379207122956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 128653330300956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 128657893703776) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 8560262109091584475156) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670547) (lf 102263909990440) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577405095) (lf 864785692227010604) (lf 16577405095) (lf 16577405095)) (node (lf 16711885013) (lf 1103472078725873686) (lf 16711885013) (lf 16711885013)) (node (lf 1007709) (lf 111063023042592) (lf 1007709) (lf 1007709))) (node (node (lf 4228128799) (lf 116557561380948) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117023) (lf 1026922976333447226) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179345) (lf 1103503967784779846) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 891813893100847152) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 1777801) (lf 8412724220483030745172) (lf 1777801) (lf 1777801)) (node (lf 16712016101) (lf 765688905285763084) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1144016568389681192) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 136355146301546) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007699) (lf 8191210135125922136086) (lf 1007699) (lf 1007699))) (node (node (lf 12416376969) (lf 918828887084204043) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 134705744511008) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 828755800930730020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293663) (lf 125353386082390) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744817) (lf 136351925076026) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772475619) (lf 630578716770140168) (lf 15772475619) (lf 15772475619)) (node (lf 3375389) (lf 891817192172601406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188972292462395396) (lf 3424597) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129205167022243) (lf 8633995046589074866204) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772246211) (lf 9371999948313946046548) (lf 15772246211) (lf 15772246211)) (node (lf 131407411962059) (lf 999900281742016524) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 1026937269984591912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 1103486371437723656) (lf 48933972369429) (lf 48933972369429)) (node (lf 1108019663920054450) (lf 909811792090497050) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10404224882845061103626) (lf 102263641784378) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 9150611975841031946284) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 101166210834470) (lf 14832738461) (lf 14832738461)) (node (lf 1148553160883421374) (lf 8191327236412815376420) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15235063971) (lf 15301640199) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1144019866924793920) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 6494001586253917896712) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309863) (lf 1044949475108126800) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8560226109981379395658) (lf 1138821)) (node (lf 1026915284114751620) (lf 17046757502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369674885) (lf 1026932871938097228) (lf 15369674885) (lf 15369674885)) (node (lf 135805726957799) (lf 8781650052977196253192) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 8486511165991677591580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1144042956669141078) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 855765297221861396) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 1008892084880637963) (lf 12013756563) (lf 12013756563)) (node (lf 3422855189) (lf 15435874344) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038939215151126) (lf 1103496267310956556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 8191264180520473935898) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86322065875085) (lf 112159246434380) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 8633995063081749282874) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018385) (lf 134704134553680) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 936849888971980842) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 7527046286976412385308) (lf 26940786663461) (lf 26940786663461)) (node (lf 1908935) (lf 128656551526476) (lf 1908935) (lf 1908935)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 864785690750451752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 9372063005305799114848) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 999881586956828694) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848892909928580) (lf 5771689995) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12013854871) (lf 9150449846254446313516) (lf 12013854871) (lf 12013854871)) (node (lf 2040025) (lf 1103509462121775126) (lf 2040025) (lf 2040025)) (node (lf 2105581) (lf 972881979022753824) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 1026937269984591883) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 8486511182484352008250) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214564942040) (lf 1103500669518282826) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 999900284157935664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7527136358968959959068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077577) (lf 9150593983432754987092) (lf 15638077577) (lf 15638077577)) (node (lf 59930564976683) (lf 7969732107153134878732) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1026926274868150312) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 134699302215688) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 8781541974282720559126) (lf 679987) (lf 679987))) (node (node (lf 14563844233) (lf 11543830572) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1053936877918928940) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 134702523777060) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 7305703376888051138596) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10625612834976808796176) (lf 1106006) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933595545776) (lf 8633995066380284166208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772442787) (lf 8191029983444245594120) (lf 15772442787) (lf 15772442787)) (node (lf 3490077) (lf 1044939579503476798) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 954848888681562140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 1026943867054456918) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690250) (lf 8560181039900245147660) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456905) (lf 3539327) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 1144030862041055272) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429731860) (lf 1103500665089097736) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 1026922976333217803) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 128654404042796) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001951) (lf 1103500667102363686) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018081) (lf 8191147093527231856678) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013887651) (lf 1117018060974129252) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 125357211287616) (lf 15235375299) (lf 15235375299)) (node (lf 15906676901) (lf 8560036922513145774088) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 1071975470918910040) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 7969903271426765963326) (lf 155653)) (node (lf 6778298403) (lf 1117019160485757030) (lf 6778298403) (lf 6778298403)) (node (lf 15369609411) (lf 136352327729216) (lf 15369609411) (lf 15369609411)) (node (lf 61029942616103) (lf 8781442887394336833544) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 3277145) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285802504204) (lf 1035953265466703958) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1941613) (lf 6051225691885624573972) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 85770966990876) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 136347495612456) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510599237781) (lf 666609718919331852) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800663) (lf 8560054946807259938842) (lf 8523800663) (lf 8523800663))) (node (node (lf 6862900449933387776138) (lf 1144016568994218042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 9372062976718496792620) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357932668928030) (lf 1103503965905731626) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3522869) (lf 8560289168072744091736) (lf 1204359)) (node (lf 56627600613411) (lf 837755296490520604) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027664488512300269574) (lf 8412724216084984234060) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608413863) (lf 6124985642184786214924) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 8486529180390187106332) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833871) (lf 828753600833699860) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5704425491) (lf 1053928083772227612) (lf 5704425491) (lf 5704425491)) (node (lf 12819308723) (lf 1144050653250650152) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769431) (lf 1103473178103300116) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 792724797103849504) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282651873428) (lf 13690830859) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691405487) (lf 8412670162993851039802) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332555735073) (lf 134705745166440) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 7969885246033140170794) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 8486276978811053899804) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143175) (lf 1008922871206690900) (lf 15638143175) (lf 15638143175)) (node (lf 66527500754985) (lf 6272586616372495335436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 11543085096) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 136354743648356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712428351662) (lf 828759098526138390) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1252047977422446598) (lf 1105960) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 855785096216887446) (lf 112161729380396) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14967005339) (lf 16443179040) (lf 14967005339) (lf 14967005339)) (node (lf 2007229) (lf 999917870841004064) (lf 2007229) (lf 2007229))) (node (node (lf 12819095707) (lf 14227767307) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 125356808634426) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1103503968992739416) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 7969885249331675054128) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 105563585773596) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609002) (lf 7969759128750899150860) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1008918473160097832) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 134699301470216) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 8560262110191096102934) (lf 2007219) (lf 2007219))) (node (node (lf 118759605059732) (lf 1144008871808172043) (lf 118759605059732) (lf 118759605059732)) (node (lf 11585104749883086422042) (lf 8486511174787770613804) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810637) (lf 1103496268921569316) (lf 1810637) (lf 1810637)) (node (lf 140204310388927) (lf 891813892295540772) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2617548835) (lf 139646433148939) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8412670166292385923136) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 792708304429383688) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277089) (lf 1071965575314260038) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 7969903275824812474438) (lf 286731)) (node (lf 6778331173) (lf 15704342539) (lf 6778331173) (lf 6778331173)) (node (lf 1679493) (lf 8412670172889455689804) (lf 1679493) (lf 1679493)) (node (lf 61029808136231) (lf 999900281473581064) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 1026906483659030556) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738507) (lf 1144039658134208598) (lf 14832738507) (lf 14832738507)) (node (lf 7315693645) (lf 7453178241490100633620) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 837755296490422283) (lf 10134659219) (lf 10134659219)) (node (lf 417827) (lf 15033172008) (lf 417827) (lf 417827)) (node (lf 48934106587207) (lf 1103473177566429196) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040055) (lf 972878684917268506) (lf 2040055) (lf 2040055))) (node (node (lf 15944730714125) (lf 1008911876090232843) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1103490772168654896) (lf 15101321375) (lf 15101321375)) (node (lf 3285391) (lf 1044936279760633894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 10847144904496058220550) (lf 85767678656540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768159698950) (lf 9150593979034708475980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 3309929) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 8634112140179386712092) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8634112177562782056544) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 8191246162823429537812) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 1116978478555529244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819308695) (lf 102266124582956) (lf 12819308695) (lf 12819308695)) (node (lf 15101272277) (lf 1103490770289606676) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 972874282441244704) (lf 1007723) (lf 1007723))) (node (node (lf 1302559) (lf 1144026463994478603) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9150539925943575281722) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600452128) (lf 1103509464806129726) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 8560262121186212380714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 7527109337371195686940) (lf 57727649128457) (lf 57727649128457)) (node (lf 1908945) (lf 14227783764) (lf 1908945) (lf 1908945)) (node (lf 136904835916005) (lf 8559982881516640485388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 3506547) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1008908577555300392) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252525584) (lf 136354877866086) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974931) (lf 1044936278686892054) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 139647037456424) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974287171734) (lf 8412670155297269645356) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122060556353690) (lf 134704133701664) (lf 122060556353690) (lf 122060556353690)) (node (lf 1153055660864929980) (lf 828753601907441700) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14966841503) (lf 1144030862041055243) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 128655343566906) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 1103512766159634536) (lf 15772459235) (lf 15772459235)) (node (lf 3244315) (lf 8560226095687728234544) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740061023700435124228) (lf 3342673) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082649251) (lf 8265060165114212745244) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980291) (lf 9371981933915436531796) (lf 13758980291) (lf 13758980291)) (node (lf 131407546245347) (lf 8560081960708442816524) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 1144026463994478632) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 1103475376321282056) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 747682203089240090) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 954865384644313146) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9371954890327439704108) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 1103512761596231716) (lf 15101304989) (lf 15101304989)) (node (lf 1153061708850118846) (lf 999900283352629284) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 11208532131) (lf 15033524320) (lf 11208532131) (lf 11208532131)) (node (lf 1663171) (lf 1008911876090413120) (lf 1663171) (lf 1663171)) (node (lf 1603340847750594596) (lf 828752500516749320) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3211559) (lf 1071967774337515594) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 8560262136579375169606) (lf 548899)) (node (lf 125905692565637) (lf 16644104312) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369674957) (lf 9150539935839179931724) (lf 15369674957) (lf 15369674957)) (node (lf 131407277777123) (lf 8191246156226359771144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 1116978477548617756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15906513101) (lf 1144040757645852758) (lf 15906513101) (lf 15906513101)) (node (lf 15906726093) (lf 738671705165398036) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 954848888546885643) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 15301640232) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 134702523580428) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7453376403172240179226) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875817996) (lf 1144019867529101376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823350956079) (lf 7822338323837052616762) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621381278) (lf 1103509463866605616) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3449251) (lf 8560262118987189125158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 10469310492) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 9371972922318135263308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7969660049559096819724) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385035) (lf 3457387) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 9371999917527620468764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 9371999954911015813216) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485263) (lf 6272586621870053474326) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537312389) (lf 105557411561483) (lf 10537312389) (lf 10537312389)) (node (lf 16577405079) (lf 8412580083304722071596) (lf 16577405079) (lf 16577405079)) (node (lf 16711950553) (lf 1103478675795738646) (lf 16711950553) (lf 16711950553)) (node (lf 893021) (lf 118759604551712) (lf 893021) (lf 893021))) (node (node (lf 6375612447) (lf 1008922873824018516) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 1053944574500323386) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490641) (lf 1103509465343000646) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260687) (lf 909828291610361904) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 8412553052910864777244) (lf 58827831877675) (lf 58827831877675)) (node (lf 1908873) (lf 8486511196778003169364) (lf 1908873) (lf 1908873)) (node (lf 136355080093924) (lf 855760899175350284) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 918839882200645672) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 139653681234026) (lf 15101206735) (lf 15101206735)) (node (lf 1007667) (lf 7969885235038023893014) (lf 1007667) (lf 1007667))) (node (node (lf 14563860617) (lf 954857684640038923) (lf 14563860617) (lf 14563860617)) (node (lf 2039993) (lf 9371900847131911159852) (lf 2039993) (lf 2039993)) (node (lf 6510321749) (lf 1103473179177041956) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 7969759141945038684196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528777233) (lf 125351037157387) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557171377) (lf 139650460008506) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 5682263782215928414216) (lf 15504007363) (lf 15504007363)) (node (lf 3391773) (lf 936853188446388286) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292932182022) (lf 3490133) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 6862972516324592599178) (lf 112160655638556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 136353669906516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 1044936278015803404) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1053958868151468072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995624981) (lf 1103490769484300296) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040053) (lf 972862187813208090) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 102260353220619) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 9371972904725949218860) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 17249067257) (lf 828755801064947750) (lf 17249067257) (lf 17249067257))) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 8412724209487914467392) (lf 14161600707) (lf 14161600707)) (node (lf 15906676963) (lf 828753600028393480) (lf 15906676963) (lf 15906676963)) (node (lf 3326247) (lf 1071971072872398928) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8191327257303536304202) (lf 1204357)) (node (lf 125355399856260) (lf 17046683659) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276964814980) (lf 1053954470104973388) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407277777095) (lf 5534689831825006821388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 8634085118581622439964) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 16643981398) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 909808493555613716) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 1026906483658555399) (lf 14161240211) (lf 14161240211)) (node (lf 20669939748) (lf 15704342568) (lf 20669939748) (lf 20669939748)) (node (lf 103367511405016791359471638) (lf 1103500665357533196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307046488) (lf 8560199061995336056858) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 103914386186381) (lf 112159514869836) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732696719620923932718) (lf 112162668904506) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 53332690018337) (lf 114361558327376) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 972878685991010346) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630345) (lf 9150639015030982262860) (lf 1630345) (lf 1630345)) (node (lf 9076870067985174806694) (lf 7453160222693544607756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 3260783) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 918828887084204072) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 126459138850916) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712696983758) (lf 828752501456273430) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 123151745089547) (lf 1237015) (lf 1237015)) (node (lf 12819161239) (lf 7822338316140471222316) (lf 12819161239) (lf 12819161239)) (node (lf 14967087307) (lf 1103472078994309146) (lf 14967087307) (lf 14967087307)) (node (lf 2105565) (lf 972886377069330464) (lf 2105565) (lf 2105565))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866527) (lf 123157785346106) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564942032) (lf 1103509465611436106) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227925) (lf 1044936280431722544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3391821) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 7822284264148849655836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638143113) (lf 9371954912317672259668) (lf 15638143113) (lf 15638143113)) (node (lf 61030076801099) (lf 8560027917512914272268) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 12885426216) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 134699570651148) (lf 15101206673) (lf 15101206673)) (node (lf 13651140118577370775602) (lf 7969903249436533407766) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14564139157) (lf 11543085067) (lf 14564139157) (lf 14564139157)) (node (lf 32439015923739) (lf 11543429164) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 101166076616740) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 7969786163542802956324) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10625756950164884652048) (lf 704523) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153027620231151800) (lf 112163071557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8634112179769926238370) (lf 693629111553441800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522845) (lf 936857586492899398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106507) (lf 3424599) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 8265096193911231774748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140365) (lf 1035951066443415638) (lf 51132727140365) (lf 51132727140365)) (node (lf 1071986469458690218) (lf 8191264172823892541452) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14026940553) (lf 85770966892555) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 123151745466408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522515988) (lf 1103503963624030216) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 7453232287984164061210) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537361555) (lf 1053944576715079738) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 9150638997438796218412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701903) (lf 1103503965637296166) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249018049) (lf 8560081975002093977638) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235113123) (lf 1144039658738401380) (lf 15235113123) (lf 15235113123)) (node (lf 1679555) (lf 126456722931776) (lf 1679555) (lf 1679555)) (node (lf 9003074085041039229092) (lf 828759097586614280) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195179) (lf 1044957171689521246) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 8560199081786545356862) (lf 286725)) (node (lf 3020234789) (lf 1144040758250029158) (lf 3020234789) (lf 3020234789)) (node (lf 15369674947) (lf 139650862661696) (lf 15369674947) (lf 15369674947)) (node (lf 57731273252903) (lf 891813890416492552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3162463) (lf 1269899) (lf 1269899)) (node (lf 59926403964965) (lf 9150539909450900865052) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432139) (lf 1053967664244621398) (lf 14027432139) (lf 14027432139)) (node (lf 7315742821) (lf 6125012668180596998164) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 774704906874748956) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 139646433148968) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368533) (lf 134699569905676) (lf 14564368533) (lf 14564368533)) (node (lf 7986798679) (lf 7453277323980437848090) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 1144016568389681163) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 7527136375461634375738) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424395685918) (lf 1103509463463952426) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227907) (lf 936849888703545382) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 864776894657396764) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106338197510) (lf 8486511192379956658252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 6272559594774731063308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 125354795368476) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 125359358771296) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 8191102047635353419796) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1946329093) (lf 10470088732) (lf 1946329093) (lf 1946329093)) (node (lf 12416606375) (lf 7084387488397454164012) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769429) (lf 1103475377126588436) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 101166210138144) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990895282651873420) (lf 13691347020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691405471) (lf 8486457139288823463994) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 134706147819630) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 8560181056392919564330) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 8633850931400998748188) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564253833) (lf 1026937269984608340) (lf 14564253833) (lf 14564253833)) (node (lf 66527500738601) (lf 7010456379322219577356) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1116987273641295912) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 139653278580836) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 8560081966206000955414) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256777031044682629126) (lf 327691) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287270054) (lf 9371864818334892130348) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14966939803) (lf 134702925594656) (lf 14966939803) (lf 14966939803)) (node (lf 1941725) (lf 1044953867785797664) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 14228217940) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 9150611983537613340730) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1103509466550960216) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 8560181059691454447664) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 9371810766343270563868) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 9371972926716181774420) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261412394) (lf 8560054939110678544396) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1026932871938015272) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 74775045341192) (lf 1745107) (lf 1745107)) (node (lf 2023651) (lf 8781623039076013375510) (lf 2023651) (lf 2023651))) (node (node (lf 972878684649324680) (lf 864793387331960843) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559979) (lf 8634085127377715462188) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810589) (lf 1103500666968145956) (lf 1810589) (lf 1810589)) (node (lf 140204310257855) (lf 909828290805055524) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2885984291) (lf 15033171975) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8634031095177303195712) (lf 5033746499) (lf 5033746499)) (node (lf 1603340847951945826) (lf 936823494652723208) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3326241) (lf 972888582535184458) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 8560199086184591867974) (lf 548875)) (node (lf 6778363941) (lf 15704612970) (lf 6778363941) (lf 6778363941)) (node (lf 1876181) (lf 8486457149184428113996) (lf 1876181) (lf 1876181)) (node (lf 108203214782563847118798918) (lf 1044936277747367944) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1035913683047989276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15906480331) (lf 1053968763756265558) (lf 15906480331) (lf 15906480331)) (node (lf 7315693613) (lf 7969687075554907602964) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 864776894657298443) (lf 10403094675) (lf 10403094675)) (node (lf 417811) (lf 1117015860944044072) (lf 417811) (lf 417811)) (node (lf 52232775721031) (lf 1103475376589717516) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 999900282681540634) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888187405) (lf 12886007872) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 8412580091001303466042) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862863) (lf 1103492971191943216) (lf 140202833862863) (lf 140202833862863)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 10847144907794660253702) (lf 1008892084880736284) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893165251) (lf 9371954907919625748556) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 126454307012636) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 126458870415456) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 8560181044298291658772) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537312403) (lf 1144000076319801372) (lf 10537312403) (lf 10537312403)) (node (lf 16577454265) (lf 9371783753541599313964) (lf 16577454265) (lf 16577454265)) (node (lf 16711885013) (lf 1103500665894404116) (lf 16711885013) (lf 16711885013)) (node (lf 1007675) (lf 1044931877552914464) (lf 1007675) (lf 1007675))) (node (node (lf 2214846491) (lf 1144026464867303500) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 9371900854828492554298) (lf 17114341567) (lf 17114341567)) (node (lf 12986944727638820388896) (lf 1103492972668338246) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162383) (lf 8781623050071129653290) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 7822257242551085383708) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712265) (lf 1117009263874195540) (lf 1712265) (lf 1712265)) (node (lf 15638257893) (lf 738667307118886924) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695883) (lf 3252619) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1053944574500093992) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256791076880) (lf 139653412798566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974899) (lf 1071957876451164182) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 139646432772107) (lf 12416376981) (lf 12416376981)) (node (lf 1107989973884518550) (lf 8634031084182186917932) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122060556288154) (lf 134704670638112) (lf 122060556288154) (lf 122060556288154)) (node (lf 2089087) (lf 7969741127546529169444) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 123154362794070) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421873) (lf 9150639005135377612858) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (node (lf 3277083) (lf 8191327243009885143088) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188959098322862084) (lf 3375445) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204361715875) (lf 8412634117704157593628) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772262603) (lf 128657088397396) (lf 15772262603) (lf 15772262603)) (node (lf 131407546245323) (lf 909828289194442764) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 116554004594728) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 1103478674856214536) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 765696601867157530) (lf 1859763) (lf 1859763))) (node (node (lf 10404098780955983101962) (lf 954865381221548043) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911276699) (lf 8634103141776224976940) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1103478676869480486) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708849987774) (lf 1044936279626416164) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 1728707) (lf 1053947873035206720) (lf 1728707) (lf 1728707)) (node (lf 1603340847951945764) (lf 7969732104954111623176) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3227943) (lf 972891881070067792) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 8781623065464292442182) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 16643981323) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295867525) (lf 9371900864724097204300) (lf 14295867525) (lf 14295867525)) (node (lf 128108608643271) (lf 8191327221019652587528) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1144000075715493916) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432077) (lf 15704342614) (lf 14027432077) (lf 14027432077)) (node (lf 15906726061) (lf 747678904554356756) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 954848892238331932) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1117018059967332392) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1103490769752735756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264484952) (lf 8560181047596826542106) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10478164980977407000588) (lf 1144019866924613643) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 8265060181606887161914) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1103512762401538096) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7969786166841337839658) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1116978477548240924) (lf 15503581351) (lf 15503581351)) (node (lf 1712327) (lf 8634112166567665778764) (lf 1712327) (lf 1712327)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385031) (lf 3539307) (lf 385031) (lf 385031)) (node (lf 8707709976289488486540) (lf 136349911810076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 136354475212896) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 8559982887014198624278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474325) (lf 116557292929064) (lf 14295474325) (lf 14295474325)) (node (lf 12819259559) (lf 8633941012189639344172) (lf 12819259559) (lf 12819259559)) (node (lf 1843417) (lf 134702523662358) (lf 1843417) (lf 1843417)) (node (lf 208915397443676) (lf 122058139484192) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2080595991) (lf 1008922874092453972) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 12482953274) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005191888) (lf 1103512763877933126) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293455) (lf 936849889374634032) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1351813) (lf 3244363) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 8633913981795782049820) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638143185) (lf 8634085149367948017748) (lf 15638143185) (lf 15638143185)) (node (lf 1925227) (lf 909804095509102604) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 105558888153128) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 9372063010803357253738) (lf 15101206733) (lf 15101206733)) (node (lf 811091) (lf 8191246163922941165590) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 94563771711499) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1008900880974135340) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1103478676735262756) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 8560054952304818077732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53330676293661) (lf 125353654517846) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695665) (lf 9372062984415078187066) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 666607513789169672) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 972881985465417790) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 9150503880653881835548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 8560145011103226118156) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 14227767336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133264076821) (lf 1103492968507588616) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007269) (lf 7453223280784909303834) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 102263910219834) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 8634112148975479734316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001999) (lf 1103492970520854566) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249067233) (lf 828759099599880230) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013854883) (lf 15301640203) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 8634085138372831739968) (lf 15235342531) (lf 15235342531)) (node (lf 15369789605) (lf 7969741112153366380552) (lf 15369789605) (lf 15369789605)) (node (lf 3408169) (lf 999917876880851032) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8560262138778398425162) (lf 1335429)) (node (lf 1026915284114751620) (lf 17046790270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 13690912844) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 123155772080156) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 17046683734) (lf 5436465223) (lf 5436465223)) (node (lf 1067481769849749676) (lf 972858889278324756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 1026906483658555403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939732) (lf 1117021358502264872) (lf 20669939732) (lf 20669939732)) (node (lf 1777753) (lf 1103503963892465676) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 8560262112390119358490) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 1026932871938015243) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732696719620923834398) (lf 9371864826031473524794) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332689952801) (lf 134704671424600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 999900283755282474) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 774704903586414620) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564335815) (lf 9371999943915899535436) (lf 14564335815) (lf 14564335815)) (node (lf 1908841) (lf 8559964867118130970636) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 954857684640038952) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 128658162139236) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983726) (lf 828753600967917590) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1252017190627065862) (lf 126453166161960) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16577454247) (lf 8265060173910305767468) (lf 16577454247) (lf 16577454247)) (node (lf 14967087259) (lf 1103509462390210586) (lf 14967087259) (lf 14967087259)) (node (lf 2105533) (lf 999907975236206624) (lf 2105533) (lf 2105533))) (node (node (lf 6375596055) (lf 1053958870097805396) (lf 6375596055) (lf 6375596055)) (node (lf 17114325167) (lf 9150593969139103825978) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564909264) (lf 1103512764146368586) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162391) (lf 1071957878195994672) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 864776896133988380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044953874766020744) (lf 8486529211176512684116) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61030076801067) (lf 828753600296828940) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 134701181263908) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 8560199059796312801302) (lf 2023669) (lf 2023669))) (node (node (lf 14564139145) (lf 11543863340) (lf 14564139145) (lf 14564139145)) (node (lf 11585104751532957909034) (lf 1116987273641639980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241755165) (lf 1103486373316771876) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887647) (lf 8191147092427720228900) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 87046201075363972919820304) (lf 1138774) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620231151792) (lf 9371864829330008408128) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 6272586614173472079880) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 972886383511928902) (lf 3178785) (lf 3178785)))) (node (node (node (lf 221195) (lf 3490135) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 15033172054) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071986469458493610) (lf 8191327223218675843084) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027202705) (lf 9060024331) (lf 14027202705) (lf 14027202705)) (node (lf 105564995961004) (lf 126450683002920) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531274456545771540) (lf 1103509461182251016) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8121147495) (lf 6494019610548032061466) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550643867) (lf 12483354682) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 9371999926323713490988) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701855) (lf 1103509463195516966) (lf 69825498701855) (lf 69825498701855)) (node (lf 17248821441) (lf 8781442903887011250214) (lf 17248821441) (lf 17248821441))) (node (node (lf 8338730055520019054755) (lf 1144039658134208523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1745091) (lf 128655746220096) (lf 1745091) (lf 1745091)) (node (lf 1892455) (lf 7969786148149640167432) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 1071978769453793374) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p40007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a60f6821a8ffb1ff412f51a786a20f72825c0892095469616f86c68f6b12fc31e40bf8f6a02fa8d1c153069d468629b85c0a33f03fc25980dca33b03fc8cdc4b501b9466616c83048f1b016c05f805b0f19465e13f82f2a32b0fac01b50ab878e076a3d7c0bf21561eba8c9c8470f35464602d80830f1e45da89ad13503c1463e1f39168a31b03fc8c4518b88ee137a470c84910ab238442a518981120b4c06e518780b601c605f87af11be1e6c038800722c145be02d916e9097016c8c347b3817e1ebc3d988df119e1e6c425918780de0024212518581ee46028c1cb1b163a1a8c591518180ce0b5406e517f8192036c180517d89860b8c361517b807602523dbc0bf0f6e223c46086aaa2f3032418247ffa21e1ffa8b3c0eb094a459a8bbc49d00b60f9c213517580b6109a8b9c2e50d8545c616f86c2a2df002403747b98f7202fa8b6c05b028145ae06280d7060145a63308466a2cf093487ec05b21f920d605f87b5117e20d41cd51658f5e02fa8b1c35b07414586863822a9193239c46486dca2bf016c11e803f00d945761ad839aa2b7430403a515981d2090416087f2a2af0f1c17b51558b3e133a868c1ad018a035c3a8839f078a0c123f9c05b21ea223c3f982290022001c86850f580b61e8c3e290f4a1b722fc41a4785802e02fc86d87849007223c40151538b3e128482b515190c6133a8a7c1ef056d214641c8850a29b0f44182514b83de085a3d8c7b1017d415e05f84cf20ae1eba8a4c0f705f9451e88881daa28b0cac1ef514380b60384048806f2283443c3d5425986b6096289fc2d7078544ce06b9132a27b020412c513b85da0f3289cc393079144de47a882991ce20a289ac7c10fc544ce0628304a25703dc895513190da20e43d6512f85aa0c1287cc08501ee0aa487c512d91aa20fa895c2a9060144a638c91278e6e234c47388e48ff323143fc47978f2e21d244ac8950b55449637e871891ab235c46a51238f6e02fa850c87f113223e2438c8e710e141ce185831e8ff71fec83982f0904f428441347578e0a15e43ab512186160c72478c8f311e242c288fc4b701b91fae07a87eaa23b07b410b511b81921b0a886c30b2219446612d87fd817e436c3fe511791be1fea88ac1e90c1a08c2889c8cf0fdd44463f1910f919e1e7a875c05d027d051e02e80bf21d6051a886c31d21320d82885c8f3104d442618e9107a15e1c62408c7fd10220bca3d4c8e10f51441686182f2a2071e643ab51018f3242c287cc04f014d1e2605f87b30f121fbc11750e991c21ff2552c05f21f11fae0428047014d1e4e522820f15491e3e42880bf0f261ee23c1c7eb0fe61e0c3c7879b109e43a287fc7b3017d43f605f87af0f661e0c3c4879b109643a68748070a1f7233c42550f983d208aa87bc3e70a2e10b287ac06d000a04fa879c09105e21ea4408c8e1102143c604584b101b943be87580bea1db1e3405f47c1919e1f02875c7c1119e1eca3c6c78d0f69205e3c78816a1d3002421347bf91be1efa873c05d007e03a4872c06d218302fc860879a8f9f22fc3e750e3841a31ea3e1c8470fbd1e363c687c3027d438602f80bf0f661e243f78228a19b43343f550df836e04fa86ec8df0fd51f2e47087ca908f237c42350db91c21ec286cc7df03b9435e0ed90d5817e43043ef50d38f8622fc3f850d1827e01b4867c7bf219b237c3cd47bb91c21eea110c0890441432e3c787f2a19323d4458c8e71161431e3f980bf0f1e1eda110c2dd04f1086610c801f044143160f48228a18702fc40790c191be1eba85fc70116c142f637e8755217740c438b50b9804200d410b50b78eaa1e66478879911c7238c39b50338dfa40ca85ac0d90785426684c8826a16707dc0fc86f28f2f1e5c46d50b18dfa426a849d093104d42be469881d91ce20723cac8d50f2a20fc1e450ad85ce0f22855c78310c61332854c1cd0786429e06d8594a14b1c3437a877d06a61c92851d061006d42863cc883aa13f16a443888e7112542760eb83caa1371cac3ab481f903e0f2c3ca883ea13323cc40d5097863e418e39b9063103d232e46586dc90e7235c43950958e121db2849c8f311a121be437887991e621e2848c37706f20c5c13b508da11a1bca847c8d7103d423601880330bb9422e2b99089813a069a843c1fd05be09da827c6e1209d42161c3874ca1070b7413a508185b609da83fc5a9112b235446b8894a0fb1dd4391507b83e207bc1bd507986ee0dec04481ef05ba09da83bc1ef053e09d283ac2f30fd641ce46f880ea0e30e041bd506f8ef241b61c2874ca0d72134834c8bf0f85188630b86210de5419e06780d5006d419639b889f20c7235c474506183e207cc379505f8986037282ec56b0931416e3858726910f237c44347298dea1ca282cc6f50e121c9282bc8df10c516d616c86c48b6316d42d8874ca0ab1cdc1e488e511ce20f2829c69d0dc641462b983890e99413e1c3904d8ae61d32338c67120970b7c13c504983ea09d2823c7190bd24116469889d91ce2272821c29120831cdc40488c511d540fe371869d207b15ac3a6503b822640e608e81a4a06f135426e80dca06b1bf439586390c7a18fc35090338e321d54818c8d1205f23cc47844eb89d640b662c852318fd13ae2928527189913a627484eb006d40ae38d90298d9e0c72813c68b1639) (ReplayFast.packedGroup 6 0x6560eb8194a4df235438d526d8b8e19a2935c85f0fb149a602f884f21f6432c87f800d0455499e04184a91131499600e8216a4c715942a8526180a202a292fc7a910914976126925b87ce49662139257a32601b2476c05d0a2e23b48358140a4ab063c048439b85860f1c1cd52538dee0872928c5d30cf520d616183c71069493e2b681aaa49b464c037524b808e02a2924c4b70d81491e0e181150309491606480c723d2174c36152438c061a9a2dfc5370b7316fc39e85b8a4830b5c18052078122481c0ee523f878e06cc8a3523d837a43aa91dc5f9083a11442b1850aa3fb1a4c8fe5239830a04742a5523781fe0c0291ac03f00d9471e2ed91c68c5b12d42ca46278c4e18b437952338ae21d321fbc3f707ea1bca3fec08105920d6c3fe5231a19a08aa8afc1e523ba457a917c0ff060948b60c581daa457128444c522980ca072406e43d587aa1d32913d1410125489643684cea4471a5434052218786485e1c19216a1c30b1c0f4808121c1487e16c82fca43b0b64180521b859643fa90cc56f0e99485e188837aa42b0f4416b8304874f0e9c06e521385ae07348ce505f839a417a908c6c50d86483e2e98680a41b169c265520b8d2e0ae28e5c1c900ca472a904c1dd0126481e3d487e0a40b156c39b52038456005421351f7898647da900c4bf086947fe16086050d4d417e172905ea3fb173434051fb8f7a1eaa8fcc5d30c7147de3b491e8a3eb0c2c1af51f3a24242641af51f18b4e07728f7c61d086947b60a090d304611e2e834878aa0eb0b043029075045547ae28b8140a1b3226486c51e985ca1b128f3d07b042d47960c3813aa3c70fac21a51e1804e085a8b4d11322d1477e2ff8434a3bb1e6c86e8228a3b70b9415ac4c101b90ac615a874905611d861728761078547663b48594a3af1a543a651d5a0ca17b28e9c109035e1eac3e090eaa3a302443d5919fa21e01b28c8c0f9092e02aa8c7c80304b545ee34b82b68ff7020414081e70ff545d63ff806c90230afc408516d8e6e0fc642183ca87df0fc41f786f2a2d306ec25090fea2cf01b48b2d0cf239d458625184cca0b31dd482c51598f36455e3df90eaa2ab0afc140881183ce204412d50f391d2225c2d4434d81ca010c14490f2868b0d14375834c8ff70afc3fd50f380fa43ca8a1c05f22c11e2602f8788a2071cac881511581e61332886c08322cd440625291908f0701843c150e78362439a3f7c05f0fdd09660408258a1ef12848aa50bd8586455a819c08322d123ce041918e91df018488a48ed894e43da475c72b2201239e03e914291cb1cac819413f836204fa46fc069233d235e0d8916c919f06c48ac48cb893e45d2462c07d22f5230e397910c91831cac85e406d80b601b2039c05b00e501be02d806e80eb016c03a466b8e5a19aa333c72d0ccd19a639686688ccb1cb433246638e5a198a114c05f0451025603e809484b7020412d416f80fe05ba0b9c07f02e510a60308428884f0184213409180fa0242232c08308c910960308424885b0184216442b80c210aa0b8c07f02e108b602f822c8463017c118422b80be08aa117c05f045d050602e8140828701740a1414580ba0512231c08308c5024e03e8092812f01f404b425f8102097a233c08308cd1d4e395875286bf1cbc1af43658e5e0d921b1c72f06c50d8639783608eab1cac3aa475b8e561d6a3acc72b0eb10976040825c917f235c465487d91ae21f244fc8d7113d22e647388e490bb239c42e480591ce20123eac8e70fa91e1e46787869157233c4554883919e220a3dec8cf0f79226646f916490a7237c45c484591be214a421c845108520c64228830904b2114412480d908a20323eec8450fb9225e44c889690ff226443f4875913221d2430c89910c11f6e44c87da916b231445a48a7918a229a42fc8c510bd228646288a08f2323cc3c848af91e622ba41cc8391185224641c889090db20e4436488f911e2302456c88f11591fa644787e8911b22fc4464885917e22123f2c8bf0fc91cde477873691d323b439b48e591ca1cda466c8eb0e6d231e47487368dbb233436e4791918e1b7200bc791002d1e2e3c580168f0f1e1c00b514781d2016c8a351cf8212437e02e90de8eaf1cac3ab50878112421a840c0892101420e0449082a0fb1bd483e505b8dea416a83bc08920ed02b604280ac8157021405545fd8dee17f223ac08b08e908e6033823884fb022413e4275811209d213bc08904ed09e60448278a0930224824427b811209ea390c6f50e41142e37c850a8ce3022433840a9810a02a2053c085014d1c8e37a87228e4f1bd439347258dea1c920c2c087030947363bb874ca3970b9488f47fb8ff6096a8e4c6990e99451e8a3806ca38f176401b480990421e7e462880883471e7c467881322ad06860d1874b03413a7634e82b29caf395c0c581891c61395e72b818d1d39471616180ef078e0bc221ac069086945763e08832a18b43d441bc88f106d0f86166805f037245741f090c48fdf0b340dc835b218a0e841f0c7ef119e20ca1ecc3e10e7e0f6242dc83910b51f2646f87c8a38701f407282890086024209fc105027d470615c91bf81ee0c128dec0fb237146ee019841ca3730d4418251b7810e071c8ce51b5821e00da8d9c20d208d46c616a8300a35f00d420e51ad83da08728d5c149023d)) (q (ReplayFast.packedGroup 6 0x497c04953fd8d3641ba9c8c70d06a64e429fdc69b0e994fe627184f89bff08ec11e8dfea7ef4dc418e4e1786aa4fda6edc06900ca018c70b8ddb0a2a38529fbc53b27ee3fdc0348fe100ca3b2c28a89daa7ef035406893f70eea16529fbc0d501a21c943848594a7eb3f843068ffea7e70f2442188fa9c0708ec70152df87124b7a9f8c56702fe06929f7c81d063d4fb606980c306094fae1bf83dea7d3159c3a653e780ce01941dc8311069d427e271909f09f121be28d886f09f14f96120823d1eb14f8e034806727c3172c31c53df84823eca9eec06700ca0ebc1a253558e8a4d52425c7a1109a212a9edc6770cf218ca1cdc1b307354f6616091428f071e0c11553d78dda1bc40ff53d5823604440d253d386224f461c08376a79f159c0d553cd83ca4f2e167822aa33f132c8cf8866a793174c34153c78c4a4cb29e2c6b10ba618ca9e1c7110ed941361c1904ca78306dc0848140a77f01740df912287f70fec37953bd818603041f68055006d4eee1638230a773066c9685291a5221c729dbc6f3275312f433983fb08e94d4e3bb86ff0e021bec4ed89df192215842c5876f0ed60e341df83c107721a8435c86af176e037464b93b70e6a4d4c2738c4d0aba156c9d453538d9e1b2c2a6854b02da11841b093530cc54ede2b08701276e1a2460f84db0b794ede36786c90d961cdc4718831115e0d84331816d08c2153a9d4cc1f1526136c9d452e186fe4b829dac067047200b406e53b391a622742f353b186fe1d329d7c70f0ed541b63bf906ca75b1b6419053ab8b8e179a9b1c6cd0d9e4d8a9d4c56d0b794d6638883af26b14e9e37e87168daf1b5c2f652d58aaa4b529d2c7490e8e069c0d2804d01554e8e43088a2a7431734132867ca73f233442f8484a73b0e2434e80a5056d4e6e2008413006d46ee00e91baa7331a3c10482ed05294e5e29692c4a72b0144056520f8116022490753939eea3e143308f8ea7231df4391538f918e423c18e538d8efa14cc3925231a46201b29c5c8790a354e2629c8724a70f0b1c44c5385a43a0f8a982d3050b554e0e96392d88f171e2c09f46dd8dba4e0643a84f8a6ff156c939537d8ae612629bdc6a10ea93a262b08e88a6f3234c40e9072a6ef0c7c9bac82511ba1c6a9b9c5e926e32284410536f870e4d129b6c12103514dae74a818b1c4527c6322864713e1418e8319120a6d31de4908536791a64d9640e91209d33171c2f44e898116021c2c5854e9ca702247448e530316063474c4e539d1202140448e270312394a9aec08b010e158c9ae536389f64d8618f935f904a21da9aec4e70aa14d6e00d802d042d4d663bc876e8c2b18543795357870a021400d8089005a41bc9aad25305714d4e45a882ca6a3233445085e69d13021404480871c8a3bbc0c78e88a69f0adc06680c10609496e252925aa69b006c016821ca697095499ed2870cc94cd639788b89de3283c345895e9d371cbc99a4e8b93f21a1c5074e559d164cf474d818d1ca93a2e7458ef0a6930c2c84b5347807601bc8a088c4a68b0214043856d034d4d0e45f88f6a68303340608300a53f4a7c463533fa58e13e2745ce8b031e391a99ec189031638b272cc18d1cb14cee16d81f504714ce616a932ca66f0144055428d903a22e41468322a66b1a2c12a88e322160d7a999c1fb03fa1bca998c6f303fa0dea997c081057e448a996c1ed04714cae964838901514ca62ca9327818a137a992c8e108cd4c8e07f84dea6431834215531f8106129c44c531d849a3e3298dc2cd038243fa98cc59b0b0d4c5e07b829b01554c560e2837103094c4e3818754891f123c3a6531185a60c02987c2d3052e4c360f7827486bb1cbc1ae88c891e323c44685045a08a1c62985c5c70bd949369268424802f216c00b5257893e495c21553098cc24552983c03b08f6024a982c89711d14c0e04482dd01b94c0608281091c3d4bfe14181e922794bf602b92fb8bf2087297cc057006d079e0f3828522794bde3bb876aa5eb1754979c7130de54bc606480c70ed21b0a977c2bf03ce0a0412d52ed895a180c21350ef836243bc0a252eb86e2420a935c55f011e12149358196a5d31994973c38d04a60dd2972c3c306de4882183c0f701550bfe18380c705fd4b8e847883ea5c30e8c1888374a5bf15cc05281aaa5bb0f8c90985c0a5b717142f452d989c6148427d52d589c64b5296bc89711f14b56290875709f621cc47b52d38efa1d32968c10f03094b3e2c48474a59b130c36252cb81f2137a964c0f901554b1e43a88e8a58b158c273850aa5871a1c93a52c18db2179a95fc871113a179c36b84f8a57b156c24152bb87260d8a95cc565014a05fc0d452b7919a22d433452b59056423c83952b384d641c2958c5750a994a8e29192a309f54abe2e6867aa55b0e341bb52ab8aca11bc2a552a98ace4a92953c7db11d14a960bf854ca54721d4950c8db0e354a7e43984faa53b1bf438d529b85ba0f0a94cc5650dee47222e7c5d10b9e00da938c55924e14a5e29384f8a52b139c2a5529387021d32948d12d07954a3e09b850aa51b04a40cb528b901a0a4a944c52324e54a1e45a88cca50b442c3e9528384d619f2940c7370d921c6a93fc8e30616442c1b2527da24e1c5a93dc26b06e949e61858364a4ef07bc13b5275810602049365273a24e1c6a938c07f00fa) (q (ReplayFast.packedGroup 6 0x1de43b555178e5a172437f88c92a2d548e09490aea13342648fa55218e5e4d22849c393224a424c8fa50afa0e642bc892551f8e1e18f2a8ec1fd03de17f2a76d4ed11ed546e38d94c991a6207443894c89bbb377438e55198e56539aa8bc8d30e31506e45c88c711a6423ca0d8718aa2b075c0cc551382520c8a963d2c709fd5446559812918dd543e8478322aa1b1a8c657550b8d4631aaa84c63b11a5541e8178756aa0b015c10e51b38c8e46caa81c3cd225a1c62a78c4e329e15406010821ca9ff1b7c3a654fd89c64a8aa7dc2fb05754b4e37a92d2a9f349e484c912091e323c438d54f78b921a8c33554f587262edaa79c6510c6953c609492a38e024a8aa77c825063d5166a2c8756a9db235489254eb956e04a463a54e9a11e0c7aa73c8b911a64492877c05d21dd4ade39692b6a9cb0d441a254e38726230a9d3c72b1172234c9d354e191a61c5aa6fc16508a60582a6ec1290a024d7c19154db83ae064aa6cc1f505b609f2a6bc4410c7a1952a6ac7090edd534e0eb8c04a99f533c55954d183de0872a67c687154d53366a98dcb0b3e370a6e2c687194d35466e2859b0b4e3542a65c68718c5531639686872989532627d94c78db60c7a93fc72f24fd53162e392b6a9871cac37e9272a24f449c38e54c194161a1c4fa4dc59a9e167c6e254bf8a4a49ca8cfc0ed233d4976252925ca477015c91d520781c6481a3fec1b90ff952f6076947a939f19044e7544b81de512a904c0e324114d563a09354909703b442542f781e60bda98dc05f263552ee07481dca65312d4994526b8d2249aa98cc4a12631495e076925691db06fc47651638592458a921c4ad248541d61219074a20303b4880546f8d2e51baa1dc043287552e60dd8172a96f1a1c9d55321895a4c8292ac04124a94ae61c192b884b30b2412c50f781e243da85ec0ef217952ce254903291e7129447948ef859623ba473c03b11cd52b62b394aca92f158ca4b547980ae51e2a20c04128814e8634b93a0a6171a1c985538d86ae4e3296cc55525b14cae07c932a827f017409f48c581c22312a49c77929254abe34992aea8d31864a34507785ba41da843c675210d42563ba9094a0930b6c824528ba94652cc0555275a4ea1a4c4fb928b00fa020c34280810d2e25741078293101652d64308482a54b0fb423a427b88ea00d41fc92a504f552ce00f802104ee52c606d84748ee31d1c39d876b0ee21ba41b8854ca95f18343c154ad82fe153aa55c7490e8e52a60bf94a78a9a1bc41bd54a580fe020493c54a3818e032413b803508e949d693a8a0ca943130c943c2df01b949d693a872d0d0a2574466807d01021e7c1498207128d49d639686850d3627dc9439274a93f1cac466549d8dd60dd2a4dc20f052552660908322a92f05fca3a528ba5161a644d2528b93ee1a1403e8081292e269434a8a0d12ba49d4107928b116d525e34e89a4a92b0c441a35493875e4f0aa48c031003a08723d9c7b30006003c926548f8b9a1a4c2fe548d8de20d2aa45d0cf00dd4476024911ca9130a048e25259897a0b7c33b86c08f0749643c153bb83d24eeaa43c7770edd5216029813a9deb3fac80086611f41396672c8cbf0d1a30ea72cc6890d0e30ca725ce4b1cb23bd2a41c5690a15334638387010e0a3342a40c7130b9618caa3fc0fb060951f61bd829720f1290e01d8a42a8f7169c267524b81ea492aa3cc2970bf251de0f7821aa8eb139c2a65473838e4b42a38c6f307de47462eb8036a1771bf485d8752a10307d48404a4381c2474235fc6bf040e083452146bf9446083c51846bd8d7a036c35f546f84d60acaa36c38728d71de41ee54698dce1b8437690b328cf0b5411c5057858603cc82b546580a2029a9d9c68d0bcd273e37f85c527661c624dac9cf136a14944d849cf8a4e148c4e754638d1a411aa30c5c50c821c64469889d11921cc42f353cb8c1a4f2aa25c18f2895517e3cd806ca8bb035406986c2a8b71d4ca2cd0310e3548260209208a8470794a1154578f2a1c7283bc36720ed515689e8803265d514e43884f89c97063c0c48e4aa8a33ffc7f486611f3d513e0df91eaa89b0e341a2544b851202428f0c2a723c151262b28498a88f124405452a18e02146443f92a0a88b1ea404854438b66058a8f0c01923c151060c780e3012550fe09687bd0f9948260c79208a3f7010407191faa87b1abc31e543b85120252a1cc8d90e3950de43884fc87af4fb41eac3d707a950d60f282288f2f1e5c38e5433904a0c8aa18c7010e3550be0f2823b045150b638c90af063d50ae0f49142a8534dc42f74aa5858e2a928afc23d22bd509e4789124a84b0a24882542384764f62a10c1b103c1507e0bf831106ed4f9e38893e6a6eb4dd4839541d847a3da2a0dc6cf063d506642690fb20d243fc0058140a82f172c2fe4e039c0637eaa0ac92d03ae264aa09c8550fd9504616687f28c77207419146378c761b9c31b540f836238728fdc18f23f5503638e85c70d0e4ecaa05c6fd0ea55026237867aa80f0e4c858540587060f0a9bcc3e708c537764698dd7903a0c726eac20d2241374e9bc871c9ba337446eb8dcf031637526e8cdd11ba606346ee4dd1831e06246e85403913a5006107868f0bdd47ee04991fb02594ffe43888930aaa16aa92cc015000e496283ec70920f94fc61c193f0a4bf) (ReplayFast.packedGroup 6 0x4a22b13c5750edd5896afd8c58a0ff41fc38d5623ac461a443448b4eac4730443458b3cac431b3499f5619ac3241e42fe52f38dee172c979561fa502209418e86d50d9e49ca59fd61f0d121a2c59f561f98521a445b3561d8daa0c72b0dcc6f0d162d42815c87710ea209446d902a8f2f1e5c27e56198dde1744ae8561785da0f22b0ac0cb2bb5008e04380232c11584eb028374ac23009c0ff826d01b9583e043802d2ba157ee2b884e7292e05fc2a884bb2bf5583625d84bd2b0d582e25d8594ac130ddc1bc80892c09581e043808906f13f2e2cf8fcaac0b0c5c18c8036ac0717440ff5601859a457a940c8dd250157fe1698276abfb0b7c3b655fb882a4a92afcc6f7062e174437947298a660d5c39455f799aa1a2c5c155efabde1a243458b44a5d3172435192e9262557d6669868b17014fce9f98754ab630e8cad855f3840e0c72af8c68b16d1576e06b81cd2121560e37b8699209955e62bc85252175543e8308216891f1c341888383091d201ea878806aa2305fc61d53ff811612e4aa993b7a11203729b6c8c7119a423c3cf8321052602349b652ad8242069261dc31107720dda246c31107720dd21b4d5830ae60da424695eb196631bc2aa8c3a987f14ec82d4c3b87063354395817f11c6153464b902f0de24ab43ab448d86d221842468cb318de4ffc3ba955c891b21841b48461091a57bc61f8c5716ce32d454e8c2914da1cacabc448d90c20da434c848d196631bc66a95111566576c66993b71875576e38a93feab8722e4ac8c83d0799560e2b3957f07f54ffe2aa8ab32aee334a61fcc6f2bda57bc61f53b783ae325c685c52127fd30fea888cd50e56231c43992d9192d30eeac18bfe90c3159c1fd95912afd123e1ba90812bb50da637c84e70ac6153461f8cb3081e2184669877529aa4edc1b4848e90c3570c2b194972ad20fb4af584e70df2022c2308cbf16f6282c10789cf19921c3caf8841700ae01444308c3b011e342aaf8c037062e51c29dbc7750e125354ac3836f276d562697083a32b11570ea4b8ab2ab0b0a241914c3fa92e118420795eb19661024af688610e5630fcac28ab490c357b4af588e910c230ec5bd95c3156557be61d869116f557b62ac855714e5561e3ba9586abd732fc3478b7aa9d353a436486d526ed57a689295e7a08e234c36c8dd6abcb1b3c9fb40a7809a029aaf1d5090e39330e5bf868f1985578636c85ecabbf048429992c4a9335264962448191d21f6c43081930b4e1202ac2cb7f1986023c10784832b0a217c36888ccabbb1f5c3ee908f0e6e1b5418f54db8ab2536aaedc35529295766107820d15814eb684793acabaf1c4c2eb86f2abab083c1068ac6aba742041ba55cb8dda1ba4ae555d186f60ddc16e8276ab9f3e1c1208e08ab9b1bfc3808c94ab9708d431e550383ae540aae4c6ef06e92a6e2ab8a9aa9d349cc46386cf29d1571e38d82012a1157161038b08a617565498555c3811e120a9b9d3730645570618883b506e956fe298850aab7356e42ab855914dd56f609092c4ab77157c51755b9984a157c54c4aa3ab7230bc2af8aa2ab73155c2ac8a78ab6f0bb482a55b58d46198c8649312ab671bd4188870d0de556c61a894948f2b1e5438c53ab86220df2822c687208a4eaaad7c68f11714e069d588a3a702228a55dc20f041a2aeaad6d065275540a64129028ab571a3499f55a98dfe49caad3c6a30e061d4aad2c5231905568e36f86e10c6552ae28b8e368ee3081c579427b8e8e52ac13d84bd0ee14d869b08500ab430834564559f876e4c0aacec5790ea5566e2ad88ccab3306041de854d0dd21dbaa83c3770e360e34a8388d0a15b0e348565597aa56314aacad3710645564e2bc9102ab230e0c2b2817f0922069aac7c713069556362a486f2ab171c6c469889d261555ee1c1817f2af556268409494ab0f1c243b5558589064e8c2f655658dfe5592056c04f015952a6293927287f7159c1c194a887f30fe41fd5433a8661cdaac1c37f25a55606291852718f52d063438b408cc717243518662aaff4a2c1c1957d82fe069aabdc54d18631b8c3a64b6f86fe0c441d1837696872dbc347868d16852dbe5b7869118612d063458689168155e604794b5a96a23a2abbc5272aeb04a4a8d4c0b94da302c534855714f9302e2ac855f181529b62ad85550aba29b2ab9c04f015155c6543855f182929765ec855f14b955be2928a7aa2db075c8b6556d8a4e546e9b1951aaad71bf43808a9697e71c045f94ea182524d8caa04e939d263a840c58e3aaad313bc0c1854caacf023415d55658c821c62ab1c20d15e95586411882510ea1cdc36984feaabf1a344e7555d87721c443b7555b8252531ea6384feaab3328c2908c84a7ff15e49ff92d8aa5354a4654555786224bd2aaac5792609554e1f984b908e95546396868920a9553e025845eaa9b42c41f8c3f111f55276a4e876eaa97148c54555498e0a440aaa3c72d0b8e1a1caa2d0650bd1550ea6289f6aa83542438d51ab826246aa8dac08b0a160fb48da526f8dfa49baa9fc38525a554f63ba94d4aa77286ca9cc9e90af2276aa5fc701297d54de169827caa6b0b74a99c1c5078554c60b69278a52f149c94b871caa5f136406e552d8dea1dec3a6552b8a4a311a936c68724d954a62908c8aaa4f04840b681a8a52f234c4389296aa4b)))) (q (q (ReplayFast.packedGroup 6 0xe0c1b4856d0d3e54b22c9c4d723410eee1dd95fd06e9136e26d84d301b909ee1b487770706583c2b6817f0b160ddcae89599295a55ec1dd802704f6422c2c980dc86d3168cac585a310c22c2c1b48555162631821b4c36916270c4466143699616168c4308c61190e138c1b48cc1070605fc2b392ad25452c2e18883bd16162c4c66185550b4621841c18b6718ce311c0bf86fd2a0d2c4e66188610b460ef41c1817f0ace0ddc1c68b130d162d345ba8b59255a4b52589c38302fe0ddc1c683bd162613842b388610b462c2c5b3872d11d254bc43a963c96cf5604a954b1fa97e3222585c8612afe168e18885a28ecf57942f445a39986168a2eac5d523a1168e2d1876716ce083c3478b1f077a32d437e95e90c8e2c2a3b3c3bd0b8e1a1c58f85a3070605fc1bb837b071a094c3b38c930dfa46cc578852315f9324ead28c5c8ecf159c64986fd0ecd324e5b68c83041e1c049b64b5ba142146a478c6fd11e1168e5be85a296931d5c93788f68ecf1c6c2f2c8d311a222c4817926d216211842ba854e8b47330c64987670dfa1d3c1c1817f0ace2c4c1bb95d106f61ba4376838d076a0edc01382532102168c44f8b490aaa530c3438b5b0af24db42f294269693227c37e94591691227e29285271691168e2b3817f0dfa0e0c107889f0aaa4db429285a30b3255345f0536da55a550244fc20f0d1e159c0bf86fd0e560e0c9b688c71172440c36c889f11ea15d42bc85e90eaa153c32086a127fe18f4648538ba7162342649ccc319254cc644f908f2bc20c723b3c17f0ece2c7a844c3b90e2222da661c17f0ecf0e0c1bb86f909ce525c58987672661324e58f83bd10c231dc2aa852719262dfc661950c99272c7c1de8c770a4e15541c1817f06f6094c2b3872d0d0e231ca62887308c21544270963c963f0da44308cc506d232dc58f8b7d82fe2dba58fc369077a56842aa8b7d19ae0e0c0bf8c9306ee2c7c1c68b85117223d43ab8b5e99270ef43788b12963f0da41de8cd716fa56842aa8737101a05fc1c1837b04a6324c6009559163d324e0bf838306f60ddc1c6836916fa0ef466b95a10aaa231c439856719b2324c5bb81a50aea048488186cd09fd324e1b483bd16fa0e0cb07817f06ee0dec12995d1004e33640fe9081071a41e42b39089076e58442349263295a15d482f84bf0cca572c35195491925574e402883c96fb1a3c3438b7cab430da463a558b90c2329aabfc36919895436107961ea8732284a1c5455857e51529fbd58b09ee4c2a95bc03d048248fa1dec3832a210da61b48861194e0da41de8cb2916f0c44ae99494877b159c0bf868706d20e0c1de8b13256e1bb4378960f06ee0decae89079071a094c8409089116e584423494ad0aea130c25f95cb16ca199465c4b65aa1a32e245bc17f07062c4c378837b2102094c1bb838d2c1e159c37686e906d21a1c06c95db27ee069c2a7808d08c249b445b880d29362db4ada8b64877b159c37a886107061dd43a683bd0d3d432610795a08eb305b40d246658cca43243ac5559841e0bb414854f3abd61a2c3438b70a6db083c9b65401826e14cc28546658b8e19929fbd17129e5201e107880705254cc699895d086d358c41b492b782fe21841c18b130de2139c27695d1003e10725bbc56702fe55fc2a74b138ace05fc1c192a90aa25854b05436990c22ddc1b495eb0d162dc21b4cb77070605fcb1893f70de20ddc1c6840910c20da45ba8b4d16b21554a00436996ee102443083690aaa318a1b4d6310a764fdc5bb838302fe1bc41bb838d06f6574401385670812422437484e110c254bc1b4930306aa11a439394ad0ca215d465f872d11724cfc47a85212ab2569c646436982fe0e0c9fb86f106f64204129960f0dd21bb42b3886101b2576c8b8854f29e611841b492b70e5a1b642e4936d040e2c4aac9c3550e4954be6338c4728031c14ac94b7790c22ddc34395ea96ef0e0c0bf963127ee1bc41bb837b05ba14ec3748567081242241c682532ba2009cb07952f26062d0c1aa84690e4e1c94a56863f0ca21cec2ba8499011a50045bb963f8aaa2d425bbd5ad16fe2ddc3819102ab5b1cb4ad65401841e5004149880d114954be0bf83832c624fdc378960f0ace576c0d384910a9d4fde0bf838324c64aa423496150b290ef63ba86f5209a15cc1c1817f077a1bc49318493034d3a6610793f71d314ede971831e877b15cc2c983832c1e57441bd8377004e0b741de93b68b27164c234854e96871344a9742b580d20ad25a0cb41168558ce1fb8434ac33015c10b50318e3640c43aa53a58e1e1db2848d02f26f5218684896312c6605fc1c1886108160c449d29618ac7b4ab427d563b86560dd2b1cc3550e4d58deb058550ac6b54ec70b56338ca64242b18c3b9091d4e961c19615274a58be0648594abf722e447a8752a1230e0c0bf90912c5e30ecafd4cd78e561cb466b55fbabf631d41c1817f0ace0c441bb838d034a048466c92d5193958be8488cb6ac5b12ec23a509182fe0e0c61d9090ac4b156c6155091870605fc2b3840b2bf621842ba962521220e34b1695ef2c5623ac63b5091870605fcb0a83790112429c8485625ac4a30ac2ad8cb9167e05fc2b383830e5623ac1c6837706124ab484b562d8a4e1554956951a90c305fc2b388610a9d58ae2ab8c12ac5307bcaff52898e02) (q (ReplayFast.packedGroup 6 0x512e020944a85ef0b1417b51638372458a2f2c5670bc950062b894008e531df4394546f870251baa1dc0e5287549560719254a9ab1dd4a6a53738ace4dcaa0cc69b2ce12f463958bd0a7131c343bd83552711434616890d0a1db01748764835836620d2926c05d2831235e0d896529097212c83488d700260014926428d8092428a145d5850e620a2c1469590ab0b22e4463883d211e56141e652d78b524b5c84d569185f60be406e45bd8eee15842de54d58e121dac17294d4ad1f1c3c35d876cad1b04a4839548384c60de21d9c52d29050ec61d983b101b95a2e29685ba8b7b162c2de53b7a76e5902b44c1d70ab216aab43ccd30d123102a7dc09b29f5446e063911aad0b59641805683810e022c2a8568182920d2a011c383010e022406580cd2442008ab3fc0f5015559f63e5879cacf718bc3795679870e493ab3bc1cd078559d63898638a97f155ca5f5673a53607140d356718ba2084c2fe551daa3a09f2668c03702f6582264accd1192959be2bc90f2acdb04dc29685bb03421514285566b866a1bcab34c2550521599e185965eaccb04dc9cb420b84164482b1ec2072c792f46397872d17a12e6e348868b1735598e14091f497b71a443458bdaacc3021c044837aacab0e34b0b557b8e7e06aa62dc3932c2d30b66168c5b0aae3052616c5550ab630b27cbd57b18ba156c6174f5581165952735c1cd06ed39962aa8afa9cb7396c7cb8e6b050a3d7272dce5b05020a247324e5b9cb60a0c7aa565f87260d82b2ec0c301a60bf29b9c17d26e5596e2ca854eacaf036cb2b565985a60b6433e559f8b9a17f402b959e9f973f2c796565781920bf2932c03124c959561f68036aca704140a0565185ba09f2b27c66104b54a8e2e692a2903f0e3440f831cac9b382c7dc82411f11592e56f8207167559261a3964782ae0d3ab22c2e10471590e17286c682eb05d40d2564187260f2ab1ed61725c644829ffc56727fd3f5e7eb8ff70ea23fea9ffc4ef02fa4ffcb18d62d0aa14ffe2b393ff0a9a11d40be9066ac2b05e42a656118d222bb29bfc25526fd583e3898f7b0de557f601e806eabd71a4414a53e5840e53e26fecdfd1bda4f947a655e985da0a3aaf2c207049d57861039120abb70d2c08c86f2ab9b031c06283c2ab433dec1a3559f8b9a1a048a585fc9ef70c4c7bd53f780ce034c9fb519180a24642aacc14902c537f6aac8dfca5474a8c33e4f7b862a00da700ce011ef609346fc4e0184860914700559985c608e2818c6fd2061516e37e945aab173e2c7068fbb1d96233c79b557f9f123dac11e8e0aa26f0e4c84d913706c555ee2aa8557182d5566123823b1be955360bc81a4aa93383c7de82411f1904ce2b884e9006e04cc285552f8aea42daa95c14b02c554368908baeaa0f02949be54ed8de20d1aa53cfd71f720f1c79a435f87260d7a6fecf7727ca37f23d9c0610f65525e2b6952ca8b3044408986f2a4df49bc7bb82451bf950a670c88e71d014ffe2b3854aa7ab0d541a3537fa2420e4c84c4979872625e42bc8972a55b4d9c89252a38d2e17349ff85fd0426015c34083ed255a022c1c486f70ace4a8c3a6878126fe159c2e686f70e164f8c37993d5006d4dfe95686970b9a1a049ff85fd00ae084c2b383ed254612f404586c501a6035c01b817d0b2a1532967c1e90ff94ab62e686970d0212f40458389255a084c10a93ff07da4b3c38986b327c64dfa967c3ed097a15b404586c501a600dc0be92cea7ff1a5c2fc92aca7ef019406883c306894dfe2b68389006e4dfc0be809b034d4e063808c22a6ff15b406e81790b1a00dc9b9c4ef0a994db638c91252b99325637f8c94a59f04bc0d252ad87120ae4159809b23314a8e25e808b0dd213bc01b80d327c61b12937c243049a37d2936c52326fd47461c485cd0d2e09ac33e8f5302fe159ca53837905ca1da40e69220a16f53b4a054f67a22e1f7a7a9c26b25c10e9e1d283a699874aa4a568c9989da11d2649c6fd20892c2e8d98af684f7083c9b9426d84f6147c13644d398de148c64b426d86220da41c1817f04da422c1bd95d106ee134c013959e84db0e0c0bf837b2ba2324c1368b0a99270da41c196150b7130f6a14831c96cf1bf45a0c701193d290e10795e88bcb05fc2a845a38512290a13dc31104f617941b4838309ce05fcae880350b45179613d831106d20e0c0bf949706ee57441bd908b1982162401393028b4715b4a4b92cf0aa1123e7a98f710cc23d9a13dc31129e6123c1b4856d070605fc13d837706f6168c1c68253011a2d045b38c3d253a234c2f2880529362dea61ecb8319aa327c107870127ed2d9ea618b6696ef1c4c31a4b67aa1a2e0a5a0cc7716a2083c37e936c90c31cac3968c728ccb191c56e448f8622123a2d1c3690ada0e0c0d3448f84f6123c5a085a318ea335c3328c99187a138c2ad88608ccb0e0c0bf837b2102094cae881fd006a0ddc1c68c7506d215b45bb85750b1211d42a884e10dd2336433286a10d46333462086350ab62d9a247c48f192533061c181772c292d6e3828b5b0ea5324e6698c7506d215b41c1817f06ee0dec12982dd1616163495494ad034a1384230812124da22cc43984fc990f082457b4b678c7e4e02589c705216d123e24783b5076e2c2e1c1960f06d205fcae8908b004e037423485892959218699f8c708b47) (ReplayFast.packedGroup 6 0x108c0ae83a1129a281c1a8853113961554abb892f27e2034c06883c3130a5a4c890864f041a27f21d0c51f286215e4a2d86a10741108e02c810b13b60bf428f80d501a216544f4815d0a0a15e4b5684228a0b147c4f4943111a621c429889cb090315549fc442380ce0194031857928b6108c7608f291bf21084753442380d201943068e151e7e3b5c756842181d204fc01e948a87431c0428f953b00d2019c2988937137a18f42e985cb0b8626fc4dc94cb23650bf628f89e92862234c43896b328622344817806700ca0e820ecc3510695042e085963513c1042e02c80d501a2165401489e901a6019c032810b024205740ec8e1714420d141a5838d0de20c4496a83c31392274c282854c83b301644f4853b2d49042e02c802913d2108429d851f14425a9429889c90aaa0bf421183510362264c0ec89930a62272427185550e0a240c28f894b09021d5c96b88f511ee23ec438887d10860f24175810b0a32127c87644819326019c1c683932c8e0c444c1442389c61c14437442180ca018c0b043a1a89a1d5a1cad0cb0461016602c806500c6058a17ec5790aaa16acb4a889280b3286c09080d501a216544f4806700ca009400c802700b204ec0c389db0af2376c70b89ef1f263b8c7a280e905fa0b34467915f1f9e3dcc10b827f0552239c73f42fd8af223c496a89c882571554ab6405981aa03442ca953913b6385c27385630a9611842a6802913d201644828e1702da27a43958121030e15640958409081e26a44fd868d090104ae70b89e91e8a274ca0a40598a4a019c27385630a9a03440328025251e06141888e1b069d00a638689e900520164292899b29c90166014882b0dd227a40958059282904ae014871113c227a406a80d100d20194b5285951d76145479f405993c2147c94789ee80531c4447e80290742385c4f486fb00b224644e48555024b138c28c969510f501664158029074223f4483853111fa0e8470b802910560bf406a80d10b2a01643898a050846019c0328ec1120e288448189e900c62724095838d072a0e5c1a2815d1e523a9c0ec812521d904ae96a8f9102420cbc0b0405991fa0e8470b8029144227a448c89c909c6155439589030df601643898a0508421834305875316b623d447c88711192225c96c810b061a16ac095878a923320ac01483a111fa14c4483c0d501a2165470b8a2113d20bf4374806900ce5aac8098f9313925aa447c88972d122416947892c91fb00a41d08e1713c10e86386802913d21c44b5242fd93d2264c70b8709132a15e44c54029905600a417e89e9131615e4388899480530bf441589e90052154c2b185670df61c6c4698829103a0e84abb89b10af21c444e543a18aea23f448c402993d20bf441586e90aea15340b6802903ae27a42ba86fb0e36234c414881d074223f62bc86e90e2224bc954890727ed0e8637489052d6a0e82014c2fd0aea27a437d871b11ba210c1e5838d0052156447e89058dd2278c1c983a091fb27a417e85790df61c6c4698829103a15d403380650e220d14483892e87432464954897280531bec4f4871b11ba210c1e688db112e16bc079805907960b0c0e084a10dd215d446987d5105223f444c879b0a9a05b42a580d500c600a43d7847708ea0e84493819529b6010423f806f19ce49ca1d0c6570e221ba42ba86fb13d21c6c46e884307960f3416181c1094203cc02c88d30faa20a447e80bf21b62074374857525520b0c0e0838d00ce01941a2897907422414890915524f123f693888fc9217155c45c42fd93d220ac06a80d10e2216544c786fb0e362374421806700ca018c17e890b07960f24173958b065e3e4470988cf1da5242e38886fb0e36236c44b9689125e234c414881d00ce01941c68345120f2534482c6df0dd24aa42b389850a9a4484af0816d040208344b1927913fa0e2434d825307ae0aca17ec6fb0e36236c44b96890e26234481786e701a6030c00c802711e2516c1c986a11ebe248448589052b4e249494182fd120d3d7e37492a912fd0bf6176820705fa085c7af49e38e22278ab53c38306ed539638989d8a51f15c4947482bad4e539441589d3136956fe33b8474905720ac4e994e49c370e3447849d381a20194031802506a2386c1d18185026e0582415d4e502da1c444e989e92d4e1bec032806310560d4470d838d0746426c47a882902c25ad4090897325aa25b2a9dc5552d2d20ae4f189cb1c36138c37d838d0e260e8c50389850e5e0c2cb5a882b11aa21f445f87170c021462a72c0d501a21c442ca86e90a9a158c2b38025003204ec032806306a2058270dc06700ca539270ac06900c638543068e1a93a71c44a9d49018ae204dcadf48fd91fa529495489008217042c08284fa933726d4204899b081e557c4e956b586160d82b59c53113d2019403189cb25b25ac60908160ad5f14c496256ad8d42516ab55c4e30aaa01a40338f9320265aa4a2988f4ad531bec3a9860d0e262812b53c70d14295a96510857913c15a8e068802527621d341c38184a0cb41949d956a18aba1402b4fc06700ca1bbc373834aad3b1cbc18587909c0f37d43068e06ad37145c42556998ab64fe2b4bc8d32d2b21c49fc569380d2019c03287132cea1bbc1a7527b870249eab38d28304d65722941c697250527be4da89c90a4227baac2c6312b31))) (q (ReplayFast.packedGroup 6 0x12128b6c55922d93bae908867e9d2b0c2c9db4e85a6d63a12727ce4f1dd6063474a5707858e1e227a5c245049a092c7a557058c7e5bdab81c3112cc15c060448087062241c2728c18d1ca15bfe1c693aaa0fb18fc1aa907cadfb1654b7dc5610aa15be631f8a192def1c3429d9638adeb022404383b927555bce0c581dcade343ec21356ef90a25052b76c0cf01961652b75c089010e0e041bc56e986fe0de2b54c70f0ba65aa2b73c30505615b96323820d2a124492b71c72d0d12157c45c54efa96e411445286cf29dd498e01984ed24c65b8676b854aadbf0e0414d82d706f6071406e56dd8e6a5a9632396a4adb715642aa8a7eadaf0e04b6182672c255b0e01b81832c11294e2ab855f14a55b061358319030641c2aecc089011647f2ae2c26b070251bcad6c2b901ee02a2a34c3730de5048e1878123063d50f699d94690cf94e8e2ac88b8a44b10ec6c650e38e6a13e26ebc4bd23d132068a088c4989f2274610cdd70db217aa60cc0ed01d636425b1d1810c692be60828142845b079411e822c95c731941068af8951701bc46bd2250f4913ceaec95c516c50c6eb6b81292d821d0c39c831b145a313cb618527041a2a2c2c98c8086375b5c37a831b0a4e327218dc1210e86147cb6b84f72d821bdc39c8c19184231ec2e08c890242147c46b816b02c60cc4b6b84f709e65b0437086df0dea08345828ae30d1a0c6ca8c95ad086e2bfc583943d160131ee8718afc98431d143a181ab0dee4b7c61095d918f530863a18739092e170260cc7450e8606ac046851f0e7230642e084970dee322428f87430e72170426386f52746320461053a38d1a12149d185ee99031d9c3468c1e98331bdc37a8c7b19021d9c347868d16ae4b7c60c56d98db20c72b6bc6f91899235eb60851f0e861ce4b6b84551b4a054c2278d3b0b82370c46b81b10b4e1f043f18e7f030e2a2ab6bc4551aa522064238880adab1bdc37c8c53041a2bc2a70d193120d518634794e08637171437f871928c2234c18d889d0bd55b4e0f282c1045537068c980729a9b147c6a88dc11a995b462cb84de9b8316742d38dc0ad9f124420e56cd88be5afcb65c49724c1497e073890708f6497ab64c7a901252aa637b86f502522aa2b63c43b19fd5b0e37b96c2ad8b1a1cad64c4f8dea1be4627812915295b0e0948a8cad832c0c37a8c9d0dee191c64456bf81f203d422f4c458e861ce426e85c095171be4545812918893b060798ec0ad7b1c4c1a756bb861609541b256b98d2e174c33e56b7841a4ab24dfc56f137d5ace2e986af0cf95ab63979054a4671be41c49232a9c3083c3b352bfa57e5382b55c26720e15aa63578632ad4b08343b3567f8d5e524ab3ec69b0bf9591e35795869efb11bca564f51898612ec9284e6b838e39aa701c70f0d5e18d26f8cf511c0637c27a8cf51048208f47b04f519ea2091c7be4dfb849208ec6fd41df8b3e077ab1ac05b01d60afc05f434d878e0b0c1a656278e8e1d240d355e7806a00b4013801f0706584a8d5c4e70622060c8d54a438dfa1a3c521558d8df2158c3a6558b831e010407180910d225102ab6c0472cfd4b2602792c8aa7756341bd55398d2e09ac1bc83750dde151c34054f5898645caa76c10f02261532a72c7450e860692721c18f0312390aa65c2cd045d52be37494ec9e0b020403f8f04a91712b4a5754758a2a235aa26c0e100d950560d980f10f714f7635e86c109861dba9afc2df04f94d0e3bc83b10edd4b5e2ae88b8a3f32fc4a7a8c9e9d0f3a1c7124e9f8d8647e43624e97825225c2747ce351d1e062c74f4e879d0e062c74b52cb8c824b2c5904641a5ae2c543208b1aa5af19143238cbca59733143218ccc93e327c44a44f91807e3e428f8c24d00e946ce01f806e902b077c3f28814a33708e419990b2a2ab00ec0485135821205ba897c6b304de19f2861c387034d404e99982749f9f07141b892389f274ccc8414f91848e01b27b9c5150a513d7e1f384a5084d3d1601d806e9e7f14b41a8816a9e5312c49524ee388c2152a76bc1c703093b4e040807f1c893b0616290c305ed1fee7148e230ff6389a75dc69525e13ab60d8913521d53a9e22785c09cff03c48f84e1b8b9619342fe4e1781f644ba70ac4b907e610d2709d269084e37e600780152285376e16c91790b69339e34586a68b5312bc25185a890fb1a4c43e4b5b895e1ab25a4c46f24c528862b0858b0a99281e633852d19551d9e50386cb0ecd281eaf38718940b04a42ae951a93fb015c8d7821e93f708d410b49ef8e7617f24f1c5251691274e37f86a30ea5272e9a1909a9113160c0b787cb111126fe34a92d293731a84460499b875a0f624cac4730a95264e412912093170d441ec49858abe54624bcc0571ea91c8624592ca8a6b1dec29a872092e7148cb4b929c92c70194b048115006d253630686051fc5252e58e89378d122ba2497c05b21c9249e01e8107031203a40b7967d00dd249619383332c6524860df85112ca5246607e8063039a466a483c4a507ce1092482c107035e05ba481c27904ea07f433d48fd8b3a06d4a5d48f9836e0502449c67722e121f62e6867c90f70d449ee486f8ac651d2415c53b20b11e2e09093f08a0b41cc211d35f25b10e861c6962685fb03ac036410b8e024dd202cc02900b2042c4ed82fd0a3e27a4a1888d3103a) (q (ReplayFast.packedGroup 6 0x5c7c1c282b90e8e06ac0fb8f4b87a238aa0fbc1f51c4e02040fb81e3006238b41ba9719059206143d88f4b1c3d5c7e0fa81ed1c2e0ac2a55d05f2955246625589191c6d5c76076806cae3703cc26757198366388245dc7af1c4a03cc4298863117643ec44784ad00c2133c0db85ff26764cb471382e1265e38b4b8bc1bd2e2b387417ac3311c5506de25688cb22ee10ac17a8e310af606dc71b5713865638aab88d1cf1c3d5c3e1f3970d887a38bab85c05f0f72450c42d801508cd50ae040942aa8bf045498a4789845e1e2486e800328bd52d67948e30a847090c1208e391b9e1ebc22d8e328f5f183425680f323fe373c715815f1c6a3884907886721f6109c21583e705ea143c71887af1c6d4c1671a924382be38aa8ffc0f3059e0904a454f29890e3ca283bc0ef036a09e248cc4a5093e38c4719808b123123ae4758e27154a1fd441c86a70cc241d62a38e3091d712fc0e680631a060b7498183710a8a38840d88e1d248e14fc1a09661202502be057860504862a943fa883911d619848d48e3091d71814121810b058247fc25684a3095e38bc7198e3720ea07a471382dd1232373c475822ea0eb181412182c1045623ac2218dce84f3181412182c120ee020403f800d1c4e387c83a822b06e20b7413f87f504f220e432b86a6a0ef0b0402f91432246508c88281e303d2223c711827f1c4e1a9c83b92eb2106195c1b695d0a35346a491dce1f035e3882918c4eb164146a62a391879c6e44560da8e20a0af000c006923099cf020c24e918691d743743cd91f0915f01d46e748ab8fe638723d7c1af0a8e387a0dbc5471c3e06e40db82f79c5a0cf470e42f587ce38c400783e503a638e416280f3093e01843dc91230f5e21b441c880308ee133c17a86a70bfe183471282f71c6e150c91d8e2325de192699d8e2685ef43dc71042f58aae0f9c68286892969074e16280f3093e0184b8581d305ee090c7158e250656388471681b305ea4bb41f2800f07ce1ee482b87af1c6220e42cf8477248638dc32b962c85eb5c2c0e982f71c5638841218e25065638b40d980f3058a0bd413f849f00c2213c87d888f21fe490c04086572102389a0e9c1d3048638ac712832b1c420f1c71641d3ae16180c16280f3093e018468282f303a6109c42790fb115a223c43386490c96490c3558ce7222a133c2ab95af11c623d445792c321fe0e5c2bf90b083a70b14079970b05e6180c24f8061001e074c215884f21f622b4447886721fe192c3558ce7222a133c1cb857f0aae23aa0e9c00f058a03ccb8582f30c06127c03081d310ce22ec87f9115099e1aac67385570af61c141cb910283a70054004800f058a03ccb8582f304fe180c24f80611a0a443c88988ab00da08ac324864b1b9e38942ef868f009646a471182811c4e420432b92431072214c3dc8863222a133c2ab81d30af61494982570b8c060b14079849f1026203c40c90fb10a621b4976842b24861aac88a84cf07ca0f9c2bc865708ee38c4b168e36adf30fbc01b56d582a638aa40ad1c5078e06cc40a56cf8552464230ac61b0c2959861c4809b03555856285928f25a15526347868d168d51ee07481daa87f159cb0a4e939ace34cc6b08e931a454e0e67c8ae30b4e31ea9a3c4c1268d4dae37b91aca68f56143188035086949b60d885150289483e24f947aa35f0414876516f810259827a5d0e904b13bc66e68db50c1a35fa749c51506353a3e8b788ca9d1b015c20e4e8b81c24d1a72bc04d027537ce02886f70df237ca729c055027537ce1f696ce9be31bdc37c801f235d2a2e0768a8a9bdb0c6c571c6f70dea2b8cb6a8523195208345874ae38dee1bd437c85210a4a2b8a6f5c511063536de26084349b03360430286071b6d36066c086031ae937a689884cc95b74cec99c82b8943f051c9268a0f8026109211fc23f1ede3e3411e8e0e847f283c122823f1bd9283e7a6824b1be927c6937954893a3596c06e499d823606124afcdf1133a3d2c4af8df1133a3d2c6f549b395762b6a4cecdf10492092c11f8df292bf090c6f4465b8d220a4a181d43f02dd087e2ae855f181d042eb7c80cd0182022c042802b0036022401680870cb604849ae813b2c4e159c0d390c30aa21cfc1c183890dda1a041818ef1021651242c9892b0816087c4af844b1cb5042e04580890d0225f4b7c810b133a25c42918976933b0c2c84b89c70a46156c4ce410badf22744b7c810b1d1a53a42ad89b293a325c44b5855b2a3526de380926c92fb1cbc396897c925724ac291852713a124ae4d98525136d245e271852309f5196e9ae8085010e068432d89f1122e271c7458085010e068406780cd141e24ac094872d1ca6395c2ae8a1e8cb74d7404280870342033c06695d9141e24ac4e3872d1ca6395c094855d0cb6287e3308e930d863a244f6938313bd269e0458089010e0de41be874b0de2154248bd35d13e23a2cb7c808b010e483c9b587470d2a1a84357854f134e287c2ba872b281623d445c855f0ab6245a4f8c9f12df1392e7258e8e9d1b25ac085899c9caf022c04280871cae3a34779818f1c913a360458085010e395c7464e8b8d0a483c745565b819e032c04580872cb55c2604280890e761cfc15c5661859243b29e4c37f2cc14ede34b920ea0a31a74828536b811602249e452118dd61bbc3194485811e) (ReplayFast.packedGroup 6 0x3874b6a8428924b249421454ab8f8e214421549259c4238ac0af8e35087a113c71787b7aebe38ca214c0d71b9e10a49968e232e623874715832b124910a62148e391b9e016c0d685ff0c3e189471d8e2f095a52ac70e81c90386072c7168e1f1c6e3884168875100fe03a43db54ab885238e430f8e3b0c4a38bc25694ab1c6e0734492c9251c4152ae71785170bfe06b40a287c710a243ba214ce2b06620cac214407381ae08e430f95851c5e01cca55576b83960734214ce1d01a23882039ce390296387403985171c6e0734710924301a101ce06b814b1c3a08e42ff81ad028a1f1c83488510f42490c6e78073001210a2a55c0d70472561471785ff035a38d40a58e1d0a2a05143e3906910a21e84214842b0012127c0398e3327b3113c6e7520b9c72482c71452fd895a128c717843f1c6543be28b842a924b034471c8dcf01d238b406c8d030f66388c1238e291c56482c71d90ef1c5e1894492520b81b2031406b861f243a0c14360933b070a482a877c1ad05a212b487785171c6e071c70f9301238b01fc87650efa49a43bc04087fb801e389c21685ff26751ece0688e390c5707b497e40d19b9e03440658d030c5638ec3fd87b30496388c71581ed26720ccc19386290de613bc97c47b39b9e03a40d687b31c4600fc8b3806d1c3e1e6c0e387bf1c6e051428b85112e9a38ba3d9c62b1c76373c0748e2d2ed638bc3d980751c6e1e6c0e387bf2e211fee3158e3b1b9e03a471681ad01b2035c71482c3078e093486290f50e9e20dc40b839b238a0d6413f90490d8a1b0c71386310cae0d6c71787fb1c3e1ecc0e38e368c57373c0748e2d035a4f64a558e1f038e38dc3a8862b218a38a2868cf911c4518ae6e780e92956387c0e38e371c5a03440658d0321a2092c7118e2b03da1ecc99c8333064e38bc31586f3023a4be2868ce2d1c6e03a40d690f5106e4342862c0e9078e0934862839eaed7035c318932c8f6703a40d680c501ae145c25587b305860b247148e272e8f0a5c18054aba7b2373cba38e2f095a52aaba3d3d91b9e52ac25184371c6552ae084807f035a1e329eccdcf01620b2c16882c51c4e38b471481c9038a387470f91db1c4600fc1259166a3b70edc98740af80d2042c06e930305c20b5c7138e251c5202040f491db01d602bc9ec457f859e091424d84bf096612e43558e371c6638c40768ce70afe133a6e0c6031b8210aa40cc1f51c4e07b4711802d004e5d1c3188819295638baba3c1f51c4e07b47118035005a009c6db8e2f0a2e145471b8e3520be0734ba385b302015da60fa8e2703da388c01a802d004e0b2c71d976920be38dc28b8e2f0c6236dabb4c2cb1c760afc71488192e8d5d9e08597632ecb5c4c716576385860b447148e3b01fe12dc8c05761837a2b5abafc0f124da483c43687c6aebb03ec16a91b9a37238aabadd3392e62388abacc4491c715d5e1f38426aeab002c87551db8216181c3028e2f23b638eaba9c3c703c15ca61ad8172a3db06f402e800d21fe051c889801104610036005800d23d9439e0d89752903302043188e2f00c2187c71c80df0192031406380c121ce373c07e973d1c663884714849f057e0a04124910505e620644369728a1cf187c71c80df007e092c036879b0f46439c40b8e292e9f0afc14082f2a1cf03fc71990e7093e128c71786311c75439e71080ff1c66037c3df88470bfe0204ba78e2f1196004c87380b9059238b419e90eb1c39439e02d90e711325d4e70e81b32ea30cf4716574f9c4203fc719803f2e3a1e9443694bd2e9b10e471a574ba19a01b2ba3c0ff1c665d2c06f80fb1b9e5d1c71280c72e9e38bcba68238ae9f388407d8dcf0362020402d80ff1c66037c4258517236638dc3cd910f11322b5c1658e2d23ee38eaba6c035019210d2ba5c49d093e5d267188e151c5d5d1e163915eae8b037c71980fd0882373c8f88e38ae8707343b486772df95d062a28d0326761c4c19b862b0de55cfe2ff86c4ae7b018c07d80dcae73388403b805b00d6037c0b5833106a20cb47128e2d059a06cc44c915f0102388cb99ce272b430a5c17f54cb86b246360c3818495b306cc161889895af020416490fe80ef01dc56c815582ae38aa03bc15500ed246616082c71c52463471345b3896e1da42d9859480ef01dc7198ad71c5a110c71784ad12320b9471d407782a6019424f849d094638bc7188e3b01160fcc70a97330e2618c403b95a095b3126c6818dcf02d60cc419a8329065a38947168ad915ae09147198e39093e128c7178e3b0c3a58ca56ccdcf0166126c681816b066a0ca41968e2d15ae38cc24f8e2f00ea58cc3cd85ff29952b5e710814b00ca38d4b9c80c1018e03fc07e8e291b9e05ac1e3833106a20d54712824115be2b5c292903715b15ce60a580652daa373c0b583311c4a5ce4b9dc4371c5d532e86e94caae7302cc05e849b094a12b47188e3b0116037416f82d91c4e38a40f482412e6f08a4b9ad0cd00e95cce04584a1094638dc71d807920bd5cc611e972f9c560cc471252f987de4be2b7cc0671a063e440368e23007207b4b7c572d86623872b95c1bd0f1d5ca60d88e1d241e5c92b93c86321ed5c960aa8e34ae47109c3038e38ae4338a412380f3058a4cec17982811c4d06de0db84ceae3f00fcb8e41f783ea07b41588e33093e018413f8e2101e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6c18a87692ed61abc71b81191b6e3874b4d8e2e816b009471289191c660b1c71382c11c520b3471682cf1c7602c415e81030062004468184c31c6e5db405a83c304fa0c5471083c507a219d42cf95db06823ab470e40b5859e38ec25e8e31098238bc1f384c31c6e00941638e27058238a41668e2d017a02dc05a81030066007401583592c0a0dc41b38e1f29721f343e890fb10b6119c32b947d1c4607943c3803f1b9e1154b91576d859e38ec2618e37004a246471982c71c4e0b3471680bd01720af408180310e9e1ad413e835906e2387ca5c87d1112216142cf8e2092330b3c71d8011096e2462bb5c7650cea1bca41cc1c1065a38b2068c035086a38546db84bf1c6238ec04188391c4a10ec0fa8e27059607b47118e370f6638e421e8dcf049600fc06882f7837e070417b4839810612fc71b87b300be0b3c71087f5836a454a2bfc605059e091411587f510da20e42bf575f8d42175c3898235087618d2ae5c655259638e28c6c3132b96575a868c4a3095a12a47198e2f1c62022c46f50c585b2037418284c326b10e7e3a78e210362037c0608e2905c6004403581011c560cac7169763078e43141cf8e391066187c887932d21a1451e0d88103000a4c048c69146a68f06f4887805d0f662b5c713879b108e002c0098899059a0b0c7128e292eba373c99d85ff0c62232c7174649837a01743d9975b2ebe1e6c88788470f7e43ac00580132eaa38ec9a38e2f093e232c56b85ff0c915d7e3d9806eaeb706f402e87b300060024002803f21d6388c3e387c1267221442ff88cb1c5e18c471d975589460b4487f573180be389c040879b11325c66b8c8e2cae23090417e564f8982004416c973d02165d6288fc2d9223d52d6074806ea643107c350844d0c6d4c6633094b49d1f44543d984ad00c20b2c04080bf11321ee4834879b10a24c64747860d1c4a4ce4711803f00da5d6c70e8517141f283ca274e8f81020b2c25680610f661ee442888990f363a3a98cc0610f661ee442888990f3617fc747520b8596593a8f6c5ff23da389416a830506020e1456d869b0caa0d4c71551ed8bfe127c3d980610022183471d84c305b21b042da91f70cae1d3c716892523120374713808703d21ff470f4925859a019470e81bd27da0f141cf883321b61f04baa80be8b0f02041409104844f4934212407380220af4162973d1c5100464928e330f66161c71780731c4a00442508e37044e373c90588f9848a1ede21d8e38844f161c7179319124a38cc00884a11c6e073471681cb1c3a38840e393010f66169c9908eac8023249471981ad1c42004471681c9038a073470e93011c6e1edc71a8511028243943e34011924a38cc3d9822711f2373c8f68e2100e6389402f81ad059a02fc3f280111c3a072c71b859f03c24c8606280d7078a0f1c1828e28802301cc712805f124a38cc3d991ed035a0b3487f91130462004487651ed924a38cc3d985871c5e01cc712807f016a387c0e181c5038e38747168e3723da144498cc4471c6923e671089251c661ecc0398e2511f238e4122920b1c6e01d43d290e590da43da47cc587103310ec71747b381e23882113c5871c5e089c21e8dce844f23e40398e25059a089c71688190f6523e62c38e2f00e638943db8e35087638e412288f9000643923dbc587087238ba2c3c9251c6601cc712849f0f6e38740e481cb1c5a38dc71082cd01e24c646e785870a1e38d4b88860726415c463c182452643114471c51c580de0024213458780e638943db8e1d039238b416681ad0386387c03f89251c66388407881cb1c6e017c24f80bf111a43fc87d859f01b2035c8e28586a6332494719849f0f6e38740e18e1f00fe06b40398e2500be388407881c91c5a0b3405f888d21fe43ec0e58e3701b2035c2298e350a1e4c648e2c42b26421d3c2ff86c51c751ede4928e33093e01cc71281ad1c4203c43db85171c6e07340e38e2d1c3e4c0416691c48f6f24947198e21093e03c44258dcf260a388449287b6a7b35b546e74925a7b2249498dc44d1c71249649291eb81d23882492d1eb00e6389412281ad086e38bc3038e13059a38b440c892491f301cc7128245241638dc03a879b221e1efc98d8e2d0392071470e8e1f0a224c0447c50e580e6389402f81ad21ca01fc70f81c311555226999827ca78f174c33b8634a3d701cc71282450166482c71b84ab1c5e47ac921c79b00e9482e0398e25035a072c0e68e1d282238b28f5d0dd017a01cc71291eb0bfe08ba8f5c0b300e638940d6920b1c5a47ac71b81cb28223872905c1cd1c6e47ae2538e151c61476e0778e20924b06b40e481c5039a387498091eb1c6d1ece0e481c52e223872039c2f50f6601ca214c625047101ce70e8429035a373c71080e900e64f1c0a28819a0d21e8403a47b3a4862492068c4a1125d01ce6e7842901d21ecc71d807303da07d47118e27007e01b43cd87a30f7e205c40c8e2d01a252249054819835a071440c930102811ece6e780e9035a4bf4b988003000a00fc8768e23058a0b2c3d98e2923b6389ab98c42901d206b4b98806d00164562b98c05b085206b4074916721ca387c16881c51c594f1e6e7842901ae38d428885151c6e38bc0e3976b1c3e388471c80e9278e459c01f8e22924b3884214816506560d44716975d1c520f1c56e4429924a) (q (ReplayFast.packedGroup 6 0x38c45ad8df98cee4d7a216d1db015e38740df81731c5e145c05a860d284610b25adc88d1c3e05cc71780af1c3a040c1ac83711c5a513c8ae839a91f319dc0c1827c885b49a46fc842c91db47dc71b48bd82e638bc0578e1d02060094015801101be1ecc06e8e33096a12c471b88ed1c6122360b680af062a1f3e277811e8f8b040c05a90ec834712cc719417382e612fc71b80af1c3a126c0df84b31c661ecc08180b5097238c404190ec82e71f3c83487a1087a373c3e28e2502e638a48ed91f10f6d05ce018801102e60b540d147c5887a373c3e790690f421f1486580b5111a22f471480b302e522f605a88f9045308a4036488d84825c44114c00704511f3e0578e1d0f9e21660d88e208f9f02bc70e810321d51b1e4a3892e84ef09143c44173815e387402e80b5020600cc13b82d905aa0b5c1698e3b1c4a38b471381bd010205cc87f87b31c66110471c86052776432c3e2923c8c43434c9dd4277815e387405a8103004a00ac00880dd2e7a037c6e78e21036243ac876906900061e8403741a3a1a238ec318823882e7444c8ef93ba815f09dc0578e3b05b238a41718e2502e60b9471691db016a38ac0a98dcf00ea068c710417384824f62057c6c704ee045470f807f0232045c05a8d03015e38a416982d51c4e38940b987ed0f9e17fc55296d51b9e091471c88590c4238ba42cce2500be12b43d887b3264238ca3e7c17304ee02bc71482d51c4a017c08a8e1f0d8e01fc05a906b0f625b543b1d1eb1b9d05ce08a8e1f04ee02bc71482d71c5a0b4c713835b0d8e040c3e58172815f5cbc05782412846090c6e797591c5d02be05784a3095a5cec71940af80be476c3638277022a387c03f8119022e02d40199123102e432c0578e2d217a3882057c0db018e0b7471381e92daa4f2c6e780af1c5d1b1e08a923a815f004468180af1c72188421a427784ee1ab6716832d1c5519ce122807484ef0bd4712805f022a387c03f8117016a040c018838d03721ab440087630f9e09dc24d84c1098612f43dc8e2f1c6e38c442d94b907ce0d6c446846684ef1d8c3e786ad1002045470f81b9071a0bd4712807f0232045c05a802b0062004468186730bfe189c30a8e2f1c721fc442c8e2704ee1b1c32b86771c6e38c4255970a90b306e408197288fe3004412182451c525cf46e746c784ee19dc35796fc8ce71d8c3e786ad1002045470f81b9071a0bd47128119022e040c01980310ce61b1c71887f104ee5ca471346c780661ab46db8e2f1002045470f807f016a06e417a8e2500be045c08c86730f72216c3b190db071a00c41f3885904ee1b1c713874f22c5216632b84668fe3017c32b8677259e389a339c6731c6e12ac6db8e2e8ce7340c6db8e2f0ce6129471847638d5a200408a8e1f03720bd4712805f00fe046408b80b51a0602fc3b1849f093a38bc71886271c291d8e08b81190d5a1e8408a8e1f037201fc05a82f51c4a017c40080bf00560094008849b01ba216471b87f1071a00c46818e33233a03f47148dcf04825d1471784a51c6219cc2ff8aa51c4e19dc13b46738d821b1433987630de5216625084ab1c6638bc07f97451c512006012802b0022037c3d980dd096e38ca356c1151c3e06e41c682f51c4a045c05a8103004a00ac01880111c761ab406f87b301ba38cc25984b5096238bc71b8e310c1a1d4440088bd10b22d6c479888d8cae09dc71348018f6638cc25a8e3701661f3c446816f0b0a075471046ad9c761ab408a8e1f00fe02d40dc82f51c4a017c8359123111e4a6c71b88010c1a18143db8e2e90031d4405a8b5b0cae200294dd06b006648047178e2b05ea3894306805f022a387c03f80b5037243fc88790fb02a647146e7506b895a12a4ba446ad9c760bd4712805f022a009401580110bfe41ac373870f10021ab424d84af094638dc71990370b291ab632b85ff1c76387c0dc838d00fe02d4019801d004a00c489180bf111e1f3c3f286ad0ea238dc94d84bb1ea21a0c3a486972c1209d294dc1b9020600442ca859702e638841c981e09003045470f81b9071a0bd47128117016a00c413b8e2703d20d6c400825904be38ac13f866102a638c46e7929b285608f49328e22a0d738ec08a8e1f03720e3417a8e2500be01fc08c8117016a040c0188d030de6174c13b8e2703d20d6c400825f0cc238c494d906b017d4a6e01980250056004424d84a308ea2d0c719480182062004835c7cf02e509de13e93d104ed02d68358e3b016a340c18a929b25e313bc1b3529b816a0af40188238a0d70b447169713016924660a0906b120d02de18a8115067a02da3c3c8ed1c390d9e314967a816f4f44840837c816b0af4019801d004a00ac0088e25059e0b3416082c71c7638b47148e27123238cc05a80dd2e7a38846e780b72c0a0dc41b3878728fa388c97886c30d8200fc11e8e370eca167c27785ff017a02c468186f30c4e38bc92d919f1c6211dc9d447879c4a0b1c71382cd1c5a02dc1b880b5059e38ec3c38e3709de5d0a3c3ce25058e389c1678e3b0cee38c432b82cd1c5a02dc1b88e1f06b20b04714801100560af405a973d1b9e388405e810329721f343e8910f10b6119c00494b4816f38941608e29002200ac15e80b52e7a373c1668e2d004a388406e89191c660b1c71382cf1c7602f405880330062340c13e908305f6) (ReplayFast.packedGroup 6 0x109c0da859f109a1f940f041f7845638bc0398e3b08aa38e40858e2100c60044171933b2b324cb48738e271c46204c06e84b703ee38840398e3b096e38cc2618e370b3e1ecc24d8081045638bc03084cf22a621a415f87e51c5207841e29656902702041158e2f00c2115471c80df01f603f47148e33057e0a04124849f22091fbe024914a845701e40398e3b2c9e38a426084551c72042c71080630022037415e82e305be0b947128e271c5a090c0f487ef0bfe08ac400d113102642f23f7ce2100e638ec1728e2d03660b7c71380812c9e38a422a8e3905c63894121805f057a476c2218e33217a203c44c849d1c620fcc6db407388aa38e403986032e1901ce03987b9889e38ca3c6ce291c461886169974687c30b1487f4279860209fc9054073a60a0f8450182791c5e115471c87b3095a01840858e21241e219c43690fb084e10ac1f3850f1c6238dc8d484bb00e61ee21f0c2791c5e1a8422a863708aa1e3213cc279086609e42598e331c4212fc71b859f195e111c2dc427988aa38e40858063001a09e41f08e29048609247128e23009207b48ca43e188aa38e408580731c42018c00880fb23125cf48c08e2705ae389404081e91c5a017c0d984431c6608c43d991132ea909e622a8e390216004413c8e2507c238a407d918087c309e47128e212e2638b40d983c7088638cc2518e33128e250c760427988aa38e408580731c4209e471b81b507c238b43f78e2923b6188485e47ef84f238dc71081b5095e115471c810b00e6018c00880fb2312389ca1587b30fdd0f8625784551c72042c710801120ee38a416b973c84f3115471c810b00e6388413c80bb036606bc71688eb1c3d09e622a8e39021601cc71083e11c52476c31090bd1c5a09e425187ef888638ca310c05f08aa38e40858063001a204c407911324ce08ac9e68e3103c6388c1f98049006d0f8622a8e39021601cc031801101f64624b9e8e2705ae38b455287ed10aa0f8431087ef100118861e28aa50fda43a40f483930c410f861f088019c3e151c71884a92e1e40ca3fdc2c1093e181cb8d886721f6444c9014227893e06c428a8227001e287a3e2c4bd05b25cf23d7ce210b4e5c92113c1b10a2a089a324ce21093e130c71b859f2e3508a67178e25058201843d9849b0f5e38ec25e84c31c6238dc04183e7222a384c891889921fe181c865879b21f638e4212850f1c6a08a422e8dce8b0f38ec2618e3700c21ecc24d81ed03ea388c71382bf222a161a244ce2923b6130425c8e3b1c6208e40f681f51c46389c124930888530e6c71b84a10f664ce4711803f01a238e4125806d0f4a21b4267859b2e9903460688428873712fc8f1435b802212248c04343a1ce38a48ed800d00225c4c71683c706b60d0c715833106660c9c70e96f9228e45621adce2d1c4e021c70f93ab06b624ca1a1d0e723b600341ac8311073620cc41b910f21ea5be41a18e1c891303fc1ebce33073f38ac19fc331065638743248e2c82e709048ed910f00e9051e70e81bd115502ce171861f276902be0da931e805703fc88f40259c42373c01580251c5201a471784a51c6202cc05e80671c4a38ac06980c30936340c8af8e230602478415583d70b62122426f402b815e004401582d9233902be045810b1c6238e425284411c5d00960338024805738846e78e29005602cc05d849b002203744678e25015e38b41e3839f028e165c75681e1000a1f8c88794b4828f126c0088594815f126c00887690b2a04f4a21402b85c600964678e24801b05cc717888d1c3e003425584a520ea38da006c0251c4a003471b81731c5e02bc8ed81471c520b641698e3b1c4e18349dd9413005502be0578e1d10b20cfa310d13d04fe0bfa19fc00d1c6e223470f833f015e1f1470e442d810202d686393ba804b003471b802505b6389c1718e3b010202d416a8e2923b602bc70e805d05c238b40de87b910b600ae4468e1f02e638bc2a388f31c610096216800d1c6e051c0578e1d016a040c3108dcf1c4206c40128e3b11f243b2012c88d1c3e04740b98e2f00660074012802b0062340c11c960f0c321e3671c975d03a638a2310c0af1c3a003471b8147016a040c310878d037a5d92310c00d1c6e223419f8e1e885b003471b8147111a387c0578e1d016a040c012802b002238cc25a8e2101ba06c407e8dcf0a8e38c4041878c867f020c83a4147804a00ac00880df0f66037425a8e32801b0034712842d05c202bc70e81bf02e638bc28b888d1c3e047408d80b50206340c31081470102020c7138e3106e2536433c833f0de518860188620885b00347128031085a476c71482d50c4322f42ff8238885b38b421681731c5e040c0578e1d289e1f040068e25037e145c4468e1f0236017405a814715ae389c16d88f91c760d24388875113c910b60b98e2f020602bc70e944f0f8e21443e0800d1c4a06fc28b805d016a10b40a38ad70ff510b64468e1f023a340c8ed8e2905aa466c2ff88bc801b10b471481731c5e200471d860d0c4202bc70e81bf0a2e02d408188bd001a051a310c1731c5e02bc70e810305a6389c310944e900310b471480af1c3a06fc0b98e2f0a2e02d408182d91002051c47cc88d1c3e00c404080831c4e23e4718442d815e38740df81731c5e145c05a810323b638842168e3b028e00c404080831c4e))) (q (ReplayFast.packedGroup 6 0x2d4251849d1c7638c416c808b01b902d611681e51c4e0b1c040800f1b9e084471987b31c52068c02d80b4845b38ac71492152e3108ae0f28e2703d20b1c0078dcf1c56084471987b31c5202cc02d80db093612fc25c84c11c6e38c471d822b107206fc70e422b8102448c401827883cb003c6e781e5047a1e320f2c2111c661ecc71480b300d2068c0088e2b045a4624115849b097e12e42608e231c6e38c471d81e501064f3416790cb06b6450a116ce2b042238cc3d98e29016601a40d1804b1c72003c6e7805b0022389c04082c7154a444c865833b045a037424d84bf224638dc1adc839277e3872116ce27011624fc1168e308677389c04087b3001e373c02d82d905ae38ec71697192ea908b630b861d0d0638ec33089408457188471442119c52012c71c84410167012c98d822d1c5e068c0088e33042238c40598e27011246248c08e250676019470e800f1b9e216488082cd045502ce71781a3001e373c71982111c6245dc42790cb01664eec71240b39c5e068c0078dcf1c660844718917710922154116804b1c72004405988f31c7508467178e33093e003c6e787b3045a016c008808b23023894108833b1c4e0c148cc82d71c7638b4b8c8ad7222623ba19dc01127da4622108c22d0022022c8c08e251c5e127c3d981a3001e373c02d82111c760b6406e80270676389c33b889304fa1d3c1d489251c590cee24f800f1b9e1ecc02d8e2b07a238b4b8c82b595ae444c9dd4211893e003c6e787b30346016c1678211047a388c71583d11c4238b40d986211c4e5cc456b90fb238908b606d91b884573d2c7164211801e373c3d9948a83ef003c1cf8dce834707dc8cc8e3b0346389430682111c5d07de0d18e25009638e40fb921d1c76183440c41f7809638e40fb88188423012c3db41f78096068c712931b1c661ecc13f85ff1c72003c6e7860d093e47b471d8e3703ee572c1088e2724b20a5c7188e23047a00fc036879b108e241c287853b1c69084671b87b3001e373c02d8081058e07a47a58e2d2a7a070435e91230cae463a0fbce3304fe012c71c800f1b9e177c0fb85f91c4507de11e81e5007e5c7410887e90f45068e2ff804b1c720b5499c933b034638cc9178301070a0ae434d95cb08ae42920d1c5ff009638e499d8e27002207dc71d82d5276a068c717800f1b9e3a3c8f68e3683ef0b549da80cf00ce48748628305070a2b6c34b86bc8097003c6e7810b009617fc115822d1c4a0d6c99c81f71c4600fc0d18e2f0c0638ec03684bd09861e6c7188e37108e241c71585172e59068e16a800f1b9e10a40d1422d8096042c00886050c0e38ec71782d9056901ce116803f2e95012e715804b00e6034c8a64073801e373c0338e25048a01948f58e2d059a051a025c10b001e373c0068d0300e609141258e251c4638ac0f68333009501ce0398e3b001e373c00884cd1c4a0cec8c48e270ec615feb9a8aa4899b1334039810b0c7e00448c0849b086638bc908857f1c6612c425a97671c6238dc0078dcf01060bdc8f590fc8aff042c0068d030f6615fc71181ed0e264be2266c10b001e373c00884cd1c4a0d6c16a93391c4607dc2bf8e2f11be10a4719462fa16608e22bfc00f1b9e00fc24d925b00da38c43cd84bb108e38dc8779714899b01cc71d800f00220cec8c48e270ec62a9486e879b001e22ba19dc2cf0216003c6e7801101b6126c0fb87831c5e237c25f84b91c6638dc7188ce70afe06ec0e081e91c3e38b47138371261e079471141f7801e1d8a039c10b001e373c008802b05b238cc06e87b3098212f47178e3122ee21443d281f70456496c01f8e23267201cc712422b801e373c122824b1c4a4ce471141f78022042c0158e33001e373c25e8e31098238bc8bb88510f4a130c71b87b300e63894317806f001e373c0068d03000a00fc71181ed25f20cec3c34073801e19cc6e7400f83ee17fc0078073102638a2039c7b9001e07dc2ff822b1c5e01cc71d84551c72042c0318011093e200417180dd097a1924718886705e70f9cb78400f83ee01cc71d84551c72042c031800d1a0603ec71487c51c4a18bc00782491c4638ac0f6804b864e4be2007c7c51c4a03ec71480fd1c6608ac717849f1c42003c70e87af2e3621ac40b90bd2ea1003e3e28e2501f638a407e8e33045638bc24f80df03ee17fc0308e2100c600340d882f32e36219c435886321f6205c213842b217a003c1f38e2d113238c402597691ea90bce0fb80731c7603f471980fb1c52037c06485ff045638bc22a8e391c42004468285970b3e38dc17982c323b238b2179c1b1093e018417988471132003c21342f38362127c407886311520bcc266864b0d2252fc926842a8f8b08ac71784551c7203f4719849f01f638a406f80c9018e07dc2ff810b1c421fc416088370ff507de1158e2f08aa38e40858e2103ee389430387c5018e032406f80fb01fa1fc47148e330ff60b0424f88378f5e503c70947c5845638bc22a8e3903ee389430380731c76042c7108063002220043e28e289003389411580731c76115471c810b00c60044121880101ba12dc1148e329003115471c8243045638bc30380731c76388416f82e51c4e38b44008aa4902708ac71780731c76115471c810b1c42018c00887c580560b643e283051c66037471883c50f66127c26183e71c6e) (q (ReplayFast.packedGroup 6 0x32406380c1001e373c0258e25016a128c24e8e3b1c620fcc3f987f123de38e205ac0391c3a00540078dcf1c6603fc71088cf1c51012e0128e2f017600e470e801501be003c6e7804b1c4602d471980ff1c4238a412380d121ea0d0c980881703ea051cac28e3a828f005405a8e3301fe38a471080251c5e12bc85e8e372e8238b205ac0251c5e12842518e371c7618c41cd404b802a031c0128e2f03da00e400782390c6238ec97e8162804b00e470e800f093e12b42558e33004a38ea005c00b009601deb898e248097012c01c8e1d002a037c0078dcf1c4206c43f9404b8072387400a80df0192031c060800f1b9e016c12087f1047a38a471c8e231c4206c402588990f3601dc00290ec80ef005406f800f00de373a005c0391c3a38b40de801501be030c0078dcf001a01dc71280b50102020c0058e271c6207d44bc8e2302aa38cc07f814682ab00340408e2703ea020c7188015018625e4711800b007238740de80df001e373c0fb81479c52034687590cf1f2102d601c8e1d037a005406f800f1b9e016c44c90ff0fbe1f0405a80391c3a06f400a80df001e373c02d800d002238cc07f8e211c52473c1e388351c3e532ca3d40b5807238740de800f1b9e005406f80c30182003468181f71c5238ac19383330166388c01f8247125d02ce0f692f880ef00e470e8e2d037a005406f800f1b9e016ca08915f048a09047118e391c52012c44c90ed0f360014037404b810251e47134039ae5e012c01c8e2f002a003c03b80b5020101de0258e290582003c6e78241007238bc03b801501be1e0a025c6ad002a00e4717807701be0324063800f1b9e0bd471282cd22be388c02585ff0c1a181c71d8e392e7e17e4ae5845106aa4162025c01501be003c6e782cd22be388c71081b300b609dc71c9479056a389a01cc15500ee005406f80c9001e373c68180391c6603fc710816b1c520cc4196833506523894716963304820b040d985ff0f1100e603b801501be03240078dcf1a0600e471d804b1c5238840b5833f065a0cd41948e251c5a58cc16681b30bfe187413b8e3880e314942938be0807300e40258e288073003c6e7800d002a037c06480c30182340c0b5833506525ce4b1983f70f365d7c01b803900dd012e00784c7002a0b9c080401580e238bc0598015097e461a00ac0711c5e012c00a8e250582003c6e7824101a21e6c86e822f0bfe478a068c00f1b9e012c00a8e250482476c03a40b3828e389c04480b300e238bc034804b002a3894160800f1b9e09048ed805b0022034487f80831c6212e406e82df1c7605cc2ff905682e701c471780151c4a10ec50186051c71051e059804b002a38940078dcf0482476c87040d1801e373c025801502e63892059c0b301a238ca059c0b31c6e012c00a8e250582476c0078dcf048201dc0a38e2d00e238bc03484a3093a38ec718808b20bd0346038973a8167012c00a8e250582476c0078dcf048201dc0a38e2d00e238bc0348011094212bc2538e331c7638c417290f080e302cc05d807700e102ce00a8e25016638cc05a800f1b9e012c12082c123b61e0a05ac607263501c60598e330096005471282c1001e373c12091db1c3a01c42ff80b51c761e0c2558025804a38da05ac00f1b9e012c00a8e25058209048ed948a80e3012c00a8e250582003c6e7824123b6016c05a8e3b0c1a12b45018070816b02cc719804b002a3894160800f1b9e09048ed931b0c0e443471892590afe389a059c41f0096005471282c1001e373c12091db002247fc114849f1c761e0c2ff80b31c4e022416f80dd00ca387406888ff016903460de8e2d037e23b205ac05b22b502ce00a8e2503d2003c6e7804b002a3894160824123b65cda00ac0b305c638ec02580151c660b6c713808105c238b415e80cd23b6003c6e781d31c46034425191db001e373c05a81ed00ce003401c81a3806e100410e40d1801e373c025824d01a238e200ac0b30096003c6e781a3057a0b8c71d82db1c4e0b8471681b723b6003c6e781e5248602048ed800f1b9e016c88b884510a6226435481c103720e6471b8e1f04be151c00a94b31c6107961718e3b095a5cea0e9c03f048e01b43d188172e9d06de32b931881a3003c6e782470c56388a05ad717125d02ce0338011016638cc8788e3101a202d471741a3849a4c6a068c0b31c66019c00884b301ba042c2208e38816b02cc7198067002202d471b84b501ba042c98d40b5816638cc033931b0096003c6e780110216037425b8e3b0c060b1488a910c8167019c02582e7001e373c00880b31c72042c12680dd016a122471781d31c76130c25e8e371c620bdcb8a85171232241c00288510f4a5c7205ace39016a10cc71740b58bfe003c6e7804b23b6074c71d84bd1c6245dc42887a523e102ce025800f1b9e340c0598e2f093e02d42ff861f0c46186471d82c501a2068c1238e231c5622ec19583310d5638b41938e1d0ea21bcc0de8e372202150c71841a3a3b6003c6e7971d0072002401f88cb1c46213c2fc81ed102e465c10d40d1893e003c6e791db0f361e94423886d036d02d60598e2f00960b9c0078dcf00224cb4711803f048e5c743d188172e4208e42c393b481671894068404b801e373c714804b1c7202cc1088e33016a389416a8625085102d61088e331c5202cc03480110456) (ReplayFast.packedGroup 6 0x3e665e6868917393e465ce868d17893d5e35992509e9750649cd4f2587261cac471910322161b3cb2f4eff972e15645264ef9a05e4c4a3c4c6ef0f113bbe2ae812926913ad663b85551971377e18a939a919f3bfc7778ef91d6a233c6ef4f23956e3ab46028cd917a631d40948e94985f30bc53c88ff182d200e401929c9e432eac769c12914b1399e0948e669d83295c0948ba89d770b341648f749d5b32dca698ab69d430804a714e9fa752152a74cc1892c813a3e1c988f09cdb2a9c63195751989399e0eb8e949cbb1bac37286f1291138ee37786eb0de24ccca6c935f0c6938e623d8e8a9c6f51cc2dc4e35adc21542477c131027200da454c1af11dd1fbe38187ee8ec71d8c4544e3385824bfa493c1af124d16ce0e685b29c6312ac877422781e2089a717c0f1241d38b6382959c9c5711b49314e29870254e2713c68b2cd1389632396b69bf7091c6fd4e23810258d2710c0eb23e10076018801c9c3f0e1ca7d426d8bbe09b270ec55d251906562ac81949c27090498e4e03894a4de2407c77f101d20d63bf88349bcb13742df4de381fe487a6f0c76929e9373e04291849a0b174c7014d038bae44ba673c0e11e89334601d944c988b14dc622472189621c82449c4bd112524160c48904805f0d444cd4023805e008a497c715125d163e3bb858e992b158c94a4c3f80fa3b4a61ec0f92d950a36031828c97c30e0c6684b5b862a576a552c55d1d41007600e93fe943f15b4b3649418d163a6249fc68f2935201e3478806926703ac92e40238036008a497c6fd1929164e2b58592924b159caa649198626575a47fc55d2aed23e633d868109824a1a479c053214523be07196f291db08e415e90ec91d70a0c8aa40e581ca5092460c1c526050f3e1e783d30e9922f616f867724ed22ee374948c915f155c29392be915322a41b448ab8a66564a454c69d2099225644a9430911f478c22f488d86aa2002440c4e7120121ae1c391a690b7172c9f0917d0c65216611a81fe8bcf22742e185e684f31dfc2b6838725ba09e2425d38b0e2d20e6296928e906f15b42e0475982421d6241ac56d0b75206634e929290271bdc9fd46a7911e1a9a407c5692d15200e89696409003194461f47fb8c9a4e423f9c1292d411fc666686a319a51fbe2e486a30c211fa65f5812914cd1f16047855f20820a523dcc6810cf61ede16f86c48f67020488c43678192031c1b386c48f5f09cc0ff478dab2a4b6a3c4c34906960b8431747878aea21ba3c1c70927191d8e34a904c8eb70ea4a3546b98b4e5642356c20d0d53233439b88a1104a5b642f446738b861b2c9bd867c8c93074c3768b488c434d9c94e461d8aaa52a230dc1730c690d86292943086430e4c3ab41d986421ce40ec82e5039a1da42b38621010e130c108903723410c860ec861d05ca07343b485670c4219241c381ab024205b4043838d09861a842ba83a30a8a08443bf91f70e9a1c4c3428ebb248a1bcc1848337064a0f8ca7a80fb01fe5a4434985c10a3e186c31f938906422e0c6638bd51646082430c432191822e0459082070642206c817910b0eb60d843828bb68c374e442958219047e2c845748af716461bf42ad910283b307343b484c30b2a47dc324867300ce019430d86a90dca0762354c6490efe0b940e687690ace18841c380c32d46517434b938505ca07343b485670c4219cc2a283250c2919ce8fb806900ce1da417284c30e263a7a324c2e5039a1da42b3862102fe0f0a315c49f1095188e0d881dc8c43069c86194048c3b1da40e682e50986417c98180872442159c8614619861630f22c7c70f0b1e1ae43b546178aba53722c3c77f276115fe14b87ee899b12ac2ce850f084a220429444a7848e48fa244c0d9264d01360d3804d034910a6029804f03510f8646386d10bcd0f6e8d2964306e90f5e02680a8873f18f431c86a10c7e42ea1cdc58d287d0e6634a940886b7149c93e434d8bb6074a1a1c343069a379411e8f24869b091c11d8de286873c8c6f082411e410cfe34b826b07020ae219dc56123990cd6368904686530e240d242f78ad2170217ac6c9224d02ee05d8e6d1cba0a0473342db8e761d241ed42cf86fe0f7215ac6e90de20d2214cd5990cf909e63bf838707b902ce03380b284ef0a3c12fc809063908be188821a845b04849ba421b8706086a115c273273508a6077910484374aa42f28e6b2c1508460e6859483ef1a5c135868083cb100c01b85db04e6074e2379222836f1a74a8341738dde1b9c1a341558942070444c414781de0f82068c18f069902ee05d8f99050a3d8205dc28905063d5a05ac73d2af501de078922a807301447aa40258d7a1b1425e8680802b03dc14d9310802311ac007c69524a100362489336801700940068e252eca005407f8e33001a389400880391c3a003c6e7800b017a02e406f82d12eb638ec036879b268e455a025d31525d6159cb30400d9c5600e470e800f1b9e005406f804b1c4600fc00582cd1c5a0b0471483d1058e389c008800d05fe0a648b38e1f279e4c52025c00b059a38b41608e2907a20b1cb9940118016003c6e780111c4a0b0416682c7047a38a47168e271c4638ac1e895a08023002c00a80c1001e373c00897131c5a0b0cbb183d71c510096714800b058638b416080768017002c0128e2f017600e470e801501be)))) (q (q (ReplayFast.packedGroup 6 0x5a3a0a1c6f3016313bc05841058ada0ca2058c4ed006d01760f6806308aa02c408582372dee113cacc946725964e6c02484011ef617dc9b596450472036c99d840f054e0af406b814308a6041402e87cf02b2044cb7d91551fdd01769d584552dee114c21e87cf02b204bca2c811307b21c44b7d8f2322aa0174a53864515b9041608781048557148c5f4423788aa45ec03181ed0162042c02484011ef608dc89641a38a46149c57e414595661a2453a405d80ba3d247a18f3b1e5a3cf475c84a301065d5c07980612e5501760a284a300ba3b747688ed501065d5c03096ee80bb128c078805d0362068c7e2900d1f4a4cbc33086a6834706c402e80f103463f048028fa305e643ba0d1c05d03460aac7d441a383620174078808115ae1fd4a0a90fb10da5d5c267901d0b2e16520a2c0f120163b9c7d79017204206cc02e8081093e1e3cbab414388aa02c408581ed0092018c10e8149273504fe25694ab028904169b581ed043a05942fb8ddf27360ccc08e86f2816f2fec3328c048163113c05b80b11dc2113c0a98ff2816301240f6821d09a60b8c0f6804900c610040588089027d02c60f684d32b3217fc0a181a3087a02c405b8105093e15fc043808505923a0c76f8ec71d863adc71f975701e60104141818d288a2122164c1ed2b3217fc19e81531f421fac7978fc91f8603c416487c68fd703cc15f8feb0f8f021403d8087093e0184bab884921f6215487f8e0308f639dc0dc8e4c8aff134c0f6804900c6377c20082e32259134e0d180b708a601240f680631d564cec11c80cd043a5bdc207887d273605247728edf1dd23b0c33084d319a50aae04196ef2ead068e0d182aa854f0fb415342ab87da07b40248eab267608e406d821d054f102c43e847483470fb4024806303da3d54045936b1ef6448a0a1c0b126723aac02481ed043a100407d91b105560a9c2bf82d500c651fc1a894df067a05241ee897920ce4da2082ced902a63f8a05ec4a3099d02de0588453087a113c024936b03da018c05e8eb12046404428a8af9043a1f1c200840b10a2241c80d808b1eaa377c05b9123290221f4a588238817b114c21e81ed0092018c05e9467267608e4b229599019a036c10e8401081621f49cd84750206041480c8fc71f4e400c25180f3037a45ba082c105028643ac28a81bd2011041624f805d0f8e1f0442881a30a2a241c7d58fc9020a401a0d1c05d1fa23eb4804810581e65d8205ec0bd08a617fc0d1849f020a1f1c428842b0a2a3d1a082ceab0c5202c4229804926d607b403191cf043a1fac57c8515020a3c7a3f5c1051d21068e05e843d1e8104fe6ef912c820b1004043939b023a583a05ec0b108a610f4024936b00c606c40d180bd267617fc7558629020a04fc3e387c110a21f8c47690151cfe061c0c78e7b05421faa476c5ff0112127c7828e3108560fb428a960f0a864092082ceb31d5e127c9368515295502f6229813d016223b405e91bd02c902f6227843d08a6068c476932d0bfe03c40d8813d01620124031816506563aa4082813f0f8e214405e8f051f4e400c807849d22dd3c1624f918091db113c21e8453034603c40d8813d0162012403182bd05c60b8416a8fcd1d5202f44768105203e40547d69009094a45ba476c0f1036201742d382271f4e400c80c8081078e128c86a94208347113c21e901108a6408c28a80b11d6251d43e38851120e406c09e804900c602f60f68f55062a4dac10e81650bee0ccc27786f28163113c05881591fe502c6058810f02063ce48b381b108a610f40f6804921d61f043f180bd202a3c5c2d38e7f1152061c73d80f507ae102c10e40bd820606c4078810f062a01240f6849f22fa4cec78288ec8163018c0f6897922ce3ce4229843d089e01240d18087019a4cb42ff80b12022406c2529184816302c403d808702b2459c79c8453087a03c48768fe28163033499685ff010a021c8b38f3908a610f422780bd230a4044058827f223946168c0884d20d249b48e78f1ea30310acbab8515203d02c60588e7b201e3c5c23d818b23a6025a876c1b1093e089c87681091e3d3f367e68fc6a2fb044c979821ca2cf05340ac8ecc9f9b3f341138fd09e73056479c4eaba2ce45ea754ceab1d663ac47578ea90586089a8bdc0492359459e21e9480a2c717347abcf570f71457e3bb85baa2bb07dc25e9282a2b7013c10e51598aae56ea8abd68d18c52f5e395872f17ad45562758cb7193a148463a5153994e32242bc8cc6a29b1a3493f51478d2e176c134867ca2870e04135917aa27b15740949432a25f2d94659512d80ce00dc11c84ef25e5448e9789598a23f193ca405119897a56fa05bc08b26761c4c7bd93db29b202dc0c187cea22b0224a50436f8a224f020e2c1c506de2672886d3670e2d43f637c9218a0030dfc1ba494da00225347c64a77aae215742ad8a76a1eb11c42b085890a9d43be04082bf21fd439e3a3873b0b811fc63f88cd891c3380c4708906a1c309ac43e50dba9b6156495350d3a8ca12625a2c68f0d1a2d12868c2012241433e1c48ab6a1971c44863c58b290d431613481fe801f11bc00750bb84920c8a851c6cf27dd41de3579250a0eb1bfc3228718a0d7193ca0b5033872640ca82bcc6f0d12304a826cf6b1f7208ec7c45047849244e2820c0ef0f6540ce1e5912d2249) (q (ReplayFast.packedGroup 6 0x3f162bc852528b508b654c8fc5194e331c37e8531178a3224962852504593f167e28a989f8f5b6c553957718c53f1637c810b0c7e1904b5485d30862139c2088edc9533318c54c8fc5194d2a66b6d855d15313f1638a85271cd93f0e1c096709db30e9c76c4fc18446093a7d7c56b0b813eb6239867a9f570e247d4c0a50ae6069a7d3c2530ce53e963bf83e2906b156ca8c4279a6de09e441a4fa38d621acc06e4f7f8d624f1425c92509ef70adc830915a9eb716442dd4f558b164d627a5c35128d53d269ee876c9e870c2ca164f418e1e3ac279ecdd303224a4279dc70f0d5e1dca0bbc1771da93af692083dc9bb33b1475e82471bb13ce609092de9e5f0efc11b49e188de2782796c13725893c8e357904a93b70e244ed4f1fa3820aca78bc777143f15c450f8839026e14b42e085bb00a2125c2a2802696ef15b45bb4e418e0244a200cc0191c813c1600c9114828700640a140b1803202c2479c01911e523be00c88ee91f3006447c4ee980323d2a6efc0191bbd230600c88c084f3006413c422b803208aa2eac0190ba93b9e00c90f08073006401c4ee580324be2015c01900553b8600c96de9dbf0064b6b4edd8032583a76dc0192d85173e00c85ce93a300644e84ed98032584a76ac0192d210ec600c83b097c300645f04ed180323d521d3c019074d04ce00c813289b7006426d4ec780323dea5a1c01916853b0e00c96049d730064b044eb7803246d2758c01928e13abe00c939a9d5700648c44ea980324c0a748c01920bd3a1600c92129d0700648db4e778032467206ec01901b9392600c9036806f006401b44e9803213a26fdc3811bf538164c192829bf709ac2464c998eee162caae4b778eee17024c9c9931149286e2c58a211932153a50ac875122d284634e906e94170f2412982e72739280699f86cd24e5163e00c870f0b1e4d0a4fac69d2a7d22be2ad88af0d961b3445193b284fb09f49af82dd0ed900be06b80c5060200ba4f0c69520ed276e34e80a5057127662e986af0d05272613595c903ed270e33c837a83cb006420b81e4937b59648a449a993520dc45a449a98d2a11bc0e9867f0ba647da4cad2ab1efa1bb44ca495b898616521b5c0192bb217341b5895a93470e0c9f449958aca11bc0e98fcf0a9d0dae0e9841904e60dac0a1498f803202c44ca8036930700648e3497f8b16457a4afc58b25ed256e2b291d6928b0ebca36492d8d2e1d3245dc5d30d5e19f439d93ae90f708d45bb483f89c64a7a06ac77f07b9034e7ef8f890c1a3fea061c23b19d501a634b867c80b3018c1f484f8803301a400c887b00b101a600c83511ced019e7bf823d1c0901961c1941e80c7127c21240298d3648ca013c1a52656068200cc945004e006445d8029043a27d41aa80d30186019c03183050caa257a014c9f5131e035406980c300d20064013883f0e2200a429b83050d8a24b44a28a011436276c322907511b21fe403286a3141621f4129909312fe438410b895b040e0bb4af2860d1eb501960348065216e392428785111db524b645d8355142920fe45d8355142a27d4500883f128a41d44698871103a01940318451081e102c4e189a30ab626f4a63483f928a019c032883f13b20d3c1c68983040224b24c1c98f11760d5420789c900ce018c205948f12be26a450882e70ab65542496c019004e085c2fb883f13b222ec1aa840f13921bdc379840b1352156c27089c913c237ec43b882522420c8c4c1812102524f9c49680591c9b05fc0824dfb939201940318dfa93b322ec1aa840f1392019403183090dde27644f0820109c60c744118875081626a42ad8dfba7f213fc28f89bd8242058a41fc06700ca20fc1c6834f06121bbc4ec8201063a209446e907513792766033806312be59f4b2e49bd881e27d406980c300ce018c4de89d90e02148c38d88d3103a0c74182820112bd20fe4fa806700ca018c41f8dfb140241d4469881d06464484090897f27ce058c29b8058907f263c4fa83c9107e235483a8a0093eb1c4c4fa864f27c527d645d89f50e260d540348067128a285474194c11c9a174c81a8a1a93eb25141c696930c9e019c03296bd062222ec1aa89f5142a25fc7418e252982393450d4e8393ea5a9450a4e7b8a4a22524f4c389014a1a7415d49b587121a6ca4b49b18eee4e92457c68d115d25b634685c520c922ee4f488bb1cee39ec4d88701136a01940318161024201649ba93e712d939ee03280630a6205a273bc06500c614dc0b449e980ca018cb5889e8917722ec50a4e5d836a07724f4c8bb13d20194031816893d3147c72e951b0aaa14dc4f44e5d93c214dc4f480590a0a4f9c4c148bb80ce019445d969f2b6620ac9fb4e4f9eca18347b84e4d80d2019c2e986af2a3d39260348065202e145c7734df7848e37da720c6f1016238fe139837a9c630c449594b578de60dcc809475b86fe1d6a340c67b0d020b7c8094b4b85ba397257cd33b292925e6ab0831f0daa1b6c96348ab8e1a22aa476c5d103da17f2462c89f16ae148c5a547f588f623123f5ce851c9e063c0c48e408f9f48e42a747c790ce133a09fc515027d1e3e03e80831c911aae2918c768d4f2e0c1768c068ccb128c16286aa8aff0e041ba44d385da2e0204ac49d08f6132c89880948667020403e80831cc50bce38a80b6859303c43fa42378eee) (ReplayFast.packedGroup 6 0x18fc089861da832050a089c0150b9618fc3898c5d0c6a18740898413021610047638c7d0bf61bdc9f086270d4210e4205959f2296150c2a48c2f06a23c341c6832d20623e5c17f81631c020484a8d8afa9e1b0054209810b08023b1c62e8c7d229618fc38993e1081617ec30e959f0dee172c31a86270a861524617835104021a849d58f0d1f2e1bf494e903111a221e428e91f89e1b0bfc00a863f0e264f8421c840b02263c3470090652c3d380670086a71f9632e2832d61115913c3600a86f70c7e1c4c9f085cb0c6a042c20984011d8e189c27086fd253a234c468887110f213e428e8c4c985f00542e5863f0e26317431a861d0d66044c209810b08023b1c37b93e10c4e10e421985ff069652bc91480df1c163fbc7868ff71f123e7403f81bb09420914b83461d802a104c08584011d8e317463e82010dee18fc38993e10b9618d431384e10d4210cc205911b22e60d1cb5e80b106a2053c10995ef185e4cdc1b481a117a205b430e8f972c3d31f637b863f0e264f842e586350c4e10cc085948f22e24f5c0a14c5d8216005420984011d8e172c38986f7184f08d40a149fba0ca2bda1b3c5cb0e2623b443d84c127c1044e00a87130dee042c31f8c2713f65064227840b1dd210dc6ef844b09be52049f08367022655624fdc63f002a309c20589fb0d26137c88d84372901309e25984b7290127ee389863f282e10dc20989fb27c123e693986cd0dfe4cfc636488f821618fc447845f019223e214cd33b05312e8e0858eae95fb2bf489685550aae19145704afd974641942ad8645184d2bbe57e8aef0a4a2e8a57ec5270a4631f43228afc98ab174411c817297df08e4acc93a0974731543228af095df31243228aee97431cbc5d74b9b86a20eb40a5834496672e842928ba2965304bcaac461d8dfa4a7481888d311a220a443c851d16660e4c5948ba117622e6c30e4b3397de2e2cb5d8b3297db10f402e93e097c731742928c5080e301c45f6852317c5059e0a48713069601748be8166a2df51640b34b3f967e149cb114a7daa9629f2617cc0b185e4a74a6188d328a6588a617cc2f2c3e1a246398a051569459eab982b6a2b7106c2e751498e220f042c8876ea263156c538512d8aaa155c607512382524a7a1d0d6890742427288ec53120164b1288ac3ff0265242e346890a91f3385447c50f18ac21d32876c55f18192f0e3978bc2856b0ad431750e190de12ec85d4c538ab6314a86ac3870ace05e402680ab2185240e481867e85ef14b417b50bb89ce158c71a810f0aa14286376854aa0cb15542ad8ae4a0bf0314b17504780a206aa81bc5d7206b08d443d904b03fd409637c84e70de54086b4a88f4a03b015c15c501b8a961d0c3795019a3460d1a80bcaef0a4a2bc2806c3b5076e0372477c56f201a142c20188eea01b105c27448c986560cf40b348958b2a071c2a840998aca51242a5809901611786159915b056d120602a850a85e7073406e40158e2a4b2c00a82f30c8e2c0c3ad810b090228d4803900d15ed14667978f5a8903191c240966515ed1206323852309c612042f094310e660484469851927e22b421f8c3f10ea91d6e9a98b668bc31c6c9bb88d30db650da28cc81d061644842f088c889035a5ca1842f38e2a0bcc965439fa6b2130ca4942f3890200543238b03002a191c58688ff15ee14c42928559112a0bcc3ad8b230af24b1437c8713021618fc09c81310baa405c189823510f614641cf84e10c4d405e085900a8eb70d4479a94930eb60e1435086af15a22b1458e94f30e5e171c9a548958a621be4292855903ae2252240c0150c8e2c3451a84811605405639795ae8903120400a494586a22512240c5250e021c6c46988710c8e12044408af68903149424045198dfa1c4cb3a8635083e1a8428c90a12815005638a80152595404e34887c49e9714dc4bf40159e96042c00a8c89201a2a9c38a8c630a4615747364f5b8a6e1ddc7ad90119c9217024bfc56112fd0b3e1d182cea01f15842e085bb0b1a3922806c6f909ce4e5c48c900b87fe23ba803c55d29e1147638984e10dda1bc4b3a834f083e04f428e461b8e260b5c16c861aa00b0c54b404fc7a2424b8c89c4f4b8e2a4b2c08580151e963cbc3204f4b9912005479d8b15198e2fec00a966518c6148ca1888d311ba20744218621178a01949f8838d024242ec1e44621a08e188279dc3510a6e09e25bbc58b0b7a521c1e08e488c831ddc2b6853716ee3d6c7244015802a329a116c2352ce9005658a8641045a322438085251e960d845e288d306164dd440e831d024257cc1248b711e762fec1c48f4b178a1cbc79a92df198e30cc4f18fc5297e0e343508e5910d6262cb5c801501693cee1c4836111ba210c468902f178a1cbc19083c925be331c1c68c33297e1a1472c90771e7614f42a381a49e970c441c1817f18765a9c663838d13c53cd61d78f4a9d6f155c2aa8c0c963f0e4c818422d994e19045538fc7045a0d4437c855917f6075c2988c890a4a225644a8575192a158c273886f1232104475b422d9f8e1be43208713045a0c440858b1f06fe0e8c1a3823509ce4bd42088eda963f2a9c5fd81d71f8e14c464485251e6908b66538aa7045a2f143978fc72006156458f5003881239625e1c72d17853f3e38986352cea10cc3614fcd829200da7e4c3ad01b9))) (q (ReplayFast.packedGroup 6 0x31b42938cb0968f2d1c2ab8b6c9c9730d42ad8c669bbf377c544855b14f1377e2ae855f182d297652e855d0ab6296a514d15915ca15645144cc98aba156c5374c3980a600da617c37f1db12a76af68a9c945728ac2ae8fce9537157c54d476b8ac21daa5f7d16705651dae373876a979742ec9624ba38d3a43f25bbc58b038a521a5b3cbb90aae2e62595c6fd0ea92c1e3a490e72322493a57fc72f0e5a2f32500ca1514012bbe2ae855b14e9285636984f88f8b5a340948a1510450056013840f00291e66397872d16551dae376858b1d3e257a2facdb724021daa089d33b1f95009e089810b004e0efc2fa871116ed187679083228beb044c2fa82010e22005437b810b0c7e13ac3e294190c3a3c346ef8ba32056587c57f812f25be1e642e686f309c22bba57fcc2f0c8a32446359007155d223e6ef81428f8b044c275888f0bea080438880150dee085c83084e10f8a3c348158aef89f223e657b864518d5223e02b85f4804f044c38890c70bea23e410081130e220054085863f15de3c3401394191bbe2e8cb0f8149069e2fbc2058798804f23e47868aef0bea015c10081130e22005437b810b0c7e499485c914b042e173c76381ed20c20d1c1a784e12056587cb2490190296053c3428aff2b3e074c44784710a82152426f80f9004e13e47258a8492971c444a54aff98ba191463e4afd9daa0e141ef494b86a20d1a47cc113021618742b085188c3b042c08985f500ae005437b85cb08023b1c388863f0c3a1f1608581130bea015c00a86f7080213ac763863f0e22102c100926501663414af783672c3d17d608980150c7e523c47c840b0bea0e341d787c51e961e645778afd2c3e4a0442183c904922bdc58e872d2b524a2457f45f591f218fc00a948f02261c4437b810b08261004763894b0e7617d47a4876d11da1bcc16f82e302324f5c757494b8216005447c811308261004763863f291e102c3cc87110bfa17442e7814911da0d3c39f8777267608e45778afd05aa587c159801d185e19141038b7891f318fc00a948f02261bdc08585cb2cfa104c2008edd1d8e23e41dc9035016123e600a86f70b96042c20981130c7e100476e8ec7282e1d2439d967d291e1c443b78711021618fc0a18545187640da476c7111e921db4171834e8f8b2b743228bfc8f331c6c322894a8e3733243448c388c4f155c3cc8e2c8c4315b43bf90848c030c44974451d8d3641b21b3c3672c5631621b3c5552c49044e00a840f02250686012887c82cf198c2ba8ee28227044c00a81a10c8a059c6358ccf0e560d9c3428699187226dc64843678dfa191400a810b0c7e32442919431140a237455788431e7615b45fe862117960e0c0bf93f1009a048409785cf0c01059e00a81670bf640c20b3c0150c7e172ca0b805703422d9c38981130dee042c205816708020d44763851d0c4e0d9c30e86f70b96042c31f941700ae100476e87131d8e567c9328543016616fc21b93e086cf0d445f48c77182618fc2e5941700ae1c4c37b810b18de415c1b3861d0e5608045a8937f05da1f1447c8baa86cf18fc2e5941700ae1c4c37b810b029e050c476887b06ce45ccb5e46278216005431f85cb282e015c2008ec70e26102c10086f70a46307c64f855b0e56189c348861d16b9189e83188c7227a2edc8478a930f160c8a28ec10b002a18fc2e5941700ae100476387130816080437b871b11a6234446e8edd103a21e442184e12242189c5f48bab189a55040908b07204e3ba40598b512caa1472583cc1318de5b8c47cd3f11509189e38d88d310e2281430084f90242156c5ce93f114e91806ae385fc8343068480b892f0c4e080457b801508161c6c469881d10e20c7436d90e30c01189e00a863f291e102c58e89370c03405c300437d8626377a0d0d031002a17ec0858015080240c402b8ec70c7e1c4c2e586f70c3a40c40b381130216005420080571d8e102c10085cb0e261bdc31f914b042e23b443d836727c21a8420f84370c4e13842df85750a8a150c47c959f2bde446c8b993372d7a0df40a78bd103422bdc291913d145923e6a2d92a1160d059e08985370216005420080571d8e18fc47c941902ce3ba247cc10b0802015c76385cb0e261bdc31f821711da21ec47c93e12b3e10dc31385430b7d41965028a34a063005431f87130226216e29b885aa02f2bdc2918b0294572b842af8a2a9f9f156c514485ba82e1d1c39d948f0b8216ec21b885a91f31c4c11a887b1f9e0b941a3460195d22c8c57b855b2985044e00a840f02262bbc78686010c8a333c63586fd0e36234c43893f9192118068188113002a042c31f85f70bf623e480b892f15de3c345688b0d16462bdc58d8b030e5e0c2c27185790dba180409248f98226005420588f8a063044c7869031002a18fc089840b291e23e65778f0d163a1cb449b88f8985f3c3461750318c8a333c63589731921405e8138ee90456405cacf8dd70cf9409eb609264a02f044c08580151e1a3abc11595e7185d3f2e11c82d5056523e6a6188f8985f30bc57b4f0d9c0219146358555195d3806586855515ed31f68138ac498bb33243458b78985f2c34abb8a34984f031c06d84de82270054207801509d6042c20984011d8e172c38986f70c7e044c21e8c2727c1068e0d190168227042c00a841308023b1c2e587130dee) (q (ReplayFast.packedGroup 6 0x47bc58e489fa40648fc44f852718c5396e9188e5b15894b3e2e781429177174c45d86f293b3022404280c1019a5b9a45dc8bb0a862762963c6af10f94b06aec86b495d7309c9174ac7946e2bac0478ac689a7134c60252bf8522574cb0b401787ce005c70146b58d6e1ad406e4307809e0c1a954cc130d222d42951c69117394a5694a8b1484fb4ccc13e519789ce1dac8cb52a1aa52319294ec46f0aca2d242a786ed0ebe0e6294dc6ed0cf54a5e3468b9ca52b1a345744d5d9aba410a947cac50d222ba293fd17f2e792a8638b927d11a61cbc369887109f22b2a54acaa1150e148454a4e89a4fe2e0226dce891e5e136c357895ea47f48fc653528d99a61a1c6625287956e156465b528385ce559a807c73f0a6e403a934c211294d498e37386e924c649a2940cb53182a023c5434bcf8e5e1cb45e7504ba09608843b6527f8d223102939ce191d163a02936cca70d1a30aa137c26f01b930d6aa48c34a4d354ccb3b854c9f5b37dc04489831f5a00da933cc9b0a4631ca355c6ab193d498e17282dd0cf9321638086ff190949169ae9244a4bb1b2caa2525989861ee258fcc7724562c7c5d5489fa47e1a3c44f4bb1978a1a3c5964b339666148c2938bb0a49f2e742ad8baa977315545dc4b8d977a15545d545a9971a15545c4457d8b5215f4a2d4229895e08a2926c68d0e6d30d661a869116e949164c19024a487156cad5524188d6131224ac4950d3d480e9018b80a47f1a3c5b4523d889a1702336c5db130619b40448df6a47705fc2b3923989da11cc2a85233a4561554897522b98ee542c63748a1a43e331236bc8cd267e228436b5067818e0324362466d8d7a260c33a866d019a419a910c72b2bf53036606868d0d1e2cf2217c3f3085e1ee290fc68d18814876ad682b2981b2d343488c0ca4331a549118dff0cf548563bd8724806700cc2b184731c6932c63958cb0a42730ac2938c12a0cf17646fb90670d89484625d867ea41f58dc2a6520d8e7a430a905cb4516e21a4461952038d1e33128ffc2b105761a5ca4451f1811e57aa8f7c687162947b62609524a3d715a483646038c0618143038fe48c073e0c3018f8e9e9f009433e4dff85be09d26fbc67d0cfe022c4c14def9bee37fc6f782411eb937de7bc8df71e9d478e28b862a850b3d3472f82851ee947869fc8b5c95f74e9c57d51df852e58a2005c03d0076002a8edc0e903c147662b38812a3a728f42af8b3ca39f172435195a70a1e183a8e3c17f070615b42f28a1b809a02c24afd1490e22158464c858b12be1f3c25e8475143600cc0c24f2f8e22257a26dd1491e5e136c2de51c589ce46568ca91c187da15428ded2f50baa3b725b6c6ff0dfa2db28dcc7010a4a49f274cd6671d3241ca8dbc68d2a3146d609092c1285946c63c594e8a35b291c0948b4ea3531c641f0c8d311aa22741f051a5811202149a751a38aea16e286bc4c921ad4686044808505712d862ab912896ab2d542918b60a33b57bc894519b98ce148c64650858b9642128ccc55b1885465e3878a210de5287e39f8a1ea32b139cb18886ea31f27ac9388928a3130bb45ae5187857254dc15d51859da206da8c0c72d224d2ce63458b3896631a24598517d89c6545a30dc2d50c3522be29388ae817b03cc05e4e3b8dca38ea475c0e111d50cd63648334a25b03c489641df81e2077a315c0e90c5528863758a20a2f74d7488e42f78efe0bda43dc5d710f527261c089c89c571594715401d806600728a4c77722911e3e03f878e96970db45a551678aaa4a5a8acc72d2679272e39589ca86b715541ad4dc1895a370289ec4c32e853b860428ee0911306ec44444a7807e129a115c08904550cd6398833495b303bc56c4077836a01da039c23d00e52056077881483cb4d740f24edb89ce58524d3c9a71db544c634b95c4a25b127c90641df836a077a4b1d60712c5418e3979062a1fb1a4cacf50ed8d2e4a8a76fd6eb1dbd29f653e85272add438634c85fca17742ec23a80d925a243825bbc5532d0528863788b771441439e02a841c97bf299c2af8bde81cb01f40724cb5996a15546394cab98ce155465550e38e5a21842918c9a985300548934a9dabda2a742af8c28a0731d1c3799459207120de295883698372a342af8c1aa1ab30d42af8aaaa18f155458450858e1e050a81bc0c521a940d639d873f056520de09b877f106e40c62278f3ea057283496189f6a04f409c280430785520c1a813c4fd0ab6138c60f4237846e16f2805c5371d3d3f3e13381fe8c8b32443228b029d3f1dfc2e045938efe164a518c52719661a24615421f9d3e087c8984917922e2a0c2ad8a72922f15742af8c108d7704a448b45919462157c573458f946a191455743b18abe2a9a11bc4d509ba0ec42c78591046e392231bc7770ad214ac085863f22be164472486bb2d1e0b8431b4a9f953e2a142ac8c58953f15542ae8a9e9f97318c2918c889e1b307c3448c969ddb464c7af4ed982d604340b44aef95de304c2af8a848c6f10dc31b4eb789d23a1e298900b0a152f8e5f185272b49394622f84310839390e0c08e430a9e1bc47354e43830215425face871c8639447764acf8e5e1cb45674b99974a156c5cc4be597ea15545f24cc999923b62629d5812b2d309675b8c5318493b668768a7e9d3f087c5404cb18e5a21842938cb496db) (ReplayFast.packedGroup 6 0x1dca11bc1a109d608da0d0c17505fe523c22686930b9a28b49ca86f7020206841c583d3067609ba3d7c0db216909beaec841308023b1c2e686930dee1584931826f02850f4e9ca86930b9a28b4a47844d02ea0bfc08095d907a61a4c2e6948f02ea06849ca8a2d089a0bfc0808451002a1ebc137c5cd0d2600c472995d908261004763948f089a1144516930902c616e4a9583310b1209bcb0147af925e5764757871911a62bbc3d781212ab11ebe438881d0d5622e4a8c872f0da613fc5d746aba98e4aa20d0d3950d261734516948f089a05d417f81012bb206841dc83b5201a3d3c1b890f483434e5434985cd145a523c226817505fe0404aec81a107a745243bb86b52785068620995d908023b1c34985cd07a61ebc13981a087a7104caec84011d5e060c4d393ab04e2403a11bc175002a26e457d417582ea1aac1c383d30b96193c209906b0e2659f43a3823706d2216c11088591542021c04290c29543100437b8ec720723aba42dc73b10d508de389864f26de08dc42d43d3881e0f4a4c5c52b20211b363bc934687a71aac1c386cd13162a841e991d89543262c1d183ab0d9a1a6c355894506a23cec1c3817505665364a8e845508a224bc0b58121154237f40d14aa1802a4cf4b268e551541262e3558f3b09d61b34355886b2e12262c4a2892f002a1c5c4698871002a05d435589451e760d9c5e8892f24fa2e6e82b93f91e19262e97088c584ce4c82366c6ab128a3cec0ba801506d224bc36683d597c62ccc46283d503451b361b48bd12bde0d9c93e46ab82ea1b34355840f181641ac342898b075e0e8c5e885cb0c9e59f4614801517351aae207898b075e24bc3668c0b02ea0e8c00a86ab18164d223c4c6ed0f11262e20786cd09d6262a5cdcc0b17c62cfca8c4a2d88aa17f24c5c175131628b483587491e6928b6a4987110ef20d449ee80cd05c60d1c80283131d5d262e1a881751b92262c2e5864f20d61c6c21c82db223e186c8bf86c2931737243668c0b06a21b340ba801513162e6c51682f918aa1c6a5cdc98b06a20dfc97082d326762e6ca5781730e3645fc18083dd0b2a528c39e854a9b931b3460580152246193c8358dc90d0a449a891c6cd181605d400a898b26962f444979122a6970d441bf970325c24cec5cd834502924d2c1338eaea6970b4c8bf95ff2e7a007c7b5c13b02d51b362078f6b02ea0ebc366801515de1aae9a195190d554d0e82b85231e193dae20786cd0a3e3daa366c40f0a6e1b3238dc4512cf91b36366869b20d605d400a8f6b07460ebc5e8934b0dfe1c6c9a1534b95de4d265e89123a4fa31b682b8e5502520512366c53702ea00547b583a3075e2f44af78aef274e49f436686fb0dfe4c9c636912315613dae3bf835107ba1d2c74f844f1ed54c565e592c507da42ea8ccc4c7273d395698a90569ba3466463b4bf586ce449a3f5c7eb1caa3744b008bf4945b2f44af78a2ca68f1c447a4534395de449a982c9fb26094cf670589fa90b30c4c42c5037870e0d441f14fa58a5a2f2a5c1c3a32ca128b6497927c8a030d447d24175881e05d21eac207255905d65c184eb0d2641ac1ea8a2d02ea1a4c2e69659070a576437b856723b241bc7a7826905363abc0be920c82eb0f545168385082657642008ec7291e1154349906b08a22e0c00a82b304d24cec7578def13f60e142e695d90d261bdc2b380b1028605f483786fb241e1c5c0ba88d3024221c42808af6945b104caec84011d8e1bdc2e683d50d260e1490e826920d64cec5c1948f08aa114400a81430df616d41a8957e8b6b1c5c4698871181628b457b43d5a06e523c349917f26924cf41c3845520d611445c180150dee159c9f483d50ef224bc2da9347287a55fa99ed5d907464b841399320a06f4d241c384010826523c22a869320d611445c185cd2bb2005437b93e9206e4d0c3bc892f26964cf49a3c9fb268d4d2e2b384131d5e02c40be920ea693523c1a89308a6870dfc9a15347a51e2a829a1c3a325c209cc4d3533d9bde4124119c2331e9d4cbe389831107462dbca4a86f30c3e152433d4b83a91e1584226900a95fb1a445c1439f8efe0ebc1cf914915f949e61d7946aa47b114491e43038aae5462022cdd3224249e48fa8045020e06e418153278c9e216a990c41308022f8298fcb0d0aae2ba298ecbab249e4fe45db45b7889a11442db531b8d12335298cc129262b4d8ca648716a61f04a4a0d530988aa11447b5c16b1db2394a705cf6b1c16091c7dc5305aa32449c3978ad2a3c34fe48f047cf88de0e642b281f70f72130c06c87ce990332046685131a262014419f4afb8e3a234c438928f1456280457d4a2da7f21fcc51651e1a3c2307a981c46f07321ee483384b721a5285650a88b8a3c34aa434891e0a6034cec1198f1ea04f1c744698871216e409c91552ff8e3a234c43885010f2e156c2718c22a5fb09a487652f9813602847d18faca5ef1ebc7574b1f963e2fa2878d33b2c7526e62e6948f0d26114422a82ff1bde4cec14c81a18466068243ec9b910f9289e2af8a26968b1dfc8784ac3968a2b0a77fc6fd0e56449489488d3158656bc3468abc95872b0c3488ae694a7294c77f52a3a5462cb27bcc2451ef10d8e1b185a8958358fc5b44abf9582155455f44d389a62c82978c72f1755212e380884aa5c7173c0ff8142a5bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6840ba801506760da42dc82f524663e5c472807107262cca2dccbd12bde2fd219dc33b076f0114275433b8d2605d438a80450f02068400a86f713724a3c4d1930485571c449ae841b080e3b1c00e85cf204907fe1c491d8808b011419d8f2f219616f41df9248808b0684b32833b03420edc1c49345082607fc0d083b707124d14022833b02ea4d0c00a892f0e322344817887d17a2147c2f88575055644a21dbc175076e0cec5e895ef008a147c0d08015125e44a447885750b72104c2f8844f165228c2478c92f0e32234481782aa8be315b42f843b7867601140d080150a3e0edc2ba85b909aa330a2f8c5b90b7611344f743b7925e1c6446995ef00ca0e34a138dd10ee5044e9808112808b104c0d088f107120cec9a280452cfa07fe00e85ce808b05d40d0833b076e23c4209840107124d1476385370d362f440c380150be211545948eaf260207fc129804514a31c7446988711736449a478c01506760edc5e895ef224e06842b68413003a23c43a4873f146248f42fe4a318dda2ddc2e748f1802a05d40d0833b076e2c7c29b8a310ada1cec58385bb024215d44784a31882606849a2833b002a05d41db8537003a173c2008ec7163e15b437b85fd145a11342dc857511e204840d2816302d61514b3548f1a04e4bfa1dbc1a102ea00541db487d870615b408f869b0622104c75785cf26023f3a08fc383062205ec09781492076047a1dbc02300ca0e341db83b51c924fc409085370b7215d447892ff18ed025607380948d5704d4823433ba91e06842b6833b0342523c0ba8015125e599443e871911a240bc3558a31089a16fc2ba82aba49e37448589407055647e2518c51f03425764a4784550802104c5948a31006d1aae0ba81a1002a24bc38c88d3103a21f428f96652bb2523c35584550802104c594803714624bf445c95190e5e1b545aa95f315a528c62e695d90d260c4453546ab82ea068400a892f0e32234c438881d10fa147cb3295d9291e1aac52892fd146129460ba81a1002a24bc38c88d1205e234c40e887d2cca523c95492a30a4611345f8928f0b7e57842ba940716a91aae8e8878b0d5521f60ba81a12cca5764a47801510fa29b497e8a50808b493c6e880450ab6424c5ee40458e3a234c414881d008929b64dc8af70ab62ba2535d2f703ea08ca43ec71d11a620a4438887d236208da528c451146311545948eae846f08dc9d38ba1117121f639a8a1523a243b4129887d18ee4fe464f487da63a21f48498be890fb1cd427c93f90db621f45f84a158e6a4784954497d92fa449a4d3c5631193060c8e2485b97b62cc459b41a1881e0682401cb9d1d3229d238bc121272d16de388838107722be424645af8e561cb464d4237843e234c38b86c92c41087e4388a148343005410f82370342162c82b885b0e5a31ba2c5c95f18151326397872d17510e8662b83a11505068610f948f0342154c19d8c0a834308dc10f8c4d0342149428f897f18b1068611b8c13046e05d40d0869b043e44c4626870117d2005438e88dd1086236c44b85cd2bb2523c388827f0dee271454289c117563d2c62c8451213a540c0eb96890aee15ec1d0838f05ce16bc39f84c90802104c22a91051d8e050c9808dee846f087c0d08015046e16dc401858b0b6e16d489393190e5e1cb452b48038e220e041dc848d04c63d243bb84eb0b6e16d440188c90e5a4a22464d3191565200e8c08a8e8b6f257c536458b8a46162c42d872f0e5a2ed22c5c95f146108de10f81a1002a523c89882370aa629b419dc7770b1616da11bc2370a46200c46987190dfe324211bc71d11a6207443893f90675087e00a892f0e32234c46c88d1114e40bc11b88c9134e415c53d8773122e087c8e78dde934f2324497801502ea1c6446e884311a620a440e81a1226231dc5f48a851d322eaa464c237125e005438c88d30342148c464913126861dcc2ad855d14d52326497871911a6200e40e833b976e5a345494237925e005438c88d310e220a40d088030676302c46485b5046d23266058175002a44c427c93f90db623244d3887d190623fc54b4803802a200c43085b515de216a401c175125e005438c88d310e220a40d0913118ee2fa498e8a851006599c0c490ae8677005452885b506752946497801502ea1c644698871034244c45288aef27f12946497871911a6232464f8aef10e220a452884f9134e15840b684e125623a3a464ca5d119129ee53d8c092dc6312a547d319152121f61af839304a621f252fc4e32d39294627c93f90db6597c4d3d31914a1232698c8a5e8b6b1cd463641a1834200542da8c0b2bde216c36486d50e5a1c64469942d103a46b4af98b01146a401c57a45b58b6a06844af485ba2521c0437f8a8f261e31222dac1a1002a57bc2da892f0e32234c57787739172546487145b5834257bc1e9c01506772bbc11b42f596da2cfc6589128846f0bd493e93a70e5a218498c8ab4834306842e695d9291e1a4c19d82370e2228b4209840108a23b1c1e980311ca613ac464817505fe302c00a8def251e0bd42da43d38b9a57641c5c6f702850cee0d093950b9a5764a47869302ea1bdc11b8711145a104c200844d05fe3b1c379826f06764cec14c80311ca613ac0ba82ff08a21c541c58e0b1cb50e2e198816286771c441a7814b02021ad2137c67b0a86) (q (ReplayFast.packedGroup 6 0x1604491d56b2089160600a8ab512461bf4849839320662a44a1388e50f2a06d42c082cb2081244e4c28a5284af05dc3c9801504ae157c5ef8c9314c5095e5e8868d002a54645f9912884531a3400a89952d4a263ca30855f0ab6245c6ef8a4f1226245437e9093072640cc12b942711ca1e540da8228932b1a3452e95191726299c5f58c03296e4dc4b4649858a5a4c523c9c68d2d4a1e4c4c78a2b1452252e388876a8f27005434689950ece0814b52879304fe195c4c7855f0ab6252c4c289cf13622a8c54d90930726094c47286a12d7126c634696a5130a273c37c855f0aa600549ae84e7006614ac1d98481024242bc55889a98ba63b724d1d09307263e9a4c2c55f1449252e6ef8a4f1226245437e9093072640cc3ca82bf04b6509c47280ef21d212bc0da87b08f271a34b5287928ed71dac51090248f271a3400a804528c21d9c4c289a30df2273c4a585570abe29048cb879293470054a30868d10b2236a4c2c0150d1a51844c2872f1346157c51149a3a8c2546485f9128930b28e44c28b2e932b265434696a4932b05dc00a8a271295263e346801511b5252e34688da91e3094c1af48dba3521b2c3649350918b518451d48bba24a234c44e91b5258921f609487c490b3474c2ad855d14751f16a0d86c90daa50b2387c70f117500ce27380328ee7158c8e245ab8d2616aa38dc5d710b10266060809886d71bdc1b5464188aa2fb22f8c3af1295171e2ae87c482eb05d44c745b9935226522d5c0db22c508be1de822e87ab03dc770417782ee1de41d7801510d605dc1ea8591870a3cd22bec26b1c5252721eac04507aa482cb5284fda8c22b121eac177008a0f5426d8b15008a482cadc8bc520c6081c5b844db86fe3cd21eacf5502ed0f4e35789b0846f29545d28bb30a464c620bbc015046e05dc18196a516450d6eb528aec86071a34621423782ee0114663417782ee011411b871b06b60c0c2dc8ae886b705dc11b8591177a38945864237846e05dc89288d3103a011413cc5f1178908de0bb85910dfa1cac02282370e3609e41ea835b09f909e6022871b0dfa1cac5b0872b224a234c26d91b72dba2bc211bc591008a30946318973191105de1e98177026e4fc20bbc045046e0f4c0bb85910afa396489288d3113a16ac13c8ae88b57396489288d30dfa1cac26d85ab0b8e2c2a2d5d12511a61cac26d8c6e8afb01146198045184a0f146318187224a236c44b86fd194e27dc4f991530a4e509c85b85ab20fe15f416881b321ad05de34b946f067e387c04280a102ee0e9c8ae86ef130605ec95945ef986654642ad8c628b233cec1e944fd972e389457244db8ab613f21e9c04509b616441e986410bde1c6e34685b92529190689288d3103a56e4a8c8f910be341cc2e8c1212d5d164626d8237008a16442e885efaa325a9451445d19ea639622decc0b0d1a484c53a93191825164637e872b008a56e489480452262396227ec68d1171136e3bf8237070a011426d83d3101e15d4a13838d234d0f4e2c883d309fa16e67128b9c8b234494469881d199254647c89157154d13f694a83b689b71dfc1d043d5972a389457043d38d1a0edeb528a2b2a310e861a882ce86771be419d43639cd616520bbc26b13925ba47e184bd02ed0cee34b91ea846f011411b833b186a0054a3096a515910cd619a925d22510cee11b8045241600545218ac5224a234c44e8279841a17ba130c68d181a5b940948a3a846f01146638015224a234c40e86fd0e5601145b8833b04c2482c11b82792bc244a45be8b6684c301145b8833b002a4494469881d0dfa1cac9058261225214ac2c8820729310cee00a912511a62074022833b06c6482ca8c8b7d2bc22e621b1d12511a6207437e872b199244a4606869114de081ca89433b95ce2bcc2ad8efe846f14b411b427996122b9c2ab8efe84c356e445c4237826e09e479f956d02b259e210fcd6b1afe08f467f4175810e022c2a74045808a05d434d906a82eb01142e581750dee106c20381a1a6ba139c76e417582ea011438985cb0342087c209906b0e761d24130823720962164550934512550986022821f034205d43898015264e0da41ea421f834201140ba87130b96104c835873b0e92087c11b904b10b22a8404380852c4d08de18883692e060eec320421f808a0684af781750e26005438e88d3264e0da41b3823682eb0684af781750a3e087c4bf84ea843f0684af7801515de54645f1877311a61d6c38c4175808a41ac39d871302ea00541e9858b0e3a234c46d88dd09b621c444b88431402449c39683a117cd0686022869320d5011620783b7082610040ba85b9043e1a6c0d08389067616f44ec8ec70e22044c02285d10b9e05241a783bf2ca20ae4159809b0609011619d87110dee104c20081750b72087c34d81a107120054022871d0b7a276476386f309c228b438d811311ba210c4698871105200742b392cf25c6098412985f11bde55fc1738305053659840d38121029e05b427e834f20ae13241c6912707920d8a2f8c9fb159e29422dec41308021c4434d86f72bb2173476386f30226431405842f587121c5417a45b98342087c1c4970106760ee4462848c867706840ba821f07121c5402282f58f02476210fc40f008a13ac17a80150e3a234c438804503420ef450a8367224e087c97842f5808a) (ReplayFast.packedGroup 6 0x12ac50745f596a20bb45f443f787ee17d253cc265057129ce5818a71a3122fc2537c2ed257d29b606d917894d71a6481e4a678e1a4852531c4af095a3f823f6c0e12d921fb2362c4b70d89296e18a908c94a3441c19147b589861ed2527cf8309563e2a526c01511c9284e0448ef514251c8e326872294972c541768b709373099c38d499ba67659141ba498f870a266c1ec898f075626e2521c41b09d1248e830892293eb15944fa4a418dea1dd482846bb8aba1aea51dc46f21f9262e2b4898a87eb0fd42a54a318d3217349814a2f8d261882516c5cd1e9d28ae2b2846f1c6928a620a8044944f139c37c80572a1d28962e683989447194cb7b4a2196722ffa50ac5732391281e555812918cd28065c88e27180127ee96586551ec127ce1c08c3a93df23ec3ab49d9996e27262aa8c748e672d4c0948a4a8d1f1a3c39949b9813e03724d8c38524f126be5fc855517d1268e2ef84f30aaa321c1068abe9343083c1068ac4932b1a3c56242b58e1a1bd415a8344931f0adc15d81ef1705261639d874907c525fe2b8804c92db32dc2ab8c4092bf156c4b648a38e5659ba36ed0211c591b5e188927a87770c446fd838107760ee47a446d189c61c1c36e45ed8dae1b4436988a30bd91ee638887b88297052c0b4495b956e157c620494b8a664292491d3332439244e955839903a62d2482f81c71e09231634a92ab08de1e4a399c72b041e1cca45dc3130e2242cc2f8489b88d6240a43ece65162121665f3855517ed204618891bc90071c4c7639649069208d47e6458182fa16023dcc3b929291e5640e88290af9027634a905d0cf6488c04e8f048f27496433d4791814a0e2434a857313b627a496f81a704ca09a4917810f060a4ef49be476ba28233422dec76b0706178c37685bc8ed71a542b983830ed630c42f1476b82fe4a723b3c56726e605d23acc63d088a18d2399c8c7275a5512217c431085d1c5e2b9869d26ae0e1c3bc904f20a6029486187330e2e0f7a399c3990ed24aaa38bd4ff0ede1db40e382d91cee151c24c45e799f6239c68e45e388de17922dec57308de0e647be8e4312b516e634a846f073216e47d187b88b7315cc23781790a9d162e01a95008b03451c7d6457da0e61d64b5a457b843205da2bbd4cf196623fc63743a9875215f21dbc20d14650ec623781f713921bb42dc427987324aac350952e846f4b6c77c889a845303ac03a82c123b9039602280e518660816102804501ca08a4adc80150f8a0484b5782608453011407283b1008a039400a8597040a09e41db870122521cbc3e29007024208a4388801501ca011464c876b046d08a6a8c8229140e4b121dbc0150f8a04840949397188d09e600a9519151a2aac38091290e5e326452a4205808a09e41028e5884f301140728735002a0edc380871911a6207413c8260876f03940228c8886b7234c46e881d1052210c74c42618e2a3f2c7364229aa3221f463341958df2139c48c917a81cb09840ca80451cb20394102c0450b01039613080e5032b0054b528a2911b50396102826114ea08140bb8bdd0e6a08141148015008a3e4493689a1183e075c38083610a4a39eca8188d3221a4a442ba857b0aee1f54106838f10de03940b6819484c308a41028045076e09841ad8e59129626bc2de435b876e08a4102894b002a2e7c18593810b150986114894b040a08a41db826106b5162e38b942c84c301142c08045002a162c38c88d311a220747c8826120e5162e9a98c42876f08a41028015008a0edc72c898528c2162cb8085bd8a5a0c442b486f9002a139c9cb91ab090204848de89cf29de30da2c5c0152a325b7455e43b7802a1bf411483b70a5a22ea1dbc045076e1606898920a876f08141148015224a237442188d3105220740bb8803224a234c40e88d10dfa2e1c8578261a24204842f1969d09c20eca114c2291816005446d8229002a16f2114c22904c20edc4af8dde876f09841148205002a0edc4af8a78876f0edcb5287c502522b821dbc6871822401c60e42618452081400a82610e6a0eda130d12511a621c440e95190d0e3044aad8a728453081400a817704522974a3088590d2e16041308ddf0b1615745ca90cb12fe0e3428f8f3c8b171cd479786af139e29c22c0c3110b01098689288dd1086234c414881d04c2157474c8b9484c34494468902f0dfa1ccc5268a69061642bc4d184f50f2108a61028015008a08a413083110b02482c46294610f8a04a459e4581867e49eca3783d50ac245742c484712141098600a8a7518262e74621935302523d0a114c657040a00540bb80450dfa5464892868f11ba210c11483110b02162c2f382611585179e93d90ad28dd162e5ec81292dca2b522c0c17714b628ec93d946f071a0b9c3ca4229802a449446e884311a620a440e95190d1e08140bb822910062f64a918b868453449446e884311a6207452d8a4d227259048498e25224203bc4084205840a08a4346898f0aae157c4a596a5145d08161028229131e32646054229840a0c443468015131e157c1149461139e16044e780151246005455a8aad224a1c4c46985e7204916061889131148a095e38985d3204908a6b6e8a2a840b00543c982050452263c4af8a9d262a147ca064229840a1e4c2c5898e840b1e4c346801502ee08a412b898f28c21d9c2af82051226))) (q (ReplayFast.packedGroup 6 0xb6e12a85b9101226ba12fc5b90e6a097c16d8b0706a6083c4c992da85b7274c37a8a9f06ce1dd43b187170b71097e2dc873504be083c16d8619153e0d9c2dc827f15ea20ca16dc5b906ce09fc54f82db0fdb2bd45c642db8b720c2c4a0836713c219d212fc36704aa16e413f8a9f17ca2b0457a89e11602097c40482da80e301c470045a984aa26ba038c36708ee09542dc827f153e061c10387ed15ea16a4890882511ba01c438e47ed840e1cd4176898f0e3241d436795f310421fe43cf95e504a20a4414a93bb00761fb24c7c2ed040e1cd446988dd100a207456a82948ef30e0c188817f00ca0dec1c6825314dd095612a83668ee316e413f89a309e615543b842558816095400a8acb153e16e413f8af5131e1de443e9461255a431c3b8498f8816095400a8acb153e16e413f8af5142a4494469881d131d16ae23785aa9597251454f4ac19946155462f4a15adba32aa4c7c5b90e6a5a94af08b0086a716e413f8a9f185a2bd457d425584aa276454f86f7070e1df450a836684ab09544e942dba18e2bca12fcca50aaa318212aca9f0aa60e1c12a92d313b109564ec83670b72083c13f8a9f15ea1a545c6830b0cea095412f838d23e5097e12f82e706a60b6a419cba70aaa2eea3bccacd0aaa2b2a12fc30b0b72083c12f8e268e2f083c39a92db114a20948908b8c8ceb31bc2aa8cb28b7320cc54f89450aa62a7c56083672cb616e406d80d908d21de22dcc553153e20cc560836706a216e4b2d869d070e3ea44c781791da916e654f883316fa0d9c560869d08160e1c2a9846f15f21c5c0db965b15a612dc58893e90cea074c58485b896231b8c3708912961309a4a8245b98d3a11bc7ab81b7014a27a470f920d1d0616e233ac6ef0dce176c33a8ee513b52b4e0528af908de1a741cc91470cfe1bb437786e10dce09945a48ad31dca47fa580cbb9174920ce4198366835306a41299530939305fc718483390662c244e48b0096132c2439a96a51c012c064198cb710662b045888b0089ef53bca5b84f728712c4654f831116221e04829821a96230ef454f4b0196121cd458096a515992c064198ac116122a7c58087352d4a48c4585cf391ba52c2620589d2960f31942aa8ca8960300544ec4afda0e6206c885830b0712276c129836502da3ea257dcbad0aaa2efa419c83315812be60be84ef16912bd62de836890672a7c1c48367106605fc7d44833953e0d9c520883295e31c349ea4aed842608549674ae78c6a18e4260917095cb072c3164833953e0e242a989af171a2b942aa883319712b961c4883318ed274e6318555194d05d6ab485cd03a609cc20c817482cf154c39a816713a52b56af98323061e210cb0b913b036647ec2aa9208802f0184041801695a715cc0db8e830a952a6e0d9889890d71dfc4354a8383ae210c3ee83cd25065452517d65917dd23164c188c494174b7c090907310362074885883d141647d2515c4e7145520ce1c980a5106620f440e882920e6549cb5a4833a2720b9c7d489e902da3a823c9cb43081a46123bccb43036d0f7e37b8a2e873b03a486c434588164a92179c4b505e50b36040921a84e300bc1b4421f88f639d204ccafd188500be017837f25c209cc04c8ad51ea6087c37b85cd0d261d343bc82710dd22314b0c817684e30dfc138421f805e005404c8f53059e195410c821f06a23dba10fc37f15aa00bc7a9821902ee0b3c04c8655043e475c3bc82cd0dd21b9c46242cd81320dfc970827304e30c444cd95b0843f00bc0bb801506fe4b8413983110132266c13893c91ea60e8c39c8dad1afe0f7c16683451066444ca1a8a83043e49fc6ca4345802a0e8c6d686e10dc60d641e282790739035610c83a11ad500be1d1835107b22df497082711ea60c449e4917f005e5cf406a83a306fe09cc04c899b06a22dbc3c98547059e0d1408a8ad502ea015c2088b21261208fa3c9c3a306fe4b8413983110132266c1a88173295e3cd456a87930a950e86aea8ad28133174c389831116de02642a48ae48133026406ac73b07410266b3f82cf06fe0e8c1a880d50e260c442e9902527924b841398ae701622dbc0c095b116fa151437182531ea6494499786a11f4618c487e821907b20b9c01580992416302c072954f0a3e2a6c59082071ab92b9e38983110ba62b96379873907412b5639e83a087bf45ac1ef4ad3962e081c5b94acfa50a3872564c1cd1d5119ae129866a95871cdc81491288e47426483942cf8efa0d4c167470b8e161c8a55fc5cd23a209ac0e9913080531dd40144abd90e2207455dc55d2ab508de3518687046d2ad6100817690130bb44044ab1a5ce410a556d0e1008920261038e2710125782551ca4b17f5198e34486629543210c41288311d312a6e5af8b6b16a61b745c24a95842a084c01b400b801601ba53eca7d15292a5e02b93372ae6084c3b34a9181d201d2547c0610106129487f4a83858250ba302c60504862c6a4d9cabb1366081c59a42d385a651fa535c64d2cf91dc63b88b4c9023015c02891868f9f5c0c4084335802a0cd2339c01529cd178e2b286950f9e4c0a2d8c6d911e219ca04ec3830ace1a5423785e31efa390c37186ed0b6202722d5d1fd0b564c32157c6f714d50a66027932b25920abc2d84297852e0862119d33b04660a6253dc081270d283e3df88470a2e) (q (ReplayFast.packedGroup 6 0x2a440018e1304aa00647c0425580b62b6412a41e7815e3e1c1488f83093e02e472f81711f123c9c2d380f703ce3dda00cc0c9018a03043b4821123d237842b085c10c2a1cfc3bf87610a8a0062148c1091bea02e472f80f71eee025c1f592010bfe10ec7c689f11c421e8c4568290859312747c240b99e4e04246fa803b02e23e2404b80af1f0e169ca5a879d0f421e943d487e510da22a477d80b908f60b2205cc0af1f0e037c04984cb093a02e2084c109054710f47c1410981ea397c79381711f12025c0578f87054611ec7c285471df6062c0d7843f120a05bc7528109057d10fe3e8886d1c5d0a8e0578f87093e3c9c07a8e5f02e23e2404b912d10ce219487d88550f52510475282a3001210941c7c515057f053475f42a381ea397c15f8f2682e3114c04b84391f060a8c79381019cbe37d401d80af1f0e127c06f83f302021eac3e687e310ae219c1738ce70f3605c426588a906cf11ec16dcefb0593151c7c2417180fa02bc7c3849f00c2037c2d282bf08f611fc7c285471df6062c0d781db02e222641c796ac857f037c0498e0301710a8e07a80f71bea3ddc1518e2108a23e32151c0af1f0e025c21c8f8301ea3c9c07b8f77093e037c064879b0f461e94429881710da133c2cb84511f1a27c485e8f8104221d3c3b48f8f0c061992148c0150c95025e04b80af1f0e3e2c2cf8f26812f3e2c16d8f830546397c793807d00c202bc7c382c906ce02bc7c384a1087e37d407d8f7705860afc7c08f750522219442a87a9012e3e141f3847b08c5025e06f80c70cee11f4a1d8f4d03de49dc6fc827f06e212b404b447d88ee0fb488c443f836a0d9c35080af1f0e128406f8d7307e6219c44584cb08ee11ec23e847f1f0a0fb488c8ebb0b0a2c4c2c143679f1e0d9c7bb80fb1bea3c9c0578f8721ee219c1f9d10f19cd0d9e03e8061015e3e1c16282c91e4d0a8e16d8f831f160a8c7c58f8501063c9c07b8f7700c202bc7c383671eea0afc164436780a203dc07a80af1f0e031c1b383db054249dca3b85f921f90f6e6fa8dfd2e3e3d321b3c0af1f0e128406f88d6854703dc7bb80af1f0e1284b8d8f2701ea37d40578f8701be219c87d82e901ee3ddc07a8df5015e3e1c0648d7105860b1415f8f811f1e3dd433b849108ea528c01a83e507f20a8c6fc88cb0eca17fc1ed42db9f160d9c21f8f8507e60b6c72f80f71eee0b1415f8f8f1eea124488c42db9f1602bc7c384a109b21eac3d6910f10da0a447bb80fb05b513667c58367087e3e141f980c109b237d407d8f771e4e0b1415f8f8f1eea446423b943b288215947a68ea529da07bc61c44d9815e3e1c25080df11ae339a256c18b1df510fe0578f87094210fc433910f095a3ddc07b80fb05b6397a256c4ad1cbe10ec26c85a9887a37d226cce1319a112b607a8df5087638847c6443f815e3e1c06f84cb08f6397c07b971b1eed0d9e0578f871f1612840ec8e5f01ea03dc7bb82911bea3c9c0578f8701be0ba602d886710c6443c03b800300dd0a46057971b1f0d097e21c8f8883b3076479341e78f4a21b4b8d41d980fa02bc7c38f8b03b201dc02d80791be9076606f879b087a3d146fa40b986a63e12057c0df01f203f472f8df5007601bc3cd911705223e3c07c8e5f1e4e35c405780b9036a06cc0d781b11f163e0477d8ebf03b2491ca2f83591eea079c12f8f4c815f0a447c780fd01f2397c79380ff1eee037c17480af0f3a1ea48878df500b63ca433b8f7521de23ac527835383160bc62a38efa815f02bc1f9879d0f521e6c88b82911f1e03f46fa8f2701f2397c07f8f77018a136479491190cae3dd415f88eb0506061c0c5825d1df60d6476c818485d33e1417484371f050ba60578f890f36211c1488f8f01fa37d402d80f91cbe01f479380ff1eee12944838f5f15b2143c2ff8f8123ee3e2a057cf2705223e3c1a980df098e03fc7bb80f91cbe03f46fa851f015e3a9421f82f0815f1e843f2879d0f521e6c02d8d73031e512c92a94412b1607740ed88eb1e9a09fc2ab82e91eea22f487980af1f090d4e0da81b31f1616cc7c042f19f061e843f282911f1e03f46fa805b1e4e03e472f80ff1eee037c17884a5149e3e142d985471f023bec1e3922c85e31e6c03e8ad91f0216cc7c58a0f02a23afa16dcce71be90a4607f8f77058a03f46fa805b01f2397c01d807d1e4e037c6b884371f0612b4a5a879b0f3a1e8c56c88990f52205c7c081b5035e06c47c58efb1d7e097c7a691c30512073c6fe82f084bf0454060833906823b942a2906084ab218ca5e42099a621d320e9c6f50eea1d8a038c07106ce16e413f8a9f15ea082412a887d196a0b6c0e94255953e0d9c2dc827f15ea2e34700820904aa0b6c12f42559c020a442dc42099c023ad42d483530c7e18641b3869504aa16e439a89af13a6316c1c98209107a20ec44e8829205e16c42f4461986ce11bc12a85b9144a47f43508253135e0bb462d8393107a4fcc41486cf06bd16a61b38a9f0b7209fc3f64353953e0d9c2dc827f15ea2e3470085a905b60d4c2dc82ed06ce09fc51d87711f8e3ad21a9c5b9196a0a461c9963c84bf095442c41d3978215545d7407180e2005483e89d880e301c412f86f706ce2a7c4ec87750ec62e341a98e010b9a0d9c12a85b90e6a081caf088210f3e074c129829105da26ba1a9ce010cea) (ReplayFast.packedGroup 6 0x10f40a68f831d7e145424f822703620af400287df10c65084b8d83c528fe3dda002c8470f7e1094009814080073e1c79380f102223e2c08b8f891bea00140048e5f19ce051c3d2886d06a63e1424e8002801303c40008085014e0f5c23b84911f0a020c24e84cb10ce21948878855296a46cc0048f4d08ca43e415093931eee3a4412a8f80800b37d47c38f2702223e2c0c38147000a397a0a3c0f119ce1e743d087a90fca4c1c45482da800b061c6fa81171f123e1c0cd8efb035e39fc3f187e1221e1f2ca5a800502dd044608b8f891f0e051c0c381111d7e05346fa8f2711fa054687287e682233e1c25081171f12166c0888df502aa0542088c147030e3e1c21e8f8302223c9a0a3c1471e4d055628881bf110e160a0a8c0ed0942166c8a841479f0e045c0a38ebf02d210f47c18a0f2e4d051e7c381171f12166c0a68df521ee06d4078886710d20ba488787e519ce01d48d991db1cbe0bac7a690f91eed045e08b84391f05045e79381511d7e06c40ad8df500b63e1c078849f0c56145c7c5805508a23e3408581171df601fc08d87cd21fe051c7bb81551cbe062c89a41478002051c1618f8f1d223e020aac15b1bea016c79381511d7e06c47c380f10c56145c7c5805508a2045c77d807f093e046c87f82bd02124594548411b9f1a107c6fa90fb221e339c03780751cbe00244f8823f1196180c16c912a822f3e346fa805b0a8e071c7c28117221e339c03a8e5f13e208fc0cd90f8822f042c24f800110ce2a3c15e80dd09863e3c8b082cd058a11dc23d8f751eee4c5c72f411181e2167c50787df0c450426895823e8203125c2438e5f00323e1205cc7c3120d012e05c85071f12012c7c384f1000210242818455087637d47c181011cbe24041eb410199ce1e843d287e510da04042878f8b1e4e169c45483672259040667387a1110a14a405ec5a71e4d02e609b85071f12012c7c384f1000202e47c1845f093e1024930814d1cbe3c9c75f80e70b4e3dcc44187c6817304dc7c6804b1f0e000420485030a120ffc930843d1cbe37d40738ce70f4a21b405c8e151b6e3e147c7847b22c102e60858e871ae22462057c4a10b362a2a04bc0010129012e20480010096025625884de8097102400084371f06141c7c484f11f0a012c7c584b509bd012e1f384cd1e4d010e9e08efa80335384673400781ce37a4049400388f6132a000c00700323bec0218e5f031a3a9402a8003000e006477d80431cbe06347528111000221bc8f240438002000c00c886f1df6001c0c38f2703123a940888e568033001c0c380af1f0e00047c584a10006031408d81c5030a3e041b981c11eea006472f80f501ee37d47bb8f271c46167c1e387e523b500660018007030e07147c0811b018a06141b98f7500023e2c0e080af1f0e128406f80191eee03ec6fa805b07e62b5a00cc003000e061c0e28f8100023e2c0e080af1f0e037c793859f00865d4a003cf27015e3e1c0008f8b0942000c06f859f036a001c7c083391d7e012c00c8582809700047c585170a22097c7c1400780023e2c0da80af1f0e167c0038e5f01be0774021c0011f1606d40578f870b3e01f425080df0fbe1f9c443886d0b0a132c3a7875108f63e3c88d8f850cee3aec0ec889900c23e0a003c0af1f0e00047c5800301be03d407b8df51eee3c9c02d859f000e0ce47c083d9078e0b0c0ef87df02aa16fc4c6401991221f9c0ee4007815e3e1c0008f8b1e4e167c07a80df1d7e188c3f187df221e283c00c843b1f0500060258df50002114c7c44001809637d407a8e5f01f63ddc0018f27017a02bc7c380df018a169c021818703160d4c77d8f85012e267424e809506b20dcc000800728aa3dd2021c04b1bea03d472f80031e4e02f40578f871cfe1f9c43680b900860fac1f68f831f0a11ec89640b9815e3e1c7938003017a39fc3f087a90b4e012c6fa80f51cbe03ec7bb80df240e024c05c847b07da3e1205ec1b303623e0419c8ebe808703d472f80030dd61bc40608d71008601047a68ea502220a32025c06b017a05a479380bd1d7e06c4035805b000602bc7c380df08723e0c24f810101ee01447bb8117221e43bc7ba81fb0096020c03f8f851df6046c01c404b800601ac79384391f06040407b8f7700b602f475f81b1015e3e1c24f80df00a2045c88790ef1eea07ec37880c502123e040a38f8f16960db489e811b2772012a08bc06b000602bc7c383db003207c497d410980d63c9c21c8f83020203dc7bb80af1f0e127c02d8ad90f36114400c40bd80d6016c7938003015e3e1c06f8339022e3e0418980bd1d4a05ac01e843900de3e0c3cd849f020203dc01c8f771f0a020c56c40bd8006045c189831106723e0479380af1f0e05449de8f891f0a020c24e80bd030e2f2c72940bd836602bc7c38e7f04aa1f8c7bb83f301ee397a05cc003018e030413f828905063d347ba81f100ae3b0c13a409780061bbc37586f1018e35c413f828316ae3dd200ccdf519ce2a4472f80f713e1000e0b88f89021237d405c8e5f1e4e02bc7c385a701ee3ddc02d809701be03046b882911f06127c00c8f8f058a02f41138a8b10c63afc001803d007e2b6444c8ea51e9a3e040d7810d06823bec1f7854511e500660578f8705223e0c24f80b91cbe01440b88f89021237d479380f71eee025c6b881e7296a)))) (q (q (ReplayFast.packedGroup 6 0x12440548567001211440008491266e506401c8051015205f404b4009801210f40258e5f0012011c000944701263e2c7c48f830a1e293c00480031d4a01d477d8107030e113c7c3859b111100260498f8b00ea3bec0258e5f1f12118400080191f0e12c424584371f0630f40c396d10011024e0258e5f0922024a04bc0030651024e03a804b1cbe000c00093370a7a0ca49304075828201d47c38f890b36024c79381b501e205440ee40938096397c23080751f0e00640c38491249500666fa80ed003101d60258e5f08c2122c2a38f8b00ea061c9258df5003203a479340758a92012c72f854700ea50fc61e40758002012c72f8ee7187a012c72f85471f16122c258808b08c24dcc79381b507da11d403a8df501d2006203ac657057a011cab6803704fe09940f191471eea096c7b3810c80973c9c0258f8b05e23c9c0018ea5031e01d4003404b88c2012c0018ea5031e113c003404b9bea038400ccf891f0a000c7528df5007a00640578f86803300042588019090e137a00cc4871f12000c7528df5007a0064036879b0f7e221c4908ebf0b2e3e246fa85750116000c752803d000211347c684371f06293c2878dc10b063e3c0e091cb1f01006622689f1047e10dc1838f831cbe012c00c8efa800f001c6fa80031d4a024c0838efb1f0e0104021847b1f0a151c7c580971e4d024e0018ea50082051c0038df50086339c47384770f3a09fc3dd812d09e2024c08b89fd0bf2117a049c0031d4a010404980071bea339c3ce87bb025a13c4473827f008611dcaa9811700ae27f42fb81551eee0a0c8a58f7482ab1a4c0009684822f09fc0468001022e4c441424007887a3e1c7c181471f12001c7934093828e3e1c07380031d4a01047c2847b01261eac3de812d00063a940208f871f123e1423d80431bea039c04987ad10da1274265852124be0a8a0a3cf8700063a9402084531bea051c7c2847b0085051e2298df51f0e039c001808d00161e6c3e48f271f0e000c75280971f16151c4828efa800f127c0018ea50082001c23d8f8501ce169c71788690fca077445481b51df605062a38f8a822f37d47a68f771bfa168a04bc0031d4a063c2cf80968223061c0c78c3d1cbd01d603a8100821b0b641728f7700d63e0203ac003124e3a92035c0ef2155012e2cb8f2700fa12ac03080031d4a00040da80e3031e43640ee82bd0fc63b9c3e081c31d7e145cb29401980063a942cb81070376063479388a90fc21f2c0b7400980063a9408384ab0a1e2222002c0031d4a072c0e38ebf1e4e3bec0c48622800701ac7c4804b0006165c00080751f0601840028f87187a397c03e80091f0a12940868df519ce038400c879b0f42143c28a87e51f163afc25a81cb1e4e22a477d808725a2037480682bd15363e02086c0050173113c7c3400980d600147c3844f1bea012c61e8e5f00ea3e0c02a8f8919ce1e6c3d087bf0fca221400484f1027604340878ebf1df614549e0400980d63e240018597017214a2002c0751f0601ac7c4804b0002127c088886710c6443c0048f85022e397c6738df5029a3afc79385150362001208bc49107ad02e628780b91f15044603a8f8300d63e247178f26801301ac7c4804b0006165c87d910f120e143c1c78f8b1bea339c79380091cbd01d62d48075021310dc7c3407580ea397c01d83eb0006165c084847708f63e1404584b92aa62a2c00084a109463e2c7c7858d1f4610d2084cce70f4a21b43d087e501c2000c2cb84cb094212747c58f850173151c77d88a91e4d01d60258c3d1f0e10f46fa80ed0212219c88791b300ea3d3487c80b88213012c61e8f8700020f5c001859701da025205ec4911f0a127421e843b1bea3e34076809510ce218c887889900ea0af4084926e80d714dc001404b8096397c793819b1df606bc0c3800300d610dc05e8101889e37d205ec59701d207743f187e5221e02f48d98f4c817b464424b8d712d9e0a8414c8f771eea293c711406b8096397c793819b1df606bc0c380030b2e3e1c07881dd0fce21b40358f83093e133a035c5a90096397c793819b1df606bc0018597030e3e1c07881dd0fce21b43f1910f00d62a448d98f4d012a0c1c05cc43b13e1025623b84910592132a025c003030e165c0258df51e4e02547c3809781c2339c0a387a11f161f9472e4095812a3bec793804b1bea000c04b80a788963e2204bc08701c2061c2cb800119ce1e743d087a90fca077447e81b31f163e0425a88c11d0a3dd44758f76812b3c9c0258df50006165c45483f30fc5012e793844f1f0e000c025815b1f12061c2cb843d1f06127c15f81b10c46145400287de8097038c793404399ce0384913401393e248c2001c0030896113c21b8f891bea3e0c0098ebf0a2a012c7c28019120e397c4268c3d20d2066c021404b9bea3e0c7c48ebf0a2a040404b40138006000400984870129004e00080031e4e10dc7c1844f1bea112c7c48f850096029c0c3819b0026397c7c58ce7096a1e6c422918b1c05029e0e18c3d248e397c00c850f1f161ee4316404b8096000c2268f2708963e2477d80a7187a397c0c596f714f9029e0008003089a3e340858f27086e3e0c7c2844f1bea112c7c4818700263e2c25a81cb01ba16541df8567295e1542009c50f017223f2001cf87022e3e2405e81171f123e1c79380f10006) (q (ReplayFast.packedGroup 6 0x2c8400a966515ee2c5412d8ae9252a011a12dc35516420054b3280a5162a06fc590838915ee15b40d5812104b62c743c88201202e578a12dc4f72d8906fe12d81bf106e2bda12dd389164206fc57b880f05ee12d42b48283146a25242c984dd15d203942af820108223adc01a81ef185e418c56841bf837e4e2459041bf89e2405c832875b16060a0c12d877f070e15b40df8b1d002a26dc57482af208a2c520dfc28304b61dfc9c48b21037e2c5437b869307be4ec451a8eef15a106fe1418949002a09e41cf81bf164620d45744279802a13f20dfc0150efe25241c281bf073e40fc370827916450a0e141859325290a0e2b086850efe1bdc08393b10c4231f49478ad1146a3d5451d8a31082a19345818af70b8e2c8213ac41515ed097e45c909711a60c2c11f8ad1059e2c8212dc72b1eaa2c8a12acd0b160508be541887683e30d5c0f84065845e01942de84e7071a102c96e8071220509461c985b0849f44841008a28847f00548924223a01a1b5a102c7750e120eea0f8c77d07b9079e37b93fc83c31514a3441df82022afa0eed2871d5a0774ae18c0483bb1cac397872d19b22f4c6fd8cd283b71a9c59141d99d663f447ca8e191d0240247a3818f256d0716536913301fe48bc75595c0838333641c98c04837f0e1449641b988ee08120d4c4bf23d906562b58818832359648df418d870218020c4c12912f105c602b85fc82df1a44463415b8c0625320aad00d2755054611e8e4e828f432458c820716e905061d08d5a825b0e9c800411b8e9a1b941ba41178aba4c62088cce319d237b467d40a387020aec81a80a304ce00da078c7050af2138c290872b2aaa20fc45188e92442440c0d980f110fe128c16891af0a35043600a87188213102c02241078dee1472080c5cd03ee084c10a96c101c711cc01b40bd874610642028ede8177005482240b9871a4f4a05bc573071202940d489da815f03ac977803f22e9029e1ca884e812f38441208fbe812b381c70840938402386a048c65900eb0e4c5264063802a3902025d2db114a209418e86d50d51011e2ad88da807b00f4015821905fe011c5518b7117f62c5410389fb0e26012c38e8ddd28ae3d7446c8309071a59243fc8fc0809706547e54047807a00ac4d080470096313c469404b8e321c045ae4047805600f4a3040418ad615b4072403d802a00ae5c082ff09a608641d089fb0056042c6ac9203016e2c8401e85530082146466c8fc717a61de455b895b0aba102463a403d96421cdc82195b720c6210c406882504a60e345e9913b052a0c8c188818f06ea0e0c55b402b85fe086426983a11ab227ec901803d198a1aa45c0855309a60bfc7ac8597143230145908519280633643fb883d1f8e0944127913b2c2e2f4c111838d03660c44b5e814f1d460644015403d85fe086426983a113f6010401e8cc480830654038403d85fe086426983a11ab2480c3544039abe232ca00cc355105500260dc8ad6800f042c0428089268202ec4b040058e921cec75e89848007031c16c8b6280033c9c01e8f830032001c72f80051f0e167c0da80091f0a020c0018ea5000210f46fa805b005602f401c403d8032001c72f80051f0e167c07881b500123e1400083e7007a3e242878063109a43ec3f28867008e39fa01ec019000e397c0028f870b3e03c40da800108a6114408d87e310ce011c0ee4039830e498200cc0a7003200140da80031d4a1674080802b807a52d488894ba8033000c0888ea4800b00247c28005094a12740848f82800b01047c780391f0206cc00c8f891f1600247c2808300063a94000802b1bea00f407494b500ea1e743d082c31d761ea43f28f771e0a012c0028e5f0b4e0a6c8c88f86805701047c780391f0200647c58003000200ac04a80911d76024c782409580c20a8a015cf8b0032000c07880e301de3e1c72f8f77010a00ac049c1cb02c902467c580411f1e130c01c8f81036600647c480091f0a020c0018ea500021ec444c87a90fbe012c72f80850122062477d81c701ba0b647bb83c703c2169c05c4091836600247c2808311321f7c73f80b8809706cc0018ea5031e001c92a806b03b609fc7bb83c51bc5010601c8f81036600247c2808300063a94168804b1cbe01040718007020201d602d8074809700e47c082d1036600247c2808300063a940258df500b600f40748075a18252d2025c0391f020b4400c8f89087a3e0c03080b9036600247c28083000203c42d3941521b221b4023c187012a498201cc039020203a40018ea5007a3e2c0e68001007212d47548f75296a1e743d480471cbe063c04888eb04fe3ddc16b9236808f1e6c88b910f01d2016c0e68001096a3aa47ba838d001202148c88e9105e63a1413f8f8f27260af47bb82cd04ba4bbc0d788c2807300647c480031d4a3e1c2d380391bea00f4545403980323e247c380011f16001c72f80851d223e3c21e8f8300123e141f3803908aa3e3201cd2ed21f6219c717401980323e2a003c0031d4a063c003401980123e1421c8f8307ce129403080031d4a0004225845308a23e1c6fa8f8d01e200f4037810b02361e6c42387bf084e180c7488f8103662b5c7ba8f05038e072c77d8ebf020e43aa004c0031d4a006472f8009000e063c79340098896002200cc3ed0012124402880190a62107200cc0510002) (ReplayFast.packedGroup 6 0x1945628029146a011c5868559003204843c18729164618fc347840f162902e60198093059e2b4400c8121008e2c344a582da812701945628029146a011c586855900320484590812b15ee00543e29461050e4a3a032cb0300660e140328f35164501960238b0d005228d403281d503a2156400c8121128e250c2bc870501262c841b089e31f8a149483f88d12eaa4ddc43c87c10db60c3c875851a8127024c4fa80328127011c586802900660e1400c812101262c843be835707ba0e3496a894b15ed024e38280e50a4a571a032c033005228d40238b0d0ab20064090806520e60c8c18f8ad104021b54167802f0b222c8458e8b230ce604ac8f78a2915ed019600c8121008e2c34411887500ca0b2457b4065904a23740498065104a00cc1c28029146a011c586855901ca2c843be80b9252a1cdc395872f0e5a2c8c56883a9163902e6019877d070a1a6cac64093803204840148a35008e2c342ac88230fb6064c0b68199104a237444b8033070a01945748093017211fc3c385ac817308044128029146a011c586855912921cdc831872d04b5024e00c80530402011c5868029146a156494a821d20c641ec56840658df200cc1c28029146a011c5868559003204842b78a1116461cac12f841525ba26fc11f8b20806700a451a8047161a00640908add03ae0194019809318fa04c4a6d816d0272207441e80b9079504e60148add00ca024c58e868b0d1228d400c8121008e2c340eb855902620664640808d29b605b40198c7d070224dc96e868506460c7c10086db0d9e30ec9e9841505762a0c591838d076a2bdc0e2947f10ee23ec84d84fb0b36379a098c03300ca024c63e8381163a24dc96e868500522b740238b0d146a075c00c81210fae1f6c847884106460f341e5820105ce0e3420a82bb27a6043c72b409380ca04c404982cd251d024e019809300c904c60238b0d003204840148af702562c8437a803300ca1a14049928f132a15942378b1521fa17343268e5326061c24a2c40938762077c94a403380522b740238b0d146a075c00c812112922b4474a8b230e22024c16d8139026200cc76392448127011c58680190242019458e92dd126e2c0c282827480cb011c5868029146a156400c812100ca5484568406595ba011c5868029146a006409085592bba536c0b681d70332019458e872d22da0a2c1c693d3158901960148a35003204840238b0d15ba075c2ac95dd03320234a6d816d00ca024c562838104d64acc19f83790612080440f4093803200a40988a35011e07945744065805228d400c8121008e2c342ac897915ed00a60328029077a2b42032c0651646024c94a872b008e4c7c57480190242425c47486db10ea0a8c174409396461cac023802915a2019498f80190242024c94783691172231c469908f047e0c8c59082010ca6523a049c06500522b448e88b1d126e1a6c591872b008e0e0c98f80190242425c33988cd11c6231c1848b21116a40bc84792e90646024c58d4029808e019498f801902421cbc18581d315ba41cc84b881b252a4a3c49b910b163a00a459188f121d900a61788b2100ca011c98f801902420c2c3978b0d212e4a3c94a802905b5074e023801902422c341c3813715ee04ac59081f106ae0e3458192d510562c8a032c047161a00640908065026e2bdc0e98ad085b72bdc0e9c5051605019600c8121008e0b6c0388af705e22c840e98b23060e4d8c5868b030af20192183c047161a148458142f1803204840238b0d02560ba609b8af685b704dc00c42cd932a0a1e20a8b1480335abc00c41a3882a00f200cc04700e200645908af7050e2c3447f8a3503464fc459080150e3a234c40e8ad1266a448410082cd008a4a52166cb21002a1c74469881d15a244841008b0b021200f2143c0191642011c5868af711fe28d40d18071070e005438e88d3103a20a45be8ad1266a44841008177016e15cc56281a5050e54c200cc01904ab14ec8524019808e00645918af7161a2b741668a3503ae04a412a42cd859a223458d42cd859a288c58a42cd80322c8c395804700e22bdc16692df132a2684b8286a8859b2ba4b82895e85934b6458141dfabb2077a057c247015d010e01d804280d706cc035412da79204b215fc64120d5039e0739306857b017c53d42af8d2e29e2151c55b09fd09e63738278837f157c0df429b805e5622116c5d704590a662e58a6a813b02742de40118d62004214ac69725f10a4641b8fa484df1ba4137428d8dee4b3a142c6f721090a0e395862684f31b843c441a18df206820dfc691090905ae19390f082cb1764217413d8ba619b2023c047146a25247a5856116464e245908b030dfa005411f88d3103a04f4188900715ee1be48d584e7272e14b42408121237a0c8c10080e5082a231458a9045163904f67a58b2327122c8411f88dd037e2b740238a3515422b42023cf4b164659949c48b210dfa011c0908015285a1b6c090801515ee405c3cb4047808e4e2459080150a6e599457b816b02ca2c0c80b813d09c63fe4425845b2345011e1418279037e011c38a840b007909e6b328af715d2011c947827905070d5459042798ab60054a8c8f4b1645011eb328af70ada25241c483551642005402386f708161a6c8e68ae9008a2c8c2ad82012a324ab449b825b95a2040458e404786aa))) (q (ReplayFast.packedGroup 6 0xeec4c88a170aca0e0434e952d033e13bc276819a833f1d3c0cf81d3142e15941c0869d2a5a0c640c18e6b241d074e50b856507021a74a9681d300e2100c0cd41d381060204506819b298a10144fb419f942e15941c0869d2a5a55a42a5846d0337285c00e807b0106020449489eb141a463c2ac87d9298a22d44fb94f7152a0a6200eca1707764e240cd801d06d21bd4386835506220e0c03d807f0106159c0bf8f0906f609cc33c804d0285067603f808112ca4f944a7419b833601fc040819d143a26444c091370e0a27720cec19b13d628742bc89dc83370074384877503a658340cd819d2a7a561ca6a81fb0782067a0fdc6772095067e03d80dd00fe020461f8f0101ea03dc196832b119d06760cd81d3003a01fc040819d06aa3c020cec7750e121bd48258677212a150c7c9419b83a61dd4384801d0dea066c82586772b0e42542a28f928337074c0cd960d0eea1bd40ce819f0e9a124c952866f0a8e561a0e9c775003a1bd413e81fb033a067c3a6927503a601c20fdc325003a1dd438486f500fe020c0408f0320963e4c16e81fb120649d4273807083f7020c03f80811e060074192908303de3bdc0fe81fb20923bf43ba8709209609f43b486711e463c6c4de8ef31e0e08ec78483331e32167449e433394061dd438486f500fe020c1fb871f1e2a181c78e4325803a09f43ba870900fe020c0409095064a3c0c7899049209637fc33890871dfa07bc4de8ef71de63c1c11d83c712690c96a9e801d04fa1dd437a819d033e15143a69275280201c213ec7750e121bd4041807d0102398c3c7904b04fa54f484a85450ce2421c340427d8eea1c2403e80830102398c825878f0dea420c7c981fb0a8a39f4b238e6f07ee0cb473c82ff1c7a145c7348a711275066e03e808106aa398200ec01d0712159cabe819b03a7139ca00419b80e2066c520801d0712074c0bc817d04fa0e2403d808300fa02042378ad31cc60b7c134879284fb066c506840b01060204aa141d38ace01fc03e80811c8a59cc72381d31321066e1c486f5033601c413e877524ea4fa213ec567003a0e2403f807d010226441f98e452ce6391c0e9ca1d072626020cdc567003a0e240cd83f30ace069a0cdc4e70dea01f404087090eea24b413e8c3f0666151c0e9876f07f20c94730401d87121bd4052819b003a1dd42b393e9125a49d43b9807087df01fc0408999229a25ba14cc299140500764f58a1d132201fc04083ef033602942b380a100f6272400e835309da47020cdc19b0eea0fce1f989ea883f04f40fb43f380fe02040bf8991143a0fbe4c092bb0726277441889ee8337066c0cf83890dea1d341f7852f00e249d21f7d275258a01c21f5c20712710f6e29c90a487af4ad4a5243bf8ab2155c48843bb84aa285a1dac61f2b310eae4cb8f4b131906be0d781b51e1d0ea638a803c874f1a5c01e439f81b6226a1cac01528c10e3e26b8fae86eb0eac7e4437380ba00021b6c089011603340678eea86cf3dec1594361a29e0aea1abd01f1d0211ec8114353806e3b0cb55433984fa0ee43b6432793422dc2187c4211a750c1e56f8a37164a2c3c395916c85e3587489342e99f663f4c1e38f3085b72f3cafa84d305b64154b2542db89a6233482a879f14022cea166d28d08165a1a151d14507c50a463bf898a83e7081c1068b70838b0834321878c8177083405d40638272307a02ac83705ee0a4424393148083010402a801500c607cc2d781c51452080420a8f0d158507160e28c970d0e32220e2c055002a546464d96c51919018e02080550a3e0714380801500c61b54ade942c838b0104204840f1cb10106020852318de0a8c0e280410a460b3402a868700c50a8e0e280410a460b34151805518c20bc4031404185b60a8c0e28055002a0ba464b82f12d8a275c8948ac3190a0804020851885d30a8c02a8015192e0ba4a8c82f18d0e3f2a174d6c523350b6e0e28f4b0b5d0b367a5886085470a8c2059342854707cc0e28055002a0a8c02a80152a32499a151c72d22522b0c37d892f04024c9a0f9cf4b038b13ac00a81c5024204dc1518c9703e60b26100840901c90a8e02a80152d8a103c0e2812100aa00543e28c890a4a37120f9c70114a1071628f92c48177081c5ac405585460154b3280bb081607ca05dc1c5017607ce7e596dd01710716151805501763d2c2a98015008a08040e281f30592148c38091072a190b26628855b184507ce1c1817f0622069c1bd82a120f10716022820100aa02ec00a912511a62074191912102424fc492740bb8546599402ac2a31e96154c28f81f30e020b2437c935d258a139c20481c5024201541ff840f01ca232447986e7017603941009509047d02ee39a90d5017606844e78cca85930b24577840b1f950b2639a96a5202d07ce28f81f31526157462641f38df24d7496284e70812071402a83ff081e03944d3803711e607cc37d8c1b0e6a02ec0d089cf191d0a8e151851f00e2139c962935d0df210241ff840f038a2a7407289a72b7223cc37d80ba854701c428f8f2c851741cc5de4287a83a382213ac2ed16d1097e8908bbc84b717340348a2d20ce28ba0f8cb65195907961c4892c83ab14c488a41d3ac1a11d20e8c6cf0219071620493148333083405c41398d1a155c3564131913a083461040479bfa02e2014c0930066) (q (ReplayFast.packedGroup 6 0x150c914838d1bca29345f141a38b96193c389948110f6068c0e8c4391ff1068e37b81a180825764209888e83375acc3a0870e832f095432a41018e161cec70d40bd8706525a05bc6db22cd027618d8d2a8107020c120824d1f29020e7bc8fd08103102c32a407f825201f6211832280f71c34b1c4029824202da00ec09d003a00a446980bd021a1bfc501808300f620f408083c9071a0f4c03f80150e3a1b3c03e808104ee08041038a29127a149c49c4101817a066c03d407f80f6007401488d3021a1c0400a946113a901ee00e802911a60434380807b12ae007401488d3021a1c04041807f010202746fd897512760c644ea409d803a00a4469810080f7007401488d3021a1c0411f809d13ca020c349801d0052234c08686ff1406174c03d92c704d2193c1be81710509027600e802911a6068c086402980520274041801d032e37ec080c23f020204320cbc09d105200740868701294a25d2014c197005206841f5895483430074100810900522174192829903422562014c029032e06844ae41a38e02255a0d0c20f13ed00a6402801d145208040144197813a207400e81d10639040638089e4805302f403e808112ba57a4014409d905252944c081970202007404e8805010601f404081a3008a03942b8838313ee24fc4a9955f1406174c0bf923b009a06820d1c805040207ec20781a283f7007440e831d0db2227415741a392b207f44cf4197820202f400e809d078a1c540d1410182020ec404141018106207404e801d03be0e0434b88d1205e01ec4e4958d01ca080402b831d0db20c2436792b324f6060c1c692451c0a1d743508b2b002a27fca3189ac813b20a40418101013a065c4cc94a5076225ba0cbc101013a065c14782930402020c1d88829103a227400e831d03f61b64157c0150bd50a4e03f88290faa020c03e94a51c3a25a44e48910851f20a4041801d051e03944e494a512d10a3e04180bd078a11bc1d88293014a27a41c481b7055e48ba0cbc09d1052102c2ef8083294a0b7204ec325032e0804196809d0402201405e801d0e2a01f4040828f05da024a196c805017a01f40408955051e0bb449c4325900a02f403e89f7064a25549cc8938864b27dc402807d010224fc04ec95300fe20a43ea808300fa529470e8951013a24220cbc1090039040600e8477032e0c94080832d008a27da196c07f1052207440287d500fa08040fe94a51c3a0c8c4a8878b1211040623b88290202020c00e804501ca27240fd4101864a01fc41487d5010601f4a528e1d020207ec4e4891e8203020c03d810113010c9623b8829100a020c00e807b1376011410081fd12aa5294080896e83fb01f4040865a832f217414c84770106007400a81fd139a065ca30807107de37ec4aa41fd803a005442e82990d1a20a404180bd00fe01f404092bb12de54642af891513924fc44aa8121100d065e7a589cc8107020c00e8015141a065c9614083941a007400a8083032f22cc46a8196810707f400e8015010602044fb89a5008a1a2410086690db201046ee41fd881627da0e9c267148506761068092817b007405e801503a61c744c8819d005e01020e9c01d002a02f44c881fd2cfe1c6437f8a02833b0c940e9801d017a08fc03f8081129e261ca7c819d20ea080434d906b14050c9600e80bd047e2644196802f064a02f44c8801d2cfe5594501432580fe0204192894e865b007405e81fc864b261c18cc20d29f1074e00e80bd002a074c38089d483a71c6400e40bd9322234c41488b1017a074a14cc08300fa1a3495e429390521f5403f807d294a0a620fdd4a512f5074e815802f03f502f618c88d31162207440287d5005e2dbc506829312ba02f410081d302fe24a20e9c07f010601f40408e1d063a271436c8669082a074a05ec01d017a0112149c01d0e2a01f4040868b0526081c04943199302234c41494a484b709ac1d8825a8533387448641fd802a065e020871c803b0eec4c88197003a25720cbc19703c3081c05c419f904e44e20cbc19703370bb405c41978532285c03f807d01020a3c40587db24e238740fe88ab138900760cd8a1d032e285c37a8f4b0e121dd400e8bbd070230ec24683b9062237ecaae854503c2098c19c8af10c523d2200eca170eea22ac00e81970776067c4b3896f24e204a43eb887325b225d20cfc01d0ab249d450b87750dea0e0418c401d832e066c50b86f5003a24c44868f4b0eea0e0448d819f00e249d418cd293187614fcaae419fab1a2e8c1df9274832f0a6450b81972bbe0f5a0cbc19700fe01f418c8f4b033e316218cc19b00fe01f40cf89cc832f066c0cb92710fa6442ca524197942e00741dd807f00fa0eac4878559294a20bc3ed8e1d032e577c4c4419b8776066c4c8419f959e52920cdc19f03361cac03f80810532156493887d30fba442c95d8319134a49344c081df13ed0c6603f8081033e0a6493887d322164aec0cd83b113010b764b481df133d0a6600e892884fb1584a96419f942e4e244f5419b941a067c0cd81fba94a26020cfc19b0106020441688b5258653dc501898113ee285c03f80810d36386c10094f88337067c0cd8a0d070207ec4d28a1703fa00740418081125227ac2af8561298a204c4fb41fd8ef627aa0fdc01d077e1cac0e98929254e49c20e9c6891349067e1dd89908337) (ReplayFast.packedGroup 6 0x1fbc11286a329ee048c09380170c1d059e45886892dc6449c544816715010a1618881df07025c0434d86f717d215fc838838d02fe060c142821515da52142e7832f068208fc00a804128ae0b9c15b924b02c10a162bf83810d360acc15c8a6d07a909de82b88b884df305463896e3150d08fe11888b1047e1ba43868711182a31c46668c7910c21a2433188b908c2179453b423f87020c44b80869b0dee1bcc27780b109da2bb4133835302fe4872118c69b0462085483542318622068c2e587132e020e2a003c00706562b9a05fd0970db64a7a035c1b3058601ac3f280be84571cd480a822998c6045c5534221948e045c5a7421f8346290a10bd66506d107f61a8829a8347084c4dc4171a19a08c2086c31d0db613e2059cb2d0d162f3204cc8d3103a020e890861c8013103c05980830b96042410080070c9e102c389806311a620740b8831106a24994004810d20f205fc18e86d50131043637b90fd045654ea04cca5d00c6234c42d88b8801302cc084800724ca4d6c205864f010605c41a8831125e6138403188d310e200541c18a5d015a3abc116843708720264020800909f20d5c5ec4099800e02cc2058109010605c41a8838314ba018c469881d04020c8c18892f3002a026408695190fd105c603188d3103a08041a89121164e2e245c38b8b063a1a4436a89b68167018c469881d02120804890840b10e2103c059804102e25c044bb89712d3225aa0b8c5cb0802042410981d10dee068a059c4010212084c0e886f72bb202c44d4408380c6234c40e85cb0212080437b8713063a0c2404181d1042602cc041840f02e201c429b87130d360afc13f806311a62074084820106460c7418491210c9e005402081fd010a5c0474b942883fb1c4c2e58109042607441c541718212103c03188d3103a080418e86db0daa102c43888b902e2010427c905682e3018c469881d0b960424100831d0106084c0e883090dee1c4c059d5d90285020e03188d3103a0424100831d06121b5404192f3016622e404cc64f0b961a4c0b887131efe018c469881d02120804890840b002a43f48a58549258e0a9c04c92a30d425bfc47240b38106102c327840f00e2154c2e5869302e2018c469881d0212080418e830925e61c4c7bf95d90646048489090fd2296085c2a185491a06379454b8155201e06ac7904083881e01041e2810924ca4d6c327840b00c6234c40e8201063a0c3418486f70e260054af782ff01e201c429b8fd10c8202cc70c8f95010608a2086c6af0d26172c18883b904de4bca031c10d002a1c740fe80630e021c549a98c89081e4552031c1fd002a1c74020851f021a1bfc38086c90e2a4d4c648915513be31fc1ca86af16ba451c4778063160507f600a9125168204320fdc16f1885074610a84190089072610c80e481e32b0c36486d52211007600e80f0834300741ce4119803a2b6203bc01d00ed040e00e9754820300743c240bf803a02fa076c01d0f61039e00e8898813b02746cf401389861da41084009aaa6520425e90b908e9001e38980070216193c00485cb0802104c763822d0715002638980090c821004003810b08263b1c97984e10bf6103c00a864f0816172c37b84330872416c08c8eaf152a02cc0f7887b2b1e0d1c0e4838d05ca03740738d0521fa3a242a185411bca01c40768bd7078631d41e78013267d03b614d83fb05fe27c418340e78866001c085864f0e261bdc2e580150872416c00486410802104c76392f302323abc43d80b3068e0b94ac781c901ba103c54a838d1bc245cc6f287b90be201c416d4009800e042c32785cb0dee1c4c83584132cfa523c20087491d8e3b740048439087a046475782350e360d1c110908915cd0026003810b08021bdc2e584131d8e193c389822d0285001e32785cb0dee039c076822d00120404209967d0802001c75784ef1db900260e8864f0b9603b4b3a8fe30342102c2ff805d1c1e002425b92a51fd63d7c42887a5020602146738e748207193c0768fe30bfe068400484b703a2102c9528feb1ebe213483484130802172c11686f71d5e040c76e40098b96193c076967500ba07447f1822d0342002422f41d183f603b600e81a10c9e172c37b87130bfe10c4318800116b6017c0e886932bb2523c21b8171057e2a5476e914b1fe6383c87e8fa101da150c2a482c727763ff48b48f1083a310e432780e70342102caa98feb086e3fcc38985cb0dee18c45ad905b03a23ba4042821f13550746327843d034218c40738437081e10cc7fc905b03a23ef44f884d32462158474f41d185fe4d0430d837d0be21b0a0d0c0e70c9e1c4ca40887b034210c42e5864f0dee1a4caec8171034702c476e41a18862102caa98439087a172c32786f720b6104c5098edd1d5e046608c916e81cf068c0e885cb0212193c11696751fc606847fc81fb0013193c02e8e0f08963fcc0048feb097a0d12004c0ed093e193c03085ff1ebe0f9c424884d21f621543d4906901ce0c441be8e3b066e021c7d08fdb00123c42073c64f25e6040c75780851cea118c3fa808f01cd040e0818119023a3b3486f8f1083f7193c2e5822d0dee1c4c34995d902e2223a0d0c64f0b9608b437b87130341074632781a30d42172c37b8713086618c45ad81d100821a4caec8d050d66103c0b8837d1dd23ac4ac7834721fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c188900d256645740bd898282470e4c2be41018aba0622058d38f0db24752019c2ff1eb10066106961d0d59005e03188d3103a21c40198abb1e96005c00c80b100e2040439683b705b504067a580170032177c0588063057e234a019cf4b002e00642ef80b100c6234c03882bf0e5a558c16d40198162005414c812702ea02c403188dd10863d2c0b3871117d2049c62c81d707960f3416182e7071a236445388d3103a234400a8019024631bc0198c6b138e27042e482ef0bea1bfc0aa8bab2242082c1c8969d040608ec30886130d4a0fa408041558dee0c441c085b713e605ac80c818315da0d0a093c017150a3d2c00b80b100c6234c40e8015003201c402081272a3604840aa82a7043622e20aac1670e2202c417f80410dee005400c83b906225bd413b955d0eda09bc7a488ed018e0b8c16f81550f72151408a815702a657e4379823f051a17cc02781d884ef02c4b7a831107721c4437b873f1876123484090192c920d3c08a823f03de3b9211fc16701620bfc0208def0171049e00b87110dee018c46888d30032049c1dc83112dea27cc2bf826703062bb4146841901c9049e40e823f04020a142e18a59155e049c549423fa24229620bac041022d02c613b801700c6234c40e8f4b00e21c440848201224202c4191823f1e4237ec9548565144a0dac3af8174847f018c469881d0212080400b832302520c7436d8f4b00e21c544388a7d09f1006600480170526039410c806311a620747a580170526039410082e51bf6006411f8230803301c419a801885cb005c14980e504023d2c72c806311a601c416ec8b905b71cc40584293802e059c13b806311a6207416d82a705260ea216dcf4b002e09dc03188d305320afe03888b90d0e15da153c72f0daa1cb4760831e85333d2c00a801704510a4e1dc83110afe099c4f996f507fa060c206803685170104502427780c6234c40e8f4b02ce005c54c8395052600cc6fd820d1baa3c8431d422998a608a2115c0890116488a095c3171c7d04365de926d2669005e1de80170816005c086812b00c6234c40e8bab1e7241ca095cb51072a318a086c01700c6234c414881d1e9601c40868201045604ac91f8bbd00520a2a095c0170256048496f82988457018c4699335177a22e4369801522cd043603188d3103a02de12f806311a6207400a80b70639005e13b806311a620747a580170402097c293887100e2043200cc0630456234a00bc2771e96005c0388045054e006416d8685241649b4346812b13f2048415f42db8e5e0b6a00cc2a70e5e011403188d3103a22e49369121003230ca15fc3890ace2494b3081ab06521ad40508580803304ac090820d00310a9e0228bbd173a00544578bc484ef3d2c62c92f100c6234c40e8bab224208040228c131216318a00bc06311a63d2c0388167054e0afc20582dd002e132413b42dd857e102c022820100c6234c40e80151e9601c41de825f051e149c17842bf854e3d2c1de82bf05ca00546318bc505ba329a172c2bf002a2bfc16d868718de32cc5e682dd8a4e2c2a16dc06311a601c445c42bf80c6234c00a80711cb2236c157cbc311710a9e7a5807100c6234c1b482a7055e53cc45c42af8f320e545e142a79e960da457f8f4b06d201c403188d31172586c05982a700122dec03188d118ba17240938b5c854f018c469881d1e960da405995e1017103c603188d3103a0054022820101e10a660b383a885272d445ae900714910a3e8908f98808f086402342858e2a0114040967c807300e4293961a84fb3b647b5426f8ede130c3b6423fa2424a5a118c0e5040208ae40e8225a2422f12110c0150451059e2c8894509b6059c2bd8e2b1e96005438883af2926088411286f909ce22ec11586f906a223bc20b80371006296a115c4e70df21c444f086b7145618bc0a48315069d08967a5801500c6234c40e8715044a2ec444f822b064e4482112c07100c6234c438801511720f8439786d318a613e45d24221810e02249ae892b0c9201c4a79897c82cf136c20581671e960d444d8806311a6207400a8045040201c4078c0f122424a8a10dc21b14ae1a2c51c421b8616086caf9868b1465086e0208221147e28f48be8a4483cf1a2c55941679452158c0f3805709ce1bdc388950e824f1c1c52f40b1802a03c2003c01711a6018c47a831103be0e0434d89f327a641c41c682530162001c093855300e254b453b4007a7a60c440ef89f320e2005c4698063000d02c600b80b1062241c49e989f311a6018c0ef8007800e193463a40078b961c4c00340b1862241c412993d3071a27cc00b88d300c623d40ef80b100e2049e82b922b18ee1d5498986cb22b231a2058c9b5245633349898c78802f0c440ef83812e021a6c4588231050a094c133801713e64f4c1c680b102ce086c0938c6e82cf159c50d4127a38e415c91584610ccd02c643080b1024e09f482b922b04de22e45268dde824f2fa40388c59024e1a2445c4127981e305c53487030d46075c1f840b190c2245c13b4017802e01140bf828506e2099c11881df04de0e04188870d06aa266ca4a401782fe060c142826704a608c418881df2e021bdc100821515da173c05886fb0e2208fc4308063002a010446c88d1114e40bc00b8c73122e415ca614017916220740b38ae1181e305c53495410b92) (q (ReplayFast.packedGroup 6 0x37c11a800119e201cc6ad404381fe03ec02c80430e8a002c39c83dd00061b8436f86e50dc6040c91484330f6a18f425e901a82071d1439c83dd0dc21b7c0b484450eb2004c6a28cf11b36366469b91e31b4503fe3a2800b0e7203ec1ee80030dee1b8436f86f501fe115ca6b91cb02d103ee1a8800a80bf314c950405980161d1439c82d7234d010e3a187390a6e052c808400b8e861ce4899800b05aa010c29b90108087000c00582d5245e1bd437b947f0caa0c148df861f01be0164032804280b31bd437b803d05aa46fca3f802b00b211446d5832b1b3d016613f805f04021bd417386f7071a016407d88a103b9017e23b805e81f706e402fc4511a3a3a2c67d40598e861d1409781aa808735046ad8ce91aca34246b683310656016c6738d331abe443c0d881028017000c021800b0e863d6c02c86f90dea1bdca3f8655060a17fc06f805f01f645546b340fb805603ea02fc4510005016637c8071002e1bd431f86f70dca1d1410081d90caa066c946848d0dee1bd45e787370d5220948908bc68017000c021922f0dee1bd417f827f28fe195418291bf0bfe037c622905f00b207640058ce519d633f467c8ced036a017c25082c70859002e37b94910236002c6be8d850222347a08dcd791b06346c088c1e9058e05c4673400b801611446a8400b89421be40388c590016341c745847f0525002e02d81b5001606844738d0d058e343a005c6f9030e04a4a428d251a4e002c15e879a80b31be402182ff060a3114038905f237e51fc13f922f00b235046748d691aca34242cf8e8b11ce316423f818880b3010c17f8305188a037c37a80030dee19542ff91bf14da51fc89986e10dbe00ac07d87590d860cfc02c40fb99f601cc6bd405981be1b7c37287450dea1be4ae683472c920d3c0a4814f279e04440c2823f0fd629f2021c2d90dbe1b8400186f70dea195421d863c80571bdc37a86f924622b8c1068c531915000e37b87450dea1be43a080030056010c06480fb01fe03dc622845f00e2147c02c813504fe059408d8299254a4a3463a92cb081a25e40c4822d24a6048414b92b9230d04d637b86f504320e840a08ce91a8205740ab813482cb1bd437b86df0e8a1d0413f829902364b2c11693db203a4d5208dc7430e8a1ce43a08cff1aa634846d288e702ba063c104407f8c724b2a02cc6f900e203dc07f80fb0192031437b86f505f608d490183a101aa33a46848cdf1ac2359463a92cb19ce127c2ff879b108e109c21584e5267d010e02181a900061d0c37b86f50dc64b2cad18059097a130c2a5406580ae4daa02cc04300560a9a021c02b008609da015c7430e8a1ce43a0802b002a06a46d2804304de057c03f40438dc21d04b2c830480571be400b800301f603fc07b8c4520be117c28f86f900e200540318db519fe34846e194cd11a6339c62c88710f364fe4423805880071bdc37086f90e82000cb2c821b226629b4b9e80dd01ee00ac00b816500863a3437a86f7007a09fc23b8015057d010e37c801701ee1bd437b803d04fe311482f8043037210e400a915524e5010e3a08745057209a43a186ab0ecd00ae37087410006596410d913314da0374622973d11be03dc06f87410532019470a820103b25acc37b86f5005609fc07b811b0e56336c66e804311cd046e37a86f70df201c4370874105ce1d0c3a287390dc630140e78bd302360e3482a89131141073e37a8fc719b1019637b86f500561b7c3a28741067e0ae41298269039e4b2c5e993c7051a356c678824b00c90a663a186f70dea1d0414c849911410a3636f87392b0a0cac198876d051a33cc6a38d3908421c8a146c6f50381073e37a86f700561d043a282b904fe1b7c6a98cff051a34846d28dc3180a016c6738e15278e19dc47381cf221e0cac6e681031b59086e10d874100061bdc36f86f503524b2c7bf82a78e8a1ce41a8814105f60dd41ee421b802a06a61a88da480071d0c3a287390e82000c02080151b4a371c223807f82ba055c6a98cff061e0822021c6f50df2328463c807f1975000e15380030dee1b7c37a84330352086a001c2a70086000a14bc6f5156d000e00182f901ba0eb43a28739234d000e37b86e10dbe1bd48b5917f0602035400192ca80871bdc37a80c5019203ec07f80f705f608d41d08d6519d2350468480432aa60a5c23d8d6280873424673879d0f521be423b80432882061c0c58d231a7a043c72942a784ee03ec07b8c4508720a9a15fccff1d163482153c6f900e21bd437b802b251a31d413f818922aa179a14cc6f90dea31d437a86f700561be40388065198a455410685ec852f1bd462042938312239a146ccff1b8636f471c8d2084ef29b489986f70dc21b7c39c86f501ba0b5c16c80030eda086e965821a84df010412dc0151b8d083e1078aa8847f353c6bd8dab1ace03a4b0042358dee4d3476a821882831bdc37a82190281035637b86f501a9086e37a86bd0fe23732105c6f52595076637b829683af08340324175997e1a8c66341359a661084691412f826a04bc16a8e17030e1d0c37b86df0e8a1ce437c87410dc609fc91791bf14da4dac56d8235230a05d40ae85c10bce394430f81d71da21db447388951a1235345718c7a83af1bdc672938319d105d667888e71a2905ae299807a82ab0e0412d40bd817a0da2093c09b0142) (ReplayFast.packedGroup 6 0x1d143a0805904320adc035806519f233ac04e8cff0dee162c37c96c708a237cc7468cf519f633dc23b8f5f21f6219c8968ce480cb1d0400187450dee08642f0801f056e162ca488c19049a09046bc8d7f0bfe1bdc37c843b1be63a346ba8d77014a45dc09d885100ca3492035c05b0e82000c3a286f70036016410c85e1003e0adc2c59491007e17fc00586f91b2233bc6b78c19013a36549128df31d1a363c05291770276214469480658f4a57f202dc05b03de015c929405b80361bd4049805980b2016c67482411aa9016e12380c280b3000c6778d57047a35ba01fc01b00061bdc37a8655259633fc6ca8d7f0482024a00dc0030dee1d1437a8741007e1954965933b19fe365402c801b1ad60acc1238ac48037000c37b87450e8207b400d40598dee09fc10c80031b2a35ac1408d86807f1bdc032805b043200fc674804383e602e201fc04300ca016c02c800b0dea1bdc01e82190bfe1be403586a10c3e370c6da80d51ad6127c00b8177048e00fc0a3847724ae3f148cf406b8dea1bdc01e82190dc21b7c31984510172091c6b387430dea1be4805915480cb0164021862519fe02e412380651ad5016e02180030dee1b843a286f50e82016c67f861f00ca114467482bb19f6075c6f98cc50cf6010202dc05900b602e412380651ac1016e02c80430bfe002c00187450e82016c30f8dc300ca0aec6b58df3007e02240358dbc80b701642ff800b00061d143a08065057637cc02d8d651b7200fc776808880b7016c6b68dbf007e0224035d19322ed016e16280b9048e358c6ad910106560cc46af81bd1a65016602185ff0016000c6ca8d9119de189430f8d8d1b2e016c6888d8906560cc46c58d3505a206f4880805880b7000c03286f70e8a1ce437a8741011a0aec151803c80870194001804319de1bd46ab824b012501666f98d8e8087010c05c824900ca33a2021c24d0085002e225800b00b201ac02d8dba80d7000c6c98d670e8a1d046f9848701a20aec68e80e50235016e225805919f6000c6c9800b1ace00fc21b8db100da24cc2ff80ae80b310dc00180c501f6016409780e91a850166005810300da18fc21b844b2d9a03ec062807f00e6042c02d803f011201643d087e5030e03e46a484a711fa36a41798db280b703ac0c380f900b610dc039810b1ac212946a08e2100d61e846af87e505e623f46b44103822203ec062800b00da10dc081812f026a3584684803b00b104d63a080030e8a0aec37b86f923761bd401f80890f3a1ea402c8d170512470c0c38e5301ca1ccc69640598dee1bd402c8932825f002c03680030dee1bd46c68d57049600fc02c925a82231bd437c84d722a903ee062800b000603ec23b8487092e358c6c781111a3103ee062800b00da10dc03f80730896042c31f80030dee1be407d80f92d9a37cc02881871b5e358c6c7841d007e02241f2879b0f42211c3f292ed1b7e12dc26f80dd0b2e06b4a5d8d4a81f71bdc37c91bb018a002c03680030e8a1bd43a082bb01f6394c072812f1aae34446949281041e1cca097c00b01ca1d04001874505761bdc37a812f07423422097c06d049a002c07286f5158d046e37a8289170103ee0818003030e03446b18d8f1a32092491a9141238503463a186f70e8a1be41f690e703550316005806d086e01fc03987430dee1d1437c80c519ee0fb46f9848721ce06ac06840738c7e1b8436f82e30c6601ca062c0c500da000c677800b19d209242258437027e042c31f87430e7203ec07c96cd2322137c06e818704fe165c67285bb102a073467940fb818a10dc67a800b19d2000c677806d0dee1bd467080d1030e470c3d590fb00b23d7a068cce9000633bc67082890e821d1415d86f70df246ec37a8e5301ca1ccc67140c5886e33d41f384a5027e002c674800319de01fc0368477092e3384a1d87ab0f4e43ec42292ed1ebe119468085ff0cae0b8c36040af80e601b203fc06d0c7e1bdc37086df0dea01fa036c44b0dc21b7c37286e3026a046c09780d10016031421b844d00d9022612382fc80db000c6ca8d6b1b6a091c075803f00da1e6c3ce88470f7e43743d48f5f2da636f46bf8f29015e0b846b580031b2a1d143a081f5011203e46a982bb1a424bac8e1818b1a7d022604482f3245223046e58d3b06de34fa062c43701f6002c6b585ff01a21d0c01584d71be2591406291e923ee457a07dc5ff01f504fe37086df0dca1b8c09ac4b1096a406a097c44d19fd046e2268dc6815f361c32b80ae8223091c3b5943a8207000c07580e11a2103fe3a186e32d0503ee37b86f50ca9034621b844d001635ac6d68db519fe00fc0018d95048e0b0c3a186f70e8a1ce437c87411aa606cc07d84a51b7a37cc1f684871a42439c068820881f733fc0018d9501d61b1a062cd811de102760018245048633ba042c607199901ce37b820a80b317fc965401b8bc20862009ce91069d002e02b80030dee1d1437c87410432162c929841d092e0d82001c00300360224016808526aa4d02001c00b06a2351400987450e720f7419e8d370362000c37b81970bfe187c3128da71b3204fc2288d9e80871bd404940138026002c00186f7032d004e00580030e861b8436f86e50e8a1ce407d83dd0086112422d845d0c7a402c009834b1b3e36646d1814d0a1e0272021c0fb0bfe002c02180c50192))) (q (ReplayFast.packedGroup 6 0x4e00d80130246066a00dc1230082057c1104013836a057c65f81230026057c01f817102be2a9c2ae82608027057c5e281230036073c0af8015224a234c40e8aa703925b8cb4690730efe30cc63181210025073e00a9125070a06240e4c15f154e0d6c5fd41bd86b62e9200dc1230036057c55388ff0036048c0af8aa70ab2005489288d302e2318c5e290032669048e0918b7d037a048c0da801502be071e5e2912511a620a440e92ad00522ad20dec0b9024606d479d8015224a234c40e815f06d20624af08b70836b002c0af8cc682471c5401e812300c6234c414881d005206240bf8faa8247002c0af8cc7036a39641c4806311a620a440e801502be159c61981232a3206242ad81708377057c2f7418982be2f12048c09106bd006e0af8ca68017002c0dd815f1e96329a005cf4b002e06f4005801b040206ec03188d3103a062412f41bd802e002c00d8711144d002e0dd8017001606f4514400b86220ee4b7a96a702f6456c0058216837b080400b806311a6207478b825e8377005c0b38041037610540228201031206f41558016837b018c469881d051e165c00a936514a60bc20c4d6f5031106ee0b381bb037a005c020806311a613c400a815f02e22f141578b0b1cb106f603188d3105220740af8557077a30cc0148bc48377057c00b806311a613c40b881b9881208c20dac15f17f5059e0b38715007a06ce38880170366289c02241b3882a005a0d6c56702fe06b2040c081155906b61c1842923cd064634b82b303220ae204ec09d028506a609081aa8347154c05780708223103408841a184d20d32074c78101d1067e8178250833710240e44197a0c6080402c4195810a08720c7c19f2ccd062e00a90b682e305c40038c63007f5c0418884091cb230cc0c58713111a331400a803f0ad214ac2739025090223242ea403f807e32220c5c409186639646448cbd03160814663817505064e24653418b997a30cc72c8c89198a005403188d311a222c4817803f19320634663403f8e5a329c2ab91b8800f05c41c08311081e00fc62c800718d617245118c75002a018c00b86ff11a623644688c77245622c4453902f11ca55e4974860f071a1a24470866b0afd001eb80831125e6068c004840b18ea3abc3fd811d000d00fe207803f18ea00242078c6b07020c4463a8063002e234c4688c77116240bc974840b20ad06262fb800a830f0e04ae08f1e82e332fc2078c6e82d35c04188821f25e50046446801082cb1cd4342861702521fcc100822e8023177cb808011251a057e03188d3002a04c405c401180221b5c8a1809f2019057634e856b015d05660948b508053448483982010051000e001836682af000c4914153800607920a7c0030f9d05360018a5a8297000c3174143800626a20a0c003125904fe0018b448277000c7a0413580064fa2097c0030c41049e0018a108237000c34041118006050a081c003291103fe00183ce81f7000c2c340f980064632077c0031db903ae001953a81d3000c82840d580062d6a068c0032aad031600189188187000c94940af800641b2052c0032665027600192f48113000c83740858006418203fc0030e9901e600186f280e71a5cb8086d704d6088c748921080db428caa0406bac3622e2032c127067d017eb1e80b880bb081c1768ab120a9016e89288dd1086234481788d31052599c8499033280e44e403a81bb059603bc25787b280b33ce457e403f8ca61c3429a402b8006065200dc41501c9004e81f83b28017000c1c083110e2212340e986f28007000c28f800b0e861ce437a86f91d4e4552001c00b08aa016c37a8dc70dee4b2c00980031b26371c00586e10dbe18d402e8d67049202e2009c00b08aa006c009800b007e1d043a2815902be054c3a187390412371c69d8deb1b95006e31f800b00361bdc02e86e10dbe1bd4965843d0c71004e005803f0e821d1400d86f704320124929800306c2054c07a934d00ba1b7c3728012803700fc005815f001610f402c802b0036002c22a8dc68037006c01f80030dea18fc02f806d1b26359c032824906560d440358ade80db016402f802b824200fc00587430e723a9c01581531d25017e21e800a80b300fc02c805e80cb35ec6e386e10dbe1bd46d886390109017e005815f00bd016628f803f00161d0c39c81591a463a9c015401b81fe0164032812100c6234c40e803f06a2002c03c815302be1a842ba8015216e130c37c80170dbe1b943a287391d220d3c02e82e301ba39ac0e394e501ca1fa41c7806b003637b4a86406b800636ac6c983c71a9d019600a805b007e01b469780590aea1be400b86a100161d0c3a287390e82082485b845b0b822f8a02dc05b007d017e0ac8d2e80b3016401f800b00da019422d84590886017c00a8dcb1b8e36d4287831a80bf1d0c37b87450e721bd437c87411a5e082402f86472461019601f800b02be01640328d4d00d501b60ac800a80d71be481640658016115412d405b82be002a02cc03f00161d0c39c815f0b7500fe005803f00b2016c2238da50006362400586f70dc21b7c37a92cb017218e4124805d1ab5016e02c8da50006362400586f50df2367c918802b04860dcc6ad405988aa002a01fc00b08a600fc3a187390b8100fe227800a8037148c18d400b8dea024c02d803f0bfe006c00580030dee) (q (ReplayFast.packedGroup 6 0x2c34b80090026005c0aa803901ca080447c801726da234c9b28baa8073102c009401b81324db2009c013002e102403188d3103a001c009800b1bf6039486881888027004c003815f00c600bc46981b902be004c003800b0d2e068c00d8aab14fe25cc546401b80c6234c438881d005e00540af801b174a448410080e502ba08a200dc15f0d765a345d9401382be005401c801b00262aac633919b022d006e03188d310e2057c00d803f14aa1aec5d9403f80c6006c469881d02be41ccb468a0700b6298201cc06311a620740af803900da01d401f8b8e80eb018c0af805b06b62f1202dc06311a6207400a800b04fe001c32b80b902be247452a91210406016a036c15f179200fe16491208073057c6638013800e002c36b838d070209ac03188dd1086057c34b8a4d0d42451c2f082e707922fea005c00b001f018c469881d000e02e40af8715007a2dc401795e11789002e00385cd001206cc2f1800b0172081c03188d3103a0c8c0d9831d0daa235400a840f15de07eca8c816f255204a453a400b801202e4005810916f2292420a820120ea0564a84400b801629245b488ff081e2d42005c0e50402002405c8b79149241d4469881d064604849cb81588013004c7a58009001e00e4009800b000e4edc007831506260c24378806311a620742b0831d040203940a9839b052a0c7c09080b48037057c6338be9037a29fa009c0070026002c2e9822b0de20ff420681428027002401c800b0622018c469881d0012057c009817704020892009c00b062200240af806311a6004c1188389000e1a5c38a87810269004e005831100c6234c004815f000e1a5c18a83130612005cb59907704a6006c5e2823110520d940b6897f1da1002e004800b002600e638a857b0079004e2048017001f001c03188d1205e00240af800f0d42331ca0585750026135c2df40138012102400b815f00c6234481780070ba60e643508cc722a6502a005c007001600fc009800902be00e47e5403f802a00240af87350072005c0dd8e4a8027001c2e9871300d6004c01cc257000d004e0048013000e174c389807909c2018c46980390d2e018c46988290ba6057c2b080af007e01a43508bc500ea2fea01fc561015e057c1298bc506160d7c5fd401b853e0e240724013800e174c389806311a600240af801304ae01c4629801b00d600fc086406b870207dc13580ea807f001c2e9871300f2138403188d310e200240af80390af213e46234039802e00240af887109f2319a00dc0070026002403185d30e2601e434b8257002e13bc00d85490a82057c959869711a240bc4698cc728161a848a38fad04620e24026401b91a240bc0af92510d42502c6634013800e002e38993b70ba6068408840078036004c0048007007e00e4970933b0746004c1a88173001601068ef83d880171c5404080e4800f001c020806c800f018c469800700e2002c5e8806b002622e482b8419103a2eac4e391210402002401c80b3002501b605c800b0026001c01c806311a600fc00a811717a22074038806d0d32296489095e1040229241c2841923420024059c2850b9e0d440a4827880db051445c403f8072002c003801300e22df45e8806311a62074205804504020a3c45c40398e2a002c00380130f0200e434d803f05ea01b409f806311a622e42b280c317a101b634d80450402018c469936505ba154c0618a52807f00e403188d3103a001c009800b007e102c0228201051d00fe38a878102be0e040b8803f03fe1a2438a878100da4a64615406d89e2005429392990b6900fe65988ff03fe2aca01cc007017201b40918a21007e00e4b0d8a05031602cc1b481e71491062e03188dd1086005462d8075212619645bd403f824600fcaf741238026005403680072a32103c038406d800e018c469881d0016004c05c95f703b601b409188b9027f1054038406dabee018c469804504020b740228201168e01b462140078026102c00341238daa1cb4af98b7e800f004c005800718864c6c02282010082587c2078dd080db018c469880523e22074890832302422ae49f88bd4800f001c0368013081e1bf4395801508162bbc8ce40078026001c34d8091870a04fa003c06d000e048c39a818b01223b4ca7e8bb68123005489288d310522074b46830b15660244532418b802601b400a912511ba210c4698829103a062c0c6801303363e62091c01300da001c00a912511ba210c4698829103a1bf439591290246062c2af818d173a066e20a8baa831b093c74c8be8831729641278a8482471bf4395801522524494469882925ae2acc5328a59215e599c03a909309ea197c1ae4007802601b400a912511a240bc46988b10e56057c004800702464b5c559818d155d048e009815f000e01b439a828b12e62a4a036c0150026048c022819b04024ab40da801302460114100801503364ab40c584dd09aa1a6c1c48f3b234a103c2b6912511a601040e48311201a01b42bf8121054206aa0c5c19b00263cec2078123008a0804005801500124ab40da818a8393493ca61418b8082005489288d30e5616fc2ba9427031648ac036812127e22e744db91f8836b005489288d3103a3e6419181211c99066e09180150026011410092ad224a2354395801b035a2e74927816f1659048e2058012807f1054009401b881e) (ReplayFast.packedGroup 6 0x3c9442f85751dc6120a058c0ab09ce151401f85bf0ab64662055c72b1e9601b2047c08f05fe0444689901280cb101c032409b88120262049c0810bbe195c27881710106059c059806d0e5a195c0318aa1082a00e439b405d80ba1a4c00640678ace04fc01c80b300ce094c13580630ac61584388873d010601e41c6876f0aea00fcb468823112e01d48aa968880f3050c39140658e220192033c039027e04f43a580670b9a0642033c13d027e0854388803923fa173405b854108e60196763807880bb026c02e801b04e1017600d803d00ca009c017805c80cb04bc04d405d80361a7c006404d89ce21bc2a885892549009e39d801b0d2a009a011c05d017100360bf83bd0ace003406080cb019a033c011812f13a1003600683830ace48e4095804d023e00da02dc6ed0dde270c2a8400d816202fc1c1856700360034a5685510de2069c1bb837b20f22b2407b80f51bc2006c840812f007a04bc1de801b00b603c4088809300ce3d8a006c0b1017e04bc1c18567077a006c006854d1982069c02680c306f6019476180c708da02aa061c3832516422c2368ea91d71003605880bf0ace006c1c184ed08ea422c00681a6817f0e0c2b383bd003616242a694ad0de2118423884b9097a0ddc04080172ba20e3407c81532b6a01b2058c567077a006c1b480b108e252b42a884c3253502c62b3801b06d248e41c1812b009a2f84761803706f64dcc82f8ac88137006c01e407d802a006e1c1951102fe02c42b68383034e02c479d80230ada0e0c050809b017e162403e858d003501f6058856d1e76008c05080bf013601f205fd3730a9a13b41a9407d81621624564807c816305fc5b785670f02030c2b3817f070601f415281a680fb05fc90b406587060dec1bc81cd25c9016e1c1817f0de21ba41b490791e964c9a009c74f00c6056450580b2802300fc0038075033a02d4008814300f90046003819d00220d4403892cb0e26004c14d813500b3418c0314013802200fc8aa807116fa016c0314011a2aa001c01e92cb0276018c1c080650246004402c82e7002501969658713007a04ec031831101d201c401f8007017e04a404180590132490c05884e1040205fc2b380d10a9a1544032962c81d31cb404085d300d5016601e805901d104ee01e8071007e016e185805b26c204ce09092df0285016601e8071007e4b2c099806300b61a7402c820120c60394237907680b71cbc003813d20c6231c106887327f2016a099c3892a2101fe099815d2596054c0038005026a01fa099c007027a02e40a98005038901fe2e2827b00290016099800507b6050a002c1212cf221ac1c3856d0efe00141e89036800b0f8c03f80f7055a0012099c12120620bda085c63f02d610442078007033a062c09d800708960ffc21b810b0c6e066c0b3806d0e5602c2085c10b0c7e08b4099419b800e1024091413b8812062c207844b086e04f40aa863f09ce158c2858121034604ec0bf952100c504ee273844b0ac6142c31f818b081210dc20781a108220ffc244813d0346043c09081550132137cb5f9323021606a49688ec322860e0409d8f2906c6066a0d1c56309ce21bc2a881a3265106a604184c7002a06fc935885f02da527c2a8806d03475aa479441a1831618fc25884b5096612dc38986330dda066e2b1854a831b0834003418b8316103c965418b8c7e05aa0c4c46f0aca48642a8854b00623b5a0bdc01f10210196b80806482ef1a541cf416f8a4205ba0a5c0ef029500762aa801c82eb1d3c8c1416f8aaa1b720b3c16f0812059a0b7c0990abe020a0b3c03f0aba020a0b2c4f3136645b435f4085810a54120afc643046d001e0038cc482b3001c0e04155800e25b20a9c0071999051600395d48287001ca75413f800e3a2209ec007114104d600392028247001c90f4117800e2f5a088c00709a504360038eac8213001c86740f1800e1fc2075c00719ad0396003928c816f001c50c40b5800e3272059c007180902660038c408107001c55b4081800e334a03ac007196d01b60038cd880c7001c5e9405b800e2c12022c007150d00fe0038c748073001cb434027800e09b4ac18cc48037520c06e4017800e0b3200ac0071701004e0038c75180a32dc0ee8165156d003e1b89534801705d465e4009862201e2003c007001e002c00980090816011410981d12bb20752009c017004e005400980090816011410092ad1755005e004840b008a080400b801317aa448441288dd00c5005603188d3103a0024005800f081601141008389000e005c00a856d07be43b415081a906450056004806311a62074009840b008a080405b4009802a003c00b8013001600240af87152596071c66340158016159c0af80130016003c1c4801700121c549658cc7178a2fec9b683930f2a234a007c00f002e004c00381090b56004c08482010036005407880170026493c9568dd08037103c0074017802e22040054013800e004c6fd81670027001c0098109001647440d6401380160e0c004800706225c0c01c801b002500e638a8007005e0e9a00dc26b00ca4accae0817b1e9e015c09e4013800e00bc1d4400b8026103c003800b0d2e0024009801702aa00e40728201007e163c00d403f802e0024497800700161a5c0098155007203941008083007e209455288dd0a46191438c403f800e)))) (q (q (ReplayFast.packedGroup 6 0x20dc008c0170e2600a400881fc805302e401480390d321a6c0aa81170d0a1cdc41280632bc2005201cc0290d0a00740aa80388053003401484e7007d010e20884e8805300740148553027a00e601c8058807f005c062800d007e022c743403f802e03141a880290e26003464a8013112a3d442618081020654142478039831a02e2014c017001a172c203841b09ce03bc04396ed10dd0076204800c802f005c207800c802f00349658017003615bc093804302a6001c2e2801b001a15bc09381350bd22294412912109b6018a00bc06d0e5601fc9658007001a01d405c81390135004e06b90a6801b005c014837f001a3cd4036400d803a00a4006803900ea01c401f80130e5623a443a80b502864b62014c063007e00a4041872f00263bba014c0630e5e00e4038801d00261cdc4128831005200e4022800700c601c4009814520c50116205801c807300742c98016803b02e401c8017007e02642ad8013003601b43958737104a011479d8075003a02d2022c03f002e020cb46801100c500e601f80990ab6004c00d806d0e561cdc4128017002a081caf0832300c6050c0028270802f005c0a1803f02ce004c4bc4027809e00f2011c3930e561cdc41288310af9005e009801700da006c01c800d00c6065c011400d804e0032011c01700da00e4009906303c2005200bc0b30e9e1cac01f80130046018c0ac80450132156c474952110ea005c033404580c6282c02f801480471cac03e800d07060c4401380990ab6008a01ccf4b00e1004e009813f00a200fc00980b5008a004c029806d0e0a0144027806301660e4c01c813d0b9a026402e872320e6094c40d909100d1017600b8142808b014c0278063016601b403a8e67008901460098039027a1a1404881df00c60144100830b063a208c43a803f0e6a0192028c013007204f40ef80630d0a024403a805300da00fc39a87310616014483581530e0602d48aa816f024a1824368405180261a14048807500a601b42bc80b4808b042402980390f02020c2b381408057014403140138026102c0038687010204d402e8013081600fc09a8f4b00ea02d409985048027102c09a806d00a2018c009840b026a02d401f80070d0e020403a9155008a15e4237802a80a30044027402b8e6a06dc263909e8027102c0038687010211bc2b280b50e0a04d401f8685015e00ac059801300c60e4c04180510d421d5455e88f480a31a1433f825300f1011603a8045007d00ae0278777005501160a18504803701142cb801b0e5e014c0aa88c710e60144033c03f00cb02d48aa93f880a301142cb801b02aa014c397830b0ba2425a022cf4b00e9006e00d80630132136c0228f4b00a1011602282ff002a02e404182072026023c0568d58808b136c088401b80ba018c008801b02ce014c0228f4b13e605b4aee8083021a064a022c5d1003602040a189f302da006c02981670e5a3d2c39b882511d221d4a63804480bb37ec0314053827a00e409f805303be018a029c13f0d0a014c04485670ac6020c02e803e80a7019c7a5807500a60192033c067027e00e409e80b7024201ac041812900c901ae1c483292cc206ac0be817925820284957914701c5019609e803f09ce106c01c813d0b9a02dc032405d82523d2c03a80538a0a02d2028c05d00360da2020c5e103da40d2008c381059e00bc020805100a63cd40084053859e0e04b81805280a30b3c1c0970300a2014e2c8802080a301040b492e104ce5412020c351059e0e8c9708263005e1b341c0970300820082008c04f0e264b848ef82010036099c1d1831101d6059c1c0850106a20d240a48051042a001c07280110d5101464b184ed029d0086027802103022dba010c04f00360e0402880c701b60be41d28263025a51bc1598e9d05621bc43a380a9004211d42a580530b2901461c0804f00a214040278091053a4b82029c77f27d50146188804f0036059c1c0806d0e5600bc040808300ea0144003869b00a600e446693a3116a23d4974906b02a5014e34d83810aca1014409805301fe40049e882670155014e2b283810576028c04f818309de0374234855080a302d400d81670e56013c04180810d0e4e8c47a8737104a1d5c1c6900104ce02e41068323223a050a022c04517d2436c62c404f81260c44959804f067e0144087805300d50146049804f228609ac1c095c1067e1b5c18892b30d2e0234028832f14da3bac2a4808480a3024c027914304d60e04ae0947f02c2024c027833f06224acc08a805700d5013e0288093009e0c44959826b0702570434b836d00d6047408a809d04f23d3a035c311256609ac1c095c10d2e0db44c1841f1e9e152404e404f81260c44959869706da060c188826b0dae0cbc34b806b1306013c0c34093811a039407580070036059c463819926610236046803f0126006c0808082815710640c180368127077c2058038811b006c0ef8092802f0014090856d016e11dc7a5801700ba018c0ac80ab03560694046817902fa04fc09e9661014243b4132826901ba3b4401b858909da152a055c477016602ac1c48a1f002a04fc01f855b240a418c82a88312cc5005e0028f4b0102005c0468389143e0e0c00a803f00c60c2c2ad81591d35023600280b3024215b40d581a5011a05fc031816d1e9601b42b680ab016220e401f855b2b36) (q (ReplayFast.packedGroup 6 0x3fa435e866f2752224c012408f80ca005401480770062000403080d700263ffc7f486bd0cde4ea44498dd70cae3e7c7ec81e90ffa3c3c032805301aa5254a578347005e00cc0c283130e7e00e448085e1241601c404180810a264882018c0650062004c1718ffe806300a499d8239003e00c401a8053005e00cc39d80271bee3fb4b168ffe8057019400a8029009a01d40158076811b004c1708fd8805700a4003802b011501fe7fe8039043201fc4d08f6c8117019479b8f33002612ec00ec211003a1652015c0b90d4200a403280150b4e32e463f802b195e44bc00b850d078e09d4304860d228e272c00083090616591493d8bbc80ef3ed47dd84bb265202241088595000e3cac7df8fb103960b441138ec480eb013400a850f00ba3cac2ce8c7e80bb00a402680150a1e3244041805d000e01a62cd8c7e80bb00a40328c270d8a0164000815b0c1a116c04b80b880b34cec9968053206a00ba026c04d000e1134034404d802a01342d38f30809f00e420e404d9e6202e47d9802b05d609d44f389ed01e60194174804d1fc2417c748805d1fca014c0398033007e44ba026c4a100ee4542024c50f0105005600a8029807e016200ac065002a3fdc82f8013011201347fd80b900923e74027802900ea3f9c028866119a9013e03280151fee417c009804d01123fec05c80491f3a3ee402782ed00ea3f9c047866116f6022c0298ff9005e40d4996808c80933ee499d80012c9a4134302804903de4bec7fc408fa55e014499d964d209a0124a68407580ca12ec93440518cfe1a0c39d86e7005d013e03280151fee417c009804d01123fec05c8da1008600ac04586a31ff2011403a8051007204e4027407588de1a5422a867f2676593200ec1cb00e90056032801d19220054667401d81163fe400e80b900ca009c033808d88aa5932013c06526760ed4171805303f2009439d802e803b15d40328ffb011a3f7c069801d1fae1a8cb22833d03f2014c764802f0a2e1cec1198c96803b022c7fc8039003a1cec013401d80ca0074013c053005d007639f933b003a009c99c8040811b022c21d8ff8811718fc043408980264b32043c053006500b6018802d003e260c139867c802300440b24005817a0012042c0110f5d020e0088a72801f004400740818022076a03fc011154501f60088a6c80f70044899407994ce001203ac2b5000901b600891a480d700445754069adee0012033c0111bb5019682c800480c70044a99405f80221d8202ec0112151016682d800480ab14ec00240538e1a0012028c01117b9013e0088bfa809b0044182404580222ffa021c01117f900fe3288004807b004417f40398ca60012019c727000900be3928004805700445fc40298022301a011c3550009001e00280290ca600bc7b4853b20b202e4003820d198d001e05c802f1ed208340028011017214ec82c80290ca619440178f6900663fd4005820717f62dc48a380231f6e51bc11d800700020e4cb228fd48047001400880290ca600bc7b4820716e21a5c5fd8651004605b4173943d031e0004003802b030d00ce0028011017214ec82c80290ca619440178f690d7a376c7db823b1546000434b83b503f208ca014c0291fe500be0028801000a20ac00280291fe6194c011870d005e3fc402b8545032900be00280110a763fbc0148ff30ca6162c017850f1fba112421a80db14da4cb47db95cf017100be0028011004614ec38687250e763fbc0148ff30ca652449c48219040205b46ce8bf10172454c64f8c7f29c6166409c9547176e307c64b846f081a107a014d7050009008e002853b00f60014008865300463da401482ff13663edc4d08a4a805700447b4823b050e0b4c7db4029804602e4014800108aa0a1a014c005004614ec4008029004e1cfc3868724805300140118f690ca614ec82c88010d2e1af47fa820d0015009e008811280470014329934d0b16524410c805706a600dc0f181ef03da3e6c22a80b9000a004413f853b20b23c2c70495cf1f6e44cc154913f1ce23f54070803b04b21ffc03740218022076c019401d802208640a381db05fe3d7200dc0431d0d005e3818705192100562bc8cae80230954002400d996632e40af8ca6800f02e41068bc4800b0034207801d027a00540138021005e01d400b801b0e56238c817800d0ac600141c48022800b003427383ff0a560ecc00d801707260014008804f0e56007400390bb0d2e00ac0858e37005202d2017c0050022013c031801700361cac471902f064202d2013c01d004e0552015c73711c64d44418819e804f00440028027003600ac03180170726007409e8007001a02d40a294e3266205b447b8028805700340158011022e007409e81670e6e210c412808300da005c00e813d0022045c471910b1d32018a015c571026e20e429681051db6070c2a28163089e16fa014c7050f0e426a010c0110055006e008806c802f00140594015807a00160028011803a006a002c005005e0034008877f000a0dfc00a8ba309ce15a429583ff09020134043818100423adc76181ef20020e941484015802200342b4800501f60bdc2078494800b0034008803f002e174c01c8117001a139c0088005002a00a405c81670312081c09f9432807f14b402a4039801a00442b480050676041c0408007017208349854029801a) (ReplayFast.packedGroup 5 0x3ffc03984b5097600a40208e5900f2008400b807124410106029803b806610240db840d08aa09f201bc053004200a400b8003071a426c47a8065001202140648033007218fc01d84d1006e01cc920403b80a6002403e80c9006600e4014863f00f2005401f800100420194018802b000e00ec039803782ea04c4005400380a600bc004807d01b600cc01c873f0e7601e401f9495295e05cc00181030cf60036230846b005500260298033001a1134004400d80a611540194009801a00240298033007200a4017873f0e7600fc03291e90f6e52bc0014009801a014c0198039007e00248a380b92a0a37f2004c00d0082014c0198039005200bc39d873f00da012c00484e7017200a403c8015007e0004032809700b20112004c053029a000c05285dd006e00240bd4041805200fc0208434801b014c014802f0e7a01e4032807b0b2a003470a83f50869003603c806500a600bc03d85950052019c003803300721cec39f806d002a00fc00080b900864fd404a859b02a208f42c5949100ae51e47638df7068e0e34006404380a600cc01c8029197a0b9c0148053006618fc03c8015008632bc09886b8809700fc020c0b913e237f401c858a807f012c01f807b00fa373a01fc03f00a600bc39f873b006600e4020403f80a600fc019404b80a600bc019873b0e7e012c01fc03f2675012e15c82b7007e4ce2010c08700520194667806500f200e431f80610172331c65c8c9f041a148463b840900420c0c027804a80c301e400a40598002018c04b402180ca02e4003806b184e00a436280610042016400080870882116c04b8ccf00c7025430693de806300a4035804d0056183423080310a1e3242030c039010d00860328219028e0082027c5a10029011e01c920b0c7e019400080290952011c02683e70c1a109c424885508ce118c32b872d0cba11e49a8800a808f00e42248046808b32440f88521245500d60148239003e00d40fc8053029600cc273804e80771a8424e8461005201947dd80f3058a02e40308001267600eca288f9f00a2023466a8a09008a0e5c1c982ed01da43a412e4061817218141208ffd08aa3832018c02900ca4ca46138fbb0d8a3ffc01d8031000100ee7ff8fbb00ca4cec02c932d28a201440408f6d02ea081c5bd40318c0a11347fe402b809a0184014801500ca01d403b802b2652309c2448fe901223b9c3908a63058a037c07e8e731c1a022c01d806f0f36445c0738119036206bc7ec8ecb001e018c19e8f9f06b238cc000402b80ca0054014804d00ea01dc00380f3093e00ac01880010582023c04880891fda12ec0458595044e072c76740919ffe))) (q (ReplayFast.packedGroup 4 0x19435e80d90192036c067863f005e1cf40108017098a15d400280090812139c76d919480131cac0389221118e05d4005908f0031001603c800100a600cc01c94f3005e1cfc39e873b007a001c45b8005071a434c0158009006a011a004c0010432008439580111ee1000e06d800100a600cc017873d0e76019401e800306220024006802709860d1c00d8025001e153a00dc053098600bc39e90a0801b0c4406d8053005e1cfc39e873b00ca00b411c83470cf60144007805a801301e4006400381b6014c017873b00f2000401e8003120605dc230802a800701940428053005e1cec0198001004e12f4a57817302350006010872b00ca00fc0298079000200bc0198015005200e400b800901b2126c03e80030d4212dc26084c30d7a001c32b801b005601341f3801f0ea63eec47b82c10062143401b805f068e0c2445f860b03d6029c2134037a2ba51bc2ed950480630f9c9928424803f143c034401b80a6000c00484bd096e00ea001c053001200cc00185750036134421d84690989006e0018575001201f403c8015007e000400d802b00ba11847df80310989006e029843b0065000e029803308760024029802f0e761cfc036873d006e3ffc25a84bb0082000c00d888109ce007c0ab400380a600cc01c8009019201940018085006e) (q (ReplayFast.packedGroup 2 0x37645728f6c800f000401e40038052000a002c001043200f405d80831eb1000e0298033087600040298033007218fc03c803d000e000c002800900fe3eea004c07900ca004c00e40058002086400a803d0b3613cc7b280491eb1000e03c8001007a000c23084690055000e0008053006600e400194f300f2) (ReplayFast.packedGroup 1 0x11805500f2019400380030002005404380390882116c10c80b9000a07cc7b285150a1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40007 : (runProg 6 (evenMask 217) (s40007,get4 s40007 0) p40007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h100 h107 h109 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R Z7768 u28 28),(R u1 Z3 1)⟩,⟨Z864,(R (R Z4698 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 (R u98 Z1741 98) 100),Z5648,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2616,Z6836,Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨(R Z1945 u34 34),(R Z5800 u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2770 u125 125),Z7032,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z3919,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5161 u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6026,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u57 Z3021 57),(R Z7333 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4411 u56 56) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u126 Z1535 126),(R (R Z5310 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2418,Z6446,Z2418,Z2418⟩,⟨(R Z3315 u120 120),(R Z7588 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3568,Z7839,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4730,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1779,(R Z5723 u107 107),Z1779,Z1779⟩,⟨Z2647,(R Z6886 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5816 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z7081 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2243,Z6094,Z2243,Z2243⟩,⟨Z3118,(R Z7398 u80 80),Z3118,Z3118⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4541 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1579 u27 27),(R Z5542 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2465,(R Z6555 u28 28),Z2465,Z2465⟩,⟨Z3355,(R Z7650 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z4930,Z976,Z976⟩,⟨(R u100 Z1850 100),(R (R Z5750 u56 56) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2668,Z6918,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z3824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5066 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5858,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2874 u120 120),Z7224,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4176 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1386 91),Z5262,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u109 Z2326 109),(R Z6294 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3204 126),(R Z7472 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4577 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1598 91),Z5571,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2506 u80 80),Z6678,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,Z4985,Z1050,Z1050⟩,⟨Z1871,Z5775,Z1871,Z1871⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5138 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z7285,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4248,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1470 u30 30),(R Z5284 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6374,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3246,Z7520,Z3246,Z3246⟩⟩,⟨⟨(R Z783 u12 12),(R Z4614 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1657 u80 80),(R Z5608 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2564,(R Z6779 u80 80),Z2564,Z2564⟩,⟨Z3470,(R Z7751 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7792,(R u1 Z7 1)⟩,⟨Z877,(R (R Z4709 u56 56) u120 120),Z877,Z877⟩,⟨(R u100 (R u98 Z1749 98) 100),(R Z5708 u107 107),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2625,(R Z6843 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3752,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5020,Z1088,Z1088⟩,⟨Z1952,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1952,Z1952⟩,⟨(R u62 Z2780 62),Z7056,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5172 u84 84),Z1235,Z1235⟩,⟨(R u98 Z2180 98),Z6046,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u121 Z3045 121),(R Z7356 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z653,Z4431,Z653,Z653⟩,⟨(R u126 Z1546 126),Z5511,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u109 Z2429 109),(R Z6494 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3322,(R Z7593 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u27 27),(R Z4910 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1789 u36 36),Z5734,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6890,Z2652,Z2652⟩⟩,⟨⟨Z295,Z3793,Z295,Z295⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u56 56),Z7126,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4111 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1370 91),(R Z5226 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6126,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3123,(R Z7420 u80 80),Z3123,Z3123⟩⟩,⟨⟨Z703,Z4546,Z703,Z703⟩,⟨Z1583,Z5547,Z1583,Z1583⟩,⟨(R Z2475 u64 64),Z6574,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3373,Z7674,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R (R Z4934 u56 56) u120 120),Z983,Z983⟩,⟨(R u100 Z1854 100),(R Z5756 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6926,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3835,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5072 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,(R (R Z5863 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u57 Z2938 57),(R Z7253 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1390 91),(R Z5268 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2339 109),(R Z6322 u80 80),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 Z3208 126),(R Z7485 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4582,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5576,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6695,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,Z7721,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3692,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5002,Z1056,Z1056⟩,⟨(R u109 Z1899 109),Z5779,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2744,Z6986,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7292,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4379,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1476,(R (R Z5295 u56 56) u120 120),Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6390,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3257,(R Z7526 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4662 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),(R (R Z5614 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2582 u58 58),Z6793,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3495,(R Z7756 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7825,(R u1 Z15 1)⟩,⟨Z887,Z4714,Z887,Z887⟩,⟨(R u100 (R u98 Z1753 98) 100),Z5713,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2635,(R Z6847 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z268,Z3757,Z268,Z268⟩,⟨(R Z1098 u30 30),(R Z5025 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z1957 98),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 Z2792 62),Z7066,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4079,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5177 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7360 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z665,(R (R Z4459 u56 56) u120 120),Z665,Z665⟩,⟨Z1556,Z5519,Z1556,Z1556⟩,⟨Z2437,Z6514,Z2437,Z2437⟩,⟨Z3327,Z7602,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u27 27),(R Z4915 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u100 Z1794 100),Z5739,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1123,Z5050,Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z5846,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7165,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z470 76),Z4119,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1375 91),Z5236,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6162,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u62 Z3181 62),(R (R Z7446 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4554 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1588,(R Z5552 u107 107),Z1588,Z1588⟩,⟨Z2482,Z6638,Z2482,Z2482⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3651,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z996 u28 28),(R Z4970 u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z5760 u107 107),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R u100 Z2700 100),(R Z6933 u80 80),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z327 71),Z3858,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z5868,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2942 57),Z7261,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4199,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5274 u56 56) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6338 u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3231,Z7499,Z3231,Z3231⟩⟩,⟨⟨Z762,(R Z4596 u107 107),Z762,Z762⟩,⟨Z1637,Z5583,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3449,Z7728,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3708,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1064,Z5007,Z1064,Z1064⟩,⟨(R u109 Z1911 109),Z5784,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2749,(R Z6996 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R Z5150 u84 84),Z1203,Z1203⟩,⟨Z2136,(R Z5990 u28 28),Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z7298 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z623 u45 45),Z4384,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1487,(R (R Z5300 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z6410 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3261 u125 125),(R Z7530 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2589 98),Z6804,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3503,(R Z7760 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7832,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4724 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1757 98),(R Z5718 u107 107),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2643,Z6879,Z2643,Z2643⟩⟩,⟨⟨Z286,Z3763,Z286,Z286⟩,⟨Z1104,Z5036,Z1104,Z1104⟩,⟨Z1974,(R Z5812 u107 107),Z1974,Z1974⟩,⟨(R u126 Z2815 126),(R Z7070 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4086 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5182 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6078,Z2210,Z2210⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7384,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z678 u30 30),Z4515,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1569,Z5536,Z1569,Z1569⟩,⟨Z2455,(R Z6542 u28 28),Z2455,Z2455⟩,⟨Z3341,Z7641,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R Z966 u84 84),Z4923,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R (R Z5744 u56 56) u120 120),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2663,Z6899,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5055 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R (R Z5851 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,(R Z7198 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z481 76),(R Z4151 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1379 91),(R (R Z5244 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u76 Z2287 76),Z6198,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3200 126),(R (R Z7451 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4566,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1592 91),Z5566,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2502 u80 80),Z6654,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3390,(R Z7693 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z1044,(R (R Z4976 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u100 Z1862 100),(R (R Z5771 u56 56) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2723,(R Z6942 u80 80),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z331 71),Z3862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5120 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2069 100),(R (R Z5872 u56 56) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2946 57),Z7276,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4231,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z6359,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3235 u64 64),(R Z7512 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z778,(R Z4602 u107 107),Z778,Z778⟩,⟨(R Z1653 u80 80),Z5598,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2550 121),(R Z6754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3455,(R Z7738 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3716,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1073,Z5011,Z1073,Z1073⟩,⟨Z1926,Z5788,Z1926,Z1926⟩,⟨Z2764,Z7016,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),Z3885,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R Z5155 u84 84),Z1210,Z1210⟩,⟨(R (R Z2157 u34 34) u58 58),Z6010,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7320,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4394,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1497 u125 125),(R (R Z5304 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨(R u126 Z3294 126),Z7584,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4684 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5635 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u98 Z2602 98),Z6815,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3512,(R Z7764 u28 28),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7780,(R u1 Z4 1)⟩,⟨(R u26 Z866 26),(R (R Z4699 u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u98 Z1743 98),Z5649,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2619,Z6837,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3727,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5017,Z1079,Z1079⟩,⟨(R Z1949 u34 34),(R Z5801 u107 107),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2771 u125 125),Z7051,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u98 Z2171 98),Z6030,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3029 57),Z7337,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4414,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u126 Z1536 126),(R (R Z5311 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2423 u45 45),Z6474,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3318,(R Z7590 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3569,Z7844,(R u65 Z24 65)⟩,⟨Z917,(R Z4904 u84 84),Z917,Z917⟩,⟨Z1782,(R Z5724 u107 107),Z1782,Z1782⟩,⟨Z2648,Z6887,Z2648,Z2648⟩⟩,⟨⟨Z292,Z3782,Z292,Z292⟩,⟨Z1110,Z5041,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,Z7084,Z2836,Z2836⟩⟩,⟨⟨(R u26 Z446 26),Z4105,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨Z3119,(R Z7400 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4542 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u91 Z1580 91),Z5544,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2467,(R Z6558 u28 28),Z2467,Z2467⟩,⟨Z3357,Z7656,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,Z4931,Z977,Z977⟩,⟨(R u100 Z1851 100),(R (R Z5751 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2670,Z6919,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5067 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5859,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2875 u120 120),Z7236,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 Z1387 91),Z5264,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 Z2332 109),(R Z6306 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 Z3205 126),(R Z7475 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4578 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,Z5573,Z1603,Z1603⟩,⟨Z2507,Z6682,Z2507,Z2507⟩,⟨Z3427,Z7703,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z4987,Z1051,Z1051⟩,⟨(R Z1893 u45 45),(R (R Z5776 u56 56) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2740,Z6976,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5139 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7287,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4250,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1471 u30 30),Z5292,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6378,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3254,Z7521,Z3254,Z3254⟩⟩,⟨⟨Z811,(R Z4618 u107 107),Z811,Z811⟩,⟨(R Z1658 u80 80),Z5610,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2567,(R Z6780 u80 80),Z2567,Z2567⟩,⟨Z3471,(R Z7752 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,Z7793,(R u1 Z12 1)⟩,⟨(R u26 Z878 26),(R (R Z4710 u56 56) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u100 (R u98 Z1750 98) 100),Z5710,(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2629,(R Z6844 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3753,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1092,(R Z5022 u107 107),Z1092,Z1092⟩,⟨Z1954,(R Z5805 u107 107),Z1954,Z1954⟩,⟨(R u62 Z2781 62),Z7059,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4066,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5174 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2185,Z6047,Z2185,Z2185⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,(R Z4434 u107 107),Z654,Z654⟩,⟨(R Z1547 u90 90),(R Z5512 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u109 Z2430 109),Z6498,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3323,(R Z7594 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z4911 u84 84),Z940,Z940⟩,⟨(R Z1790 u36 36),(R (R Z5735 u56 56) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z296,Z3795,Z296,Z296⟩,⟨Z1115,Z5046,Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u56 56),Z7143,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4112 u56 56) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u91 Z1372 91),Z5231,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u100 Z2279 100),(R Z6130 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7434 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z704 u80 80),Z4548,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u91 Z1584 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2477 u64 64),Z6586,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3375,Z7676,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z986,Z4935,Z986,Z986⟩,⟨(R u100 (R u98 Z1855 98) 100),(R Z5757 u107 107),(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6928,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3837,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5105 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),Z5865,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2939 57),(R Z7254 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4182 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1391 91),Z5270,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6326 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u126 Z3209 126),Z7490,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4586,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5578 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6702,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3443,Z7723,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,⟨Z1058,(R Z5003 u107 107),Z1058,Z1058⟩,⟨Z1900,(R (R Z5780 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2745,Z6988,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R Z5146 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),(R Z7293 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4380,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1478,Z5296,Z1478,Z1478⟩,⟨(R u126 Z2388 126),Z6394,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3258 u125 125),(R Z7527 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4663 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5616,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2584 u34 34) u58 58),Z6795,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3498,(R Z7757 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7827,(R u1 Z16 1)⟩,⟨Z897,Z4716,Z897,Z897⟩,⟨(R u100 (R u98 Z1754 98) 100),(R (R Z5714 u56 56) u120 120),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2637,Z6853,Z2637,Z2637⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨(R Z1101 u30 30),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1960,(R Z5809 u107 107),Z1960,Z1960⟩,⟨(R u126 Z2803 126),Z7067,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4081,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5178 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2197,Z6059,Z2197,Z2197⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7364,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z675 u30 30),Z4462,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1557,Z5520,Z1557,Z1557⟩,⟨(R u109 Z2441 109),Z6518,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3328,Z7627,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R Z4917 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u100 Z1797 100),(R (R Z5740 u56 56) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2660,Z6896,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1124,(R (R Z5051 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2010 71),(R (R Z5847 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z7168,Z2864,Z2864⟩⟩,⟨⟨Z473,(R Z4136 u84 84),Z473,Z473⟩,⟨(R u91 Z1376 91),(R Z5238 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u76 Z2284 76),Z6178,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3182 62),(R (R Z7447 u28 28) u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4556 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1589,(R Z5553 u107 107),Z1589,Z1589⟩,⟨Z2485,Z6642,Z2485,Z2485⟩,⟨Z3385,(R Z7690 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5768,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R u100 Z2706 100),(R Z6934 u80 80),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5114 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R (R Z5869 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z2943 57),Z7262,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4211,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1427 91),Z5275,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R Z6342 u80 80),Z2348,Z2348⟩,⟨(R Z3232 u64 64),(R Z7502 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z768,(R Z4598 u107 107),Z768,Z768⟩,⟨Z1641,(R (R Z5584 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u121 Z2544 121),(R Z6716 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3451,(R Z7734 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3710,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1067,Z5008,Z1067,Z1067⟩,⟨(R u109 Z1914 109),Z5785,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2757,(R Z6998 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R Z5151 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7301 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4386 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1490,Z5301,Z1490,Z1490⟩,⟨(R u126 Z2394 126),(R Z6411 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3263 u125 125),Z7561,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4681 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5624 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z6807,Z2590,Z2590⟩,⟨Z3505,(R Z7761 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7835,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z4726 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1758 98),(R Z5719 u107 107),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2644,Z6882,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3775,Z287,Z287⟩,⟨Z1105,Z5037,Z1105,Z1105⟩,⟨Z1977,(R Z5813 u107 107),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R Z7073 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4095,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u26 Z1296 26),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7385,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R Z4518 u107 107),Z683,Z683⟩,⟨(R Z1574 u27 27),Z5538,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2459,(R Z6550 u28 28),Z2459,Z2459⟩,⟨Z3351,(R Z7647 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z4926,Z971,Z971⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z5747 u56 56) u120 120),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2664,Z6900,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R Z5060 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z5852,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,(R Z7199 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4155 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1381 91),Z5245,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6226,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z3201 126),(R Z7457 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4567,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,Z5567,Z1594,Z1594⟩,⟨(R Z2503 u80 80),Z6658,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3413,(R Z7694 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z4980,Z1046,Z1046⟩,⟨(R u100 Z1863 100),Z5772,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2729,Z6955,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),Z3863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5121 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z5875,Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z7277,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4242 u56 56) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,(R Z5281 u107 107),Z1461,Z1461⟩,⟨(R u62 Z2365 62),(R Z6362 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3237,Z7515,Z3237,Z3237⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1654,Z5604,Z1654,Z1654⟩,⟨(R u121 Z2551 121),Z6761,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3456,(R Z7739 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3718,Z194,Z194⟩,⟨Z1074,(R Z5012 u107 107),Z1074,Z1074⟩,⟨Z1928,(R Z5796 u107 107),Z1928,Z1928⟩,⟨(R Z2766 u125 125),Z7020,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z5156 u84 84),Z1222,Z1222⟩,⟨(R Z2159 u58 58),Z6014,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z631,Z4399,Z631,Z631⟩,⟨(R Z1498 u125 125),(R (R Z5307 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2408,Z6434,Z2408,Z2408⟩,⟨(R u126 Z3302 126),Z7585,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5640 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u98 Z2605 98),Z6816,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3517,(R Z7765 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z7783,(R u1 Z5 1)⟩,⟨(R u26 Z873 26),Z4702,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u98 Z1744 98),(R (R Z5650 u56 56) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2620,Z6838,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3729,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5018 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1950 u34 34),(R Z5802 u107 107),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2772,Z7054,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),(R Z4050 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5163 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2175,Z6031,Z2175,Z2175⟩,⟨(R u57 Z3030 57),Z7341,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z646,Z4418,Z646,Z646⟩,⟨(R u126 Z1541 126),Z5312,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u45 45),Z6482,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,Z7849,(R u65 Z25 65)⟩,⟨Z921,(R Z4907 u84 84),Z921,Z921⟩,⟨(R Z1787 u36 36),Z5732,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2649,Z6888,Z2649,Z2649⟩⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨Z1112,Z5042,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2837,(R Z7097 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u26 Z450 26),Z4106,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 Z1368 91),(R Z5192 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3120,(R Z7412 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4543 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1581,Z5545,Z1581,Z1581⟩,⟨Z2469,(R Z6562 u28 28),Z2469,Z2469⟩,⟨Z3359,Z7669,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z4932,Z980,Z980⟩,⟨(R u100 Z1852 100),(R Z5754 u107 107),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2675,Z6920,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z320 71),Z3830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,(R (R Z5860 u56 56) u120 120),Z2024,Z2024⟩,⟨(R Z2876 u120 120),(R Z7238 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1388 91),(R (R Z5265 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2334 109),(R (R Z6310 u28 28) u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 Z3206 126),(R Z7483 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4579 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5574 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6690,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,Z7714,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z4988 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨Z2741,Z6978,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5141 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),(R Z5970 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),Z7288,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4251,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1472 u30 30),Z5293,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6382,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3255,(R Z7524 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z814 1),(R Z4619 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5611,Z1659,Z1659⟩,⟨Z2573,(R Z6782 u80 80),Z2573,Z2573⟩,⟨Z3472,(R Z7753 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7819,(R u1 Z13 1)⟩,⟨(R u26 Z879 26),(R (R Z4711 u56 56) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 (R u98 Z1751 98) 100),Z5711,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2632,(R Z6845 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z247,Z3754,Z247,Z247⟩,⟨Z1095,(R Z5023 u107 107),Z1095,Z1095⟩,⟨(R u98 Z1955 98),(R Z5806 u107 107),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u62 Z2789 62),Z7062,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4067,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2191,Z6050,Z2191,Z2191⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7358 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z657,Z4443,Z657,Z657⟩,⟨Z1553,Z5514,Z1553,Z1553⟩,⟨(R u109 Z2431 109),Z6506,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3324,(R Z7595 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u27 27),(R (R Z4912 u84 84) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1791,Z5736,Z1791,Z1791⟩,⟨Z2656,Z6892,Z2656,Z2656⟩⟩,⟨⟨Z298,Z3799,Z298,Z298⟩,⟨Z1118,Z5047,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5843,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,Z7155,Z2851,Z2851⟩⟩,⟨⟨(R Z462 u12 12),Z4114,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1373 91),(R (R Z5232 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u76 Z2281 76),Z6142,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7440 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z705,Z4551,Z705,Z705⟩,⟨(R u91 Z1585 91),Z5549,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2478 u64 64),Z6594,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3380,Z7683,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z4968,Z989,Z989⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2694,Z6930,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z3840,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5108 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5866 u56 56) u120 120),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z2940 57),(R Z7255 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4186 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1392 91),Z5271,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6330 u80 80),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7491 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4587,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5581 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6710,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3445,Z7725,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3696,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1060,Z5005,Z1060,Z1060⟩,⟨(R u109 Z1902 109),Z5782,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2746,Z6990,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z5147 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5982,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2961 121),(R Z7294 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,Z4382,Z599,Z599⟩,⟨Z1484,Z5297,Z1484,Z1484⟩,⟨(R u126 Z2390 126),Z6398,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3259 u125 125),(R Z7528 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4664 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5618 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z6796 u28 28),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3500,(R Z7758 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,Z7828,(R u1 Z17 1)⟩,⟨Z909,(R (R Z4722 u56 56) u120 120),Z909,Z909⟩,⟨(R u98 Z1755 98),Z5715,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2640,Z6866,Z2640,Z2640⟩⟩,⟨⟨Z270,Z3760,Z270,Z270⟩,⟨(R Z1102 u30 30),(R Z5027 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u98 Z1962 98),(R Z5810 u107 107),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u126 Z2806 126),(R Z7068 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z6062 u28 28),Z2198,Z2198⟩,⟨Z3071,Z7377,Z3071,Z3071⟩⟩,⟨⟨(R Z676 u30 30),Z4466,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1562,Z5532,Z1562,Z1562⟩,⟨(R Z2452 u107 107),Z6526,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3333,Z7628,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1817 u107 107),Z5742,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z6897,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z309 7),Z3806,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,Z5053,Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z5849,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2865,Z7176,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z477 76),(R Z4139 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1377 91),Z5241,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u100 Z2285 100),Z6190,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 Z3191 62),(R (R Z7449 u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4562,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1590 91),(R Z5555 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,Z6646,Z2488,Z2488⟩,⟨Z3386,(R Z7691 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3663,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1032,Z4973,Z1032,Z1032⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5769,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6937 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3860,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5116 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),(R (R Z5870 u56 56) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2944 57),Z7274,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4215,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5276,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u62 Z2360 62),Z6350,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3233 u64 64),Z7508,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z773,(R Z4599 u107 107),Z773,Z773⟩,⟨Z1643,(R (R Z5585 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z6732,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3452,(R Z7736 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3713,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1070,(R (R Z5009 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1920,(R (R Z5786 u56 56) u120 120),Z1920,Z1920⟩,⟨Z2758,(R Z6999 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R Z5153 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2143,Z6002,Z2143,Z2143⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7303 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,(R Z4387 u107 107),Z626,Z626⟩,⟨(R Z1495 u125 125),Z5302,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨(R u126 Z3291 126),(R Z7568 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4682 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5632,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u98 Z2592 98),(R Z6808 u28 28),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3506,(R Z7762 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7837,(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4727 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1763 98),(R Z5721 u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2645,Z6884,Z2645,Z2645⟩⟩,⟨⟨Z288,Z3776,Z288,Z288⟩,⟨Z1106,Z5038,Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z7076 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4097,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6086,Z2213,Z2213⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7386,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z686,(R Z4520 u107 107),Z686,Z686⟩,⟨(R Z1575 u27 27),(R (R Z5539 u56 56) u120 120),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨Z2461,(R Z6551 u28 28),Z2461,Z2461⟩,⟨Z3352,(R Z7648 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z4927,Z973,Z973⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5748,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2665,Z6911,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),Z3822,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5062 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R Z5854 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u120 120),(R Z7205 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z493,(R Z4163 u84 84),Z493,Z493⟩,⟨(R u91 Z1384 91),Z5258,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3202 126),(R Z7470 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1595,(R (R Z5569 u56 56) u120 120),Z1595,Z1595⟩,⟨(R Z2504 u80 80),Z6666,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3415,(R Z7695 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3672,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z4981,Z1047,Z1047⟩,⟨(R u100 Z1864 100),Z5773,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2731,Z6957,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z333 71),Z3864,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2074 100),Z5879,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7279,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4243 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1464,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1464,Z1464⟩,⟨(R u62 Z2367 62),(R Z6363 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3242,Z7518,Z3242,Z3242⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1655 u80 80),(R (R Z5605 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2556,(R Z6764 u80 80),Z2556,Z2556⟩,⟨Z3458,(R Z7749 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3719,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,Z5014,Z1075,Z1075⟩,⟨Z1939,(R Z5797 u107 107),Z1939,Z1939⟩,⟨(R Z2767 u125 125),Z7024,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z3899,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),(R (R Z5158 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2160 u34 34) u58 58),Z6018,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u57 Z3019 57),Z7326,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u109 Z632 109),Z4408,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1499 u125 125),Z5308,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2409,Z6438,Z2409,Z2409⟩,⟨(R u126 Z3303 126),Z7586,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4690,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 (R u98 Z1739 98) 100),(R (R Z5644 u56 56) u120 120),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨Z2608,(R Z6829 u28 28),Z2608,Z2608⟩,⟨Z3519,(R Z7766 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z7785,(R u1 Z6 1)⟩,⟨(R u26 Z875 26),Z4706,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u98 Z1746 98),(R (R Z5651 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2623,(R Z6841 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3750,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,Z5019,Z1083,Z1083⟩,⟨(R u98 Z1951 98),(R Z5803 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 Z2777 62),Z7055,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4054,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5164 u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u98 Z2177 98),(R Z6042 u80 80),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3032 57),Z7347,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,Z4419,Z652,Z652⟩,⟨(R u126 Z1542 126),Z5510,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2426,Z6486,Z2426,Z2426⟩,⟨Z3321,(R Z7592 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z4908 u84 84),Z924,Z924⟩,⟨(R Z1788 u36 36),Z5733,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,Z6889,Z2651,Z2651⟩⟩,⟨⟨Z294,Z3789,Z294,Z294⟩,⟨Z1113,(R (R Z5044 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u56 56),Z7104,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4110 u56 56) u120 120),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u91 Z1369 91),Z5222,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2254,Z6122,Z2254,Z2254⟩,⟨Z3121,(R (R Z7413 u28 28) u80 80),Z3121,Z3121⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4544 u56 56) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1582,Z5546,Z1582,Z1582⟩,⟨Z2472,(R Z6566 u28 28),Z2472,Z2472⟩,⟨Z3372,Z7671,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z4933,Z982,Z982⟩,⟨(R u100 Z1853 100),(R Z5755 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2681,Z6923,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5071 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R Z5861 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2877,Z7246,Z2877,Z2877⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1389 91),Z5267,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2336 109),(R Z6314 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3207 126),(R Z7484 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4580 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z5575,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6694,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z7716,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z4990,Z1054,Z1054⟩,⟨(R Z1897 u45 45),Z5778,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2743,Z6980,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5142 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5971 u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2955 121),Z7289,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4371,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1475,Z5294,Z1475,Z1475⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6386,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3256,(R Z7525 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4661 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u34 34) u58 58),(R Z6788 u80 80),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3475,(R Z7755 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7821,(R u1 Z14 1)⟩,⟨(R u26 Z882 26),(R (R Z4712 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 (R u98 Z1752 98) 100),Z5712,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2634,(R Z6846 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨(R Z1097 u30 30),(R Z5024 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u98 Z1956 98),(R Z5807 u107 107),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u62 Z2790 62),Z7064,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4071,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5176 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2194,Z6054,Z2194,Z2194⟩,⟨(R u121 Z3055 121),(R Z7359 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z663,(R (R Z4458 u56 56) u120 120),Z663,Z663⟩,⟨Z1555,Z5515,Z1555,Z1555⟩,⟨Z2435,Z6510,Z2435,Z2435⟩,⟨Z3326,(R Z7596 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u27 27),(R Z4914 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u100 Z1792 100),Z5737,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2657,Z6894,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R Z5048 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z7156,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z467 76),Z4118,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1374 91),Z5234,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u100 Z2282 100),Z6154,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7442 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4552,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1586 91),Z5550,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2480 u64 64),Z6630,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3382,Z7684,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),Z4969,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 (R u98 Z1857 98) 100),(R Z5759 u107 107),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u100 Z2695 100),(R Z6932 u80 80),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5111 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5867 u56 56) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z2941 57),(R Z7256 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4187 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1393 91),Z5273,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6334 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3211,Z7497,Z3211,Z3211⟩⟩,⟨⟨Z761,(R Z4594 u107 107),Z761,Z761⟩,⟨Z1634,Z5582,Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3446,Z7727,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3707,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1062,Z5006,Z1062,Z1062⟩,⟨(R u109 Z1905 109),(R (R Z5783 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R Z6995 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,(R (R Z5148 u84 84) u107 107),Z1199,Z1199⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5986,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2962 121),(R Z7295 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4383,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1485,Z5299,Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6406,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3260 u125 125),(R Z7529 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5621 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2586 u34 34) u58 58),Z6802,(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3501,(R Z7759 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7829,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4723 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1756 98),Z5716,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2642,Z6878,Z2642,Z2642⟩⟩,⟨⟨Z271,Z3762,Z271,Z271⟩,⟨Z1103,(R Z5028 u107 107),Z1103,Z1103⟩,⟨(R u98 Z1963 98),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 Z2807 126),(R Z7069 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4084,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5181 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R (R Z3092 u58 58) u64 64),Z7381,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4467,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1563,Z5535,Z1563,Z1563⟩,⟨Z2454,Z6530,Z2454,Z2454⟩,⟨Z3337,Z7639,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z4919 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5743,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2662,Z6898,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z312 7),Z3809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1126,(R (R Z5054 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2013 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,Z7186,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z479 76),(R Z4150 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1378 91),Z5243,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6194 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7450 u28 28) u80 80),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4564,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1591 91),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2501,Z6650,Z2501,Z2501⟩,⟨Z3388,(R Z7692 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3665,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1038,Z4975,Z1038,Z1038⟩,⟨(R u100 Z1861 100),Z5770,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2719,(R Z6940 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2067 100),Z5871,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2945 57),Z7275,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4219 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z5278 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2362 62),Z6358,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3234 u64 64),Z7510,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z774,(R Z4600 u107 107),Z774,Z774⟩,⟨Z1650,Z5586,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z6733 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,(R Z7737 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3715,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1072,Z5010,Z1072,Z1072⟩,⟨Z1924,(R (R Z5787 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2761,Z7007,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2149,Z6006,Z2149,Z2149⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7314,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R Z4388 u107 107),Z628,Z628⟩,⟨(R Z1496 u125 125),Z5303,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2406,Z6426,Z2406,Z2406⟩,⟨(R u126 Z3293 126),(R Z7578 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4683 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z5634,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u98 Z2596 98),Z6814,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3509,(R Z7763 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7838,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R Z4728 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1765,Z1765⟩,⟨Z2646,Z6885,Z2646,Z2646⟩⟩,⟨⟨Z289,Z3778,Z289,Z289⟩,⟨Z1107,(R (R Z5039 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u7 Z1984 7),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2821 u120 120),(R Z7078 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z436,Z4099,Z436,Z436⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5188 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨Z3117,Z7393,Z3117,Z3117⟩⟩,⟨⟨Z687,Z4531,Z687,Z687⟩,⟨(R Z1578 u27 27),Z5541,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2463,(R Z6554 u28 28),Z2463,Z2463⟩,⟨Z3353,(R Z7649 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z4928 u107 107),Z974,Z974⟩,⟨(R u100 Z1849 100),Z5749,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2666,Z6915,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5063 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R Z5857 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2873 u120 120),(R Z7217 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4172 u84 84),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1385 91),Z5261,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u109 Z2325 109),Z6286,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3203 126),(R Z7471 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4574,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1597 91),Z5570,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2505 u80 80),Z6670,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3422,(R Z7696 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4982 u107 107),Z1049,Z1049⟩,⟨(R u100 Z1869 100),Z5774,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2732,(R Z6961 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z5899,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2949 121),Z7281,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4244 u56 56) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1469 u30 30),(R Z5283 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2368 62),Z6366,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3245,Z7519,Z3245,Z3245⟩⟩,⟨⟨Z782,(R (R (R Z4612 u56 56) u107 107) u120 120),Z782,Z782⟩,⟨(R Z1656 u80 80),Z5607,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2560,Z6767,Z2560,Z2560⟩,⟨Z3469,(R Z7750 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨Z1940,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1940,Z1940⟩,⟨(R Z2769 u125 125),Z7031,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3903 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5160 u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2161 u34 34) u58 58),Z6022,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u57 Z3020 57),Z7332,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4410 u56 56) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u126 Z1530 126),Z5309,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2411,Z6442,Z2411,Z2411⟩,⟨(R u126 Z3306 126),Z7587,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z859,Z4691,Z859,Z859⟩,⟨(R u100 (R u98 Z1740 98) 100),(R (R Z5647 u56 56) u120 120),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2613,Z6835,Z2613,Z2613⟩,⟨Z3521,(R Z7767 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40007 ok40007)
