import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s24784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740897712635932) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 139646433312868) (lf 2886000675) (lf 2886000675)) (node (lf 6510223439) (lf 972868788909555732) (lf 6510223439) (lf 6510223439)) (node (lf 3326221) (lf 127557845942340) (lf 3326221) (lf 3326221))) (node (node (lf 80999653353768227677749252) (lf 105559827677228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 7231817306008113594376) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454554264) (lf 936849887629803542) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 9371900851529957670964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288703129) (lf 891813890416492552) (lf 106115288703129) (lf 106115288703129)) (node (lf 1603336999258325028) (lf 972868789714862112) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9060565003)) (node (node (lf 14698143899) (lf 981890278997311552) (lf 14698143899) (lf 14698143899)) (node (lf 14161600707) (lf 8781343810401557757964) (lf 14161600707) (lf 14161600707)) (node (lf 1859763) (lf 972891879862042662) (lf 1859763) (lf 1859763)) (lf 1008911878707740736))) (node (node (node (lf 1335443) (lf 810733702350274588) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 630578717843881992) (lf 55528357404677) (lf 55528357404677)) (node (lf 6107586579) (lf 972886381095862292) (lf 6107586579) (lf 6107586579)) (node (lf 3522841) (lf 127557846040656) (lf 3522841) (lf 3522841))) (node (node (lf 1433739) (lf 1035947767908483116) (lf 1433739) (lf 1433739)) (node (lf 3691405347) (lf 7674566185375712411656) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701915) (lf 1044949472826228758) (lf 69825498701915) (lf 69825498701915)) (lf 3375461)) (node (node (lf 7822122132367603810436) (lf 98963563511860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11946770586) (lf 972885280778911752) (lf 11946770586) (lf 11946770586)) (node (lf 131407143297191) (lf 1044942876427452448) (lf 131407143297191) (lf 131407143297191)) (lf 810733703893778460)) (node (node (lf 2214846491) (lf 1116998268758081600) (lf 2214846491) (lf 2214846491)) (node (lf 6912860231) (lf 936825693676109836) (lf 6912860231) (lf 6912860231)) (node (lf 17114783927) (lf 114361557975088) (lf 17114783927) (lf 17114783927)) (lf 123154362925152))) (node (node (node (lf 10000343173) (lf 9371900838335818137628) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 6272559592575707807752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112149942421) (lf 7305604289999667413014) (lf 117112149942421) (lf 117112149942421)) (lf 3309863)) (node (node (lf 5435957257) (lf 126451354222636) (lf 5435957257) (lf 5435957257)) (node (lf 101167217918100) (lf 828753600028393480) (lf 101167217918100) (lf 101167217918100)) (node (lf 140202699612319) (lf 8781397861293667696666) (lf 140202699612319) (lf 140202699612319)) (lf 3457393)) (node (node (lf 13745439023113) (lf 864791190724673590) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575607) (lf 1044949471886704648) (lf 12953575607) (lf 12953575607)) (node (lf 62129856929895) (lf 936849888569327652) (lf 62129856929895) (lf 62129856929895)) (lf 9060515884)) (node (node (lf 14966579355) (lf 1035944470044786772) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 8781587004781436207116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1720444884563509310) (lf 1071971067906097200) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 954846689523761176))) (node (node (node (lf 1368199) (lf 98963160465452) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 6272568599774962565128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577716375) (lf 7231871356900223533078) (lf 16577716375) (lf 16577716375)) (lf 3309887)) (node (node (lf 5570256915) (lf 9371765743541136310324) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 972870987127537672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709957996704) (lf 8781532969282489057306) (lf 123709957996704) (lf 123709957996704)) (lf 3187075)) (node (node (lf 119307280490633) (lf 1116992771199893558) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691389089) (lf 6272568601973985820684) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144045712428351662) (lf 1071947978161651750) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 98965107064884)) (node (node (lf 88521223381137) (lf 9371981937213971415130) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449747535) (lf 1044917586854330388) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 999913478834339920) (lf 3318163) (lf 3318163)) (lf 9150404799263056248856)))) (node (node (node (node (lf 548875) (lf 1008892084880769052) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 1117019159479058534) (lf 12013838499) (lf 12013838499)) (node (lf 6510223377) (lf 891794094777827348) (lf 6510223377) (lf 6510223377)) (node (lf 3260687) (lf 8191264204709729747014) (lf 3260687) (lf 3260687))) (node (node (lf 10537279629) (lf 1116998268757737516) (lf 10537279629) (lf 10537279629)) (node (lf 11745452199) (lf 972862191034384392) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 7305793441184017317910) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391835)) (node (node (lf 117108525670547) (lf 981883681927544884) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614280857) (lf 999900281473581064) (lf 136901614280857) (lf 136901614280857)) (node (lf 56631493189671) (lf 936836688792387616) (lf 56631493189671) (lf 56631493189671)) (lf 83571943768088)) (node (node (lf 18143888236565) (lf 1008911876358930496) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 7305649320498383061004) (lf 1613893) (lf 1613893)) (node (lf 8523817079) (lf 891806189405732906) (lf 8523817079) (lf 8523817079)) (lf 1116998269764829248))) (node (node (node (lf 1089541) (lf 819740901605031964) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 7305541231908302716936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295916691) (lf 972888580119150612) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 130857454731374) (lf 3277083) (lf 3277083))) (node (node (lf 1695879) (lf 1144034160575987756) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 6125057697579801018376) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451407) (lf 7305631313796454940698) (lf 69825364451407) (lf 69825364451407)) (lf 3506533)) (node (node (lf 1237015) (lf 1035926877858742324) (lf 1237015) (lf 1237015)) (node (lf 434221) (lf 7453376393276635529224) (lf 434221) (lf 434221)) (node (lf 8781695141208057757862) (lf 8191246169420499304480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 98959536521223)) (node (node (lf 2080595991) (lf 9372062987713613070400) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 972881982512414732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 25233924214) (lf 936856480001851440) (lf 25233924214) (lf 25233924214)) (lf 136348502524004))) (node (node (node (lf 11074117765) (lf 1008892085954936860) (lf 11074117765) (lf 11074117765)) (node (lf 15637880999) (lf 7231790284410349322248) (lf 15637880999) (lf 15637880999)) (node (lf 117112082825364) (lf 828750302432985110) (lf 117112082825364) (lf 117112082825364)) (lf 3244331)) (node (node (lf 9731940489) (lf 136347495776300) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 7453232278088559411208) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 1044928582373425178) (lf 53332689952801) (lf 53332689952801)) (lf 3391859)) (node (node (lf 1261021641035644936) (lf 9371810780636921724982) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200686117047) (lf 1071975467697684488) (lf 140200686117047) (lf 140200686117047)) (node (lf 69826572574823) (lf 7674728330355460833316) (lf 69826572574823) (lf 69826572574823)) (lf 9060614188)) (node (node (lf 1318945) (lf 1144030862041235540) (lf 1318945) (lf 1318945)) (node (lf 1663173) (lf 5682272796012252938260) (lf 1663173) (lf 1663173)) (node (lf 140203773386943) (lf 130857453862960) (lf 140203773386943) (lf 140203773386943)) (lf 83570400264216))) (node (node (node (lf 1677860873) (lf 864791188308672556) (lf 1677860873) (lf 1677860873)) (node (lf 3288703019) (lf 7305586267904576503816) (lf 3288703019) (lf 3288703019)) (node (lf 1108004269683425430) (lf 8781397859094644441110) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3211591)) (node (node (lf 14161191059) (lf 864790091213045812) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 101164196954120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 972888580521803802) (lf 6913040483) (lf 6913040483)) (lf 3383707)) (node (node (lf 119309428072601) (lf 1144014369366818870) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953518240) (lf 7453160222693544607756) (lf 12953518240) (lf 12953518240)) (node (lf 202317723713584) (lf 972881984257245222) (lf 202317723713584) (lf 202317723713584)) (lf 1116991672695062580)) (node (node (lf 123705863938193) (lf 1144034160576168026) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 972862191839690772) (lf 6375989319) (lf 6375989319)) (node (lf 3547567) (lf 1044943977952362558) (lf 3547567) (lf 3547567)) (lf 9150539907251877609496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769423519772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1144050653250650224) (lf 15235113123) (lf 15235113123)) (node (lf 15101206735) (lf 936849887495585812) (lf 15101206735) (lf 15101206735)) (node (lf 3162391) (lf 999917877820375110) (lf 3162391) (lf 3162391))) (node (node (lf 385055) (lf 116554944118828) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 6051252706886319079432) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 1044942875756363798) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 117108525703317) (lf 1008905279289163828) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 7305766411889671651336) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777123) (lf 936849888300892192) (lf 131407277777123) (lf 131407277777123)) (lf 954846692946640920)) (node (node (lf 88521223397525) (lf 1035933474257403968) (lf 88521223397525) (lf 88521223397525)) (node (lf 6778691653) (lf 7674593209172499939340) (lf 6778691653) (lf 6778691653)) (node (lf 8523800631) (lf 891813892698193962) (lf 8523800631) (lf 8523800631)) (lf 116557293158484))) (node (node (node (lf 4630585349) (lf 8486367050803601473564) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 8190984947447971807240) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698569923) (lf 8191291198819703324692) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 7600842271574581133446) (lf 123152819290156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 7231862342004387381256) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 7305649328194964455450) (lf 140202833862875) (lf 140202833862875)) (lf 3441003)) (node (node (lf 10256524826167014998022) (lf 1116991671688314932) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356211759) (lf 1044943974328483848) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016103) (lf 1044949473497317408) (lf 16712016103) (lf 16712016103)) (lf 116553870049287)) (node (node (lf 6375596055) (lf 9150566961834990714964) (lf 6375596055) (lf 6375596055)) (node (lf 5436383241) (lf 8191237151226128269324) (lf 5436383241) (lf 5436383241)) (node (lf 136905775325369) (lf 909835981346619440) (lf 136905775325369) (lf 136905775325369)) (lf 139647037456496))) (node (node (node (lf 13221798021) (lf 1116978477548830748) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 972858892499451912) (lf 15637880969) (lf 15637880969)) (node (lf 14564352151) (lf 972865490508840982) (lf 14564352151) (lf 14564352151)) (lf 3178801)) (node (node (lf 14027071633) (lf 1144050653250650156) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 1044926382142177288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457250336) (lf 118757590958106) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 84122774184073) (lf 9150539923744552026166) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 5682263784414951669772) (lf 17114325175) (lf 17114325175)) (node (lf 110620845065368920025317422) (lf 8191246171619522560036) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 139647037456428)) (node (node (lf 53328528744465) (lf 1008926170412744794) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027366541) (lf 675621311187435540) (lf 14027366541) (lf 14027366541)) (node (lf 140203706269886) (lf 118760410644548) (lf 140203706269886) (lf 140203706269886)) (lf 7084360455804573614104))) (node (node (node (lf 221195) (lf 100062269456428) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 8191029983444245594120) (lf 3288703013) (lf 3288703013)) (node (lf 16711885013) (lf 882787994900496406) (lf 16711885013) (lf 16711885013)) (lf 3457353)) (node (node (lf 7748434236364146507923) (lf 9150449850652492824628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 909801896485978120) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181492323) (lf 1071975468905644058) (lf 7181492323) (lf 7181492323)) (lf 3506559)) (node (node (lf 1269787) (lf 8486457142587358347328) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 6125012663782550487052) (lf 5033746499) (lf 5033746499)) (node (lf 974931) (lf 8191237165519779430438) (lf 974931) (lf 974931)) (lf 981884783385329718)) (node (node (lf 7084274890716363292816) (lf 9150621011627589025888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14966989007) (lf 972865490374623252) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 972886384317087812) (lf 3227913) (lf 3227913)) (lf 1035911484695953432)))) (node (node (node (node (lf 1597573) (lf 8043591149838238384156) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 5903588682303826657288) (lf 55528357404707) (lf 55528357404707)) (node (lf 6107603027) (lf 972885281584218132) (lf 6107603027) (lf 6107603027)) (node (lf 3293463) (lf 1071984267951456326) (lf 3293463) (lf 3293463))) (node (node (lf 1302673) (lf 1117009263874179116) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 7010483398720960593928) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489179290) (lf 8191246163922941165590) (lf 122060489179290) (lf 122060489179290)) (lf 3440993)) (node (node (lf 117108525670533) (lf 9150593965840568942644) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819194011) (lf 1044939576281907208) (lf 12819194011) (lf 12819194011)) (node (lf 131407143526599) (lf 7453367399271520305184) (lf 131407143526599) (lf 131407143526599)) (lf 1035911486239457304)) (node (node (lf 87971467575444) (lf 1144019866924908608) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295801989) (lf 8781415867995595816972) (lf 14295801989) (lf 14295801989)) (node (lf 2040055) (lf 972891880130478122) (lf 2040055) (lf 2040055)) (lf 1144034161180262490))) (node (node (node (lf 2483200005) (lf 9371810766343270563868) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 5682263782215928414216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647124) (lf 1071975468502990868) (lf 186922681647124) (lf 186922681647124)) (lf 3162407)) (node (node (lf 3288473613) (lf 7114358828) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 972867688592605192) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967070927) (lf 7453232287984164061210) (lf 14967070927) (lf 14967070927)) (lf 3342703)) (node (node (lf 12282159251) (lf 9372062981116543303732) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 8191264170624869285896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630363545429098538) (lf 7674611236765148987428) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 119852807585803)) (node (node (lf 12819112095) (lf 116555346903124) (lf 12819112095) (lf 12819112095)) (node (lf 12175256455500754599946) (lf 1044943974596919308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905708208312) (lf 127556636950576) (lf 136905708208312) (lf 136905708208312)) (lf 702645111464624152))) (node (node (node (lf 319495) (lf 981883680853491756) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 5682272789415183171592) (lf 1400875) (lf 1400875)) (node (lf 16577667271) (lf 7305649325995941199894) (lf 16577667271) (lf 16577667271)) (lf 3359031)) (node (node (lf 3422724115) (lf 819754094939258932) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 7231889363602151653384) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025113761) (lf 909828290133966874) (lf 123710025113761) (lf 123710025113761)) (lf 3449251)) (node (node (lf 88520954912905) (lf 981884781439172662) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 7674512144379207122956) (lf 1581121) (lf 1581121)) (node (lf 139654017630414) (lf 1071984265669754916) (lf 139654017630414) (lf 139654017630414)) (lf 981883683873701940)) (node (node (lf 87046201075363972919787536) (lf 1117012562409193562) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1695823) (lf 7453160227091591118868) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 118760544862278) (lf 3227907) (lf 3227907)) (lf 810731503327019032))) (node (node (node (lf 1269899) (lf 1144014369366392876) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 6125012661583527231496) (lf 3288719399) (lf 3288719399)) (node (lf 16711884953) (lf 118757322522646) (lf 16711884953) (lf 16711884953)) (lf 3342667)) (node (node (lf 29139004497941) (lf 954862083760619572) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 127552476020744) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 972867690203217952) (lf 15504007331) (lf 15504007331)) (lf 105562176487435)) (node (node (lf 10404368998033136959498) (lf 9371900858127027437632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277955) (lf 7453178237092054122508) (lf 13356277955) (lf 13356277955)) (node (lf 2023651) (lf 972886382303821862) (lf 2023651) (lf 2023651)) (lf 1144014369970962486)) (node (node (lf 8265006124671624741008) (lf 126450951569508) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14966972615) (lf 7674584206371291693076) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 972891881875308612) (lf 3195149) (lf 3195149)) (lf 1143997876692402200))))) (node (node (node (node (node (lf 286725) (lf 864776894657429532) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1144050653250650212) (lf 3422871587) (lf 3422871587)) (node (lf 7583965263) (lf 7674611227969055965204) (lf 7583965263) (lf 7583965263)) (node (lf 3162383) (lf 1071984267817238596) (lf 3162383) (lf 3162383))) (node (node (lf 9887580933094851559428) (lf 1035933474257109036) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 7305604282303086018568) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 118759605059606) (lf 1794139) (lf 1794139)) (lf 3473749)) (node (node (lf 83418980840614172431630340) (lf 8265123228703135580212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136902151184565) (lf 909828288926007304) (lf 136902151184565) (lf 136902151184565)) (node (lf 195719848296484) (lf 7305676353091263610912) (lf 195719848296484) (lf 195719848296484)) (lf 9060614155)) (node (node (lf 14698111123) (lf 981890279399964736) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 7305631306099873546252) (lf 15235342531) (lf 15235342531)) (node (lf 1728691) (lf 999917875672891430) (lf 1728691) (lf 1728691)) (lf 105562176782400))) (node (node (node (lf 1597587) (lf 9150395794262824747036) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 828739306377019400) (lf 55528894275589) (lf 55528894275589)) (node (lf 1745107) (lf 8191246162823429537812) (lf 1745107) (lf 1745107)) (node (lf 3162395) (lf 1071975472529522768) (lf 3162395) (lf 3162395))) (node (node (lf 1695883) (lf 119853881704492) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 972865489569316872) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034719) (lf 1071975468637208598) (lf 53332690034719) (lf 53332690034719)) (lf 3391845)) (node (node (lf 7822230220957885309074) (lf 1116991671688265780) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 532533) (lf 8191237149027105013768) (lf 532533) (lf 532533)) (node (lf 135805189808295) (lf 7453376406470775062560) (lf 135805189808295) (lf 135805189808295)) (lf 954848891969896476)) (node (node (lf 2214846487) (lf 1144019866924957760) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 118756651433996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023655) (lf 891817184522125360) (lf 2023655) (lf 2023655)) (lf 1117015861950873696))) (node (node (node (lf 11074084997) (lf 1008892085149630492) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 666607514862911496) (lf 12416508069) (lf 12416508069)) (node (lf 119311307415701) (lf 972862191973908502) (lf 119311307415701) (lf 119311307415701)) (lf 3326247)) (node (node (lf 3288604689) (lf 1117019159478976556) (lf 3288604689) (lf 3288604689)) (node (lf 828761849185206420) (lf 7010510420318724866056) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17114587343) (lf 765696602269892634) (lf 17114587343) (lf 17114587343)) (lf 3482023)) (node (node (lf 18143619768329) (lf 864791191127326774) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 8781587002582412951560) (lf 12953575599) (lf 12953575599)) (node (lf 69826572574827) (lf 7305766427282834440228) (lf 69826572574827) (lf 69826572574827)) (lf 7113900039)) (node (node (lf 12819095703) (lf 9150621005030519259220) (lf 12819095703) (lf 12819095703)) (node (lf 14027415749) (lf 999917873928060940) (lf 14027415749) (lf 14027415749)) (node (lf 1720444884026638398) (lf 122060286967856) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 981868287690637336))) (node (node (node (lf 1630343) (lf 98963563118636) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 675614714117668872) (lf 11745452195) (lf 11745452195)) (node (lf 1108007568621060294) (lf 7305658333195195957270) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3350935)) (node (node (lf 10134659219) (lf 7822284277342989189172) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8191120055436793167880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1013431976446263456) (lf 972886381498515482) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3219847)) (node (node (lf 119309428007061) (lf 1144014369366769718) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953567416) (lf 675616913140924428) (lf 12953567416) (lf 12953567416)) (node (lf 1144045712428351662) (lf 891813892429758502) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 98963160465419)) (node (node (lf 106113677893785) (lf 1117012562409242714) (lf 106113677893785) (lf 106113677893785)) (node (lf 5302214727) (lf 8781325800401094754324) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 127557308973136) (lf 3350935) (lf 3350935)) (lf 8043645190834743672856)))) (node (node (node (node (lf 286739) (lf 85768618213404) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 9372063008604333998182) (lf 15235063971) (lf 15235063971)) (node (lf 7583965201) (lf 936830091722620948) (lf 7583965201) (lf 7583965201)) (node (lf 3293455) (lf 972891882009526342) (lf 3293455) (lf 3293455))) (node (node (lf 10537246853) (lf 1144019866924613676) (lf 10537246853) (lf 10537246853)) (node (lf 12819226795) (lf 8191047997842755108872) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275482) (lf 7674728322658879438870) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440987)) (node (node (lf 117110136283283) (lf 981883682330198068) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 127555697967112) (lf 12953526425) (lf 12953526425)) (node (lf 61029808136231) (lf 118757993611296) (lf 61029808136231) (lf 61029808136231)) (lf 810731504870522904)) (node (node (lf 18143888236557) (lf 1008911876761583680) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704818755) (lf 972867688861040652) (lf 5704818755) (lf 5704818755)) (node (lf 8121147495) (lf 936842186350526506) (lf 8121147495) (lf 8121147495)) (lf 1008922873824018516))) (node (node (node (lf 872488965) (lf 7822284264148849655836) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 7453115184498247565320) (lf 12148056227) (lf 12148056227)) (node (lf 1794259) (lf 8191264177221939052564) (lf 1794259) (lf 1794259)) (lf 3293467)) (node (node (lf 1433759) (lf 123152013983788) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 6272631650169745866760) (lf 1499315) (lf 1499315)) (node (lf 12913153249393756454942) (lf 6125057707475405668378) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457383)) (node (node (lf 30238247673875) (lf 9150620987438333214772) (lf 30238247673875) (lf 30238247673875)) (node (lf 434205) (lf 7674737322161552801800) (lf 434205) (lf 434205)) (node (lf 9076843046387410583718) (lf 1044943975939096608) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 98959536521227)) (node (node (lf 4228112411) (lf 8265123246295321624660) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 7305793435686459179020) (lf 5436399685) (lf 5436399685)) (node (lf 25233924214) (lf 118760409694256) (lf 25233924214) (lf 25233924214)) (lf 1117019160485757030))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 7305577260705321746440) (lf 12416491657) (lf 12416491657)) (node (lf 118761551593620) (lf 7231844335302459260950) (lf 118761551593620) (lf 118761551593620)) (lf 3260715)) (node (node (lf 10805715085) (lf 139646433312812) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 7674593206973476683784) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818512) (lf 8781415875692177211418) (lf 193520556818512) (lf 193520556818512)) (lf 3424627)) (node (node (lf 1261025489527685128) (lf 8265096208204882935862) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 140200686117039) (lf 1044957168468213768) (lf 140200686117039) (lf 140200686117039)) (node (lf 69826438324327) (lf 8191237164420267802660) (lf 69826438324327) (lf 69826438324327)) (lf 136348502523948)) (node (node (lf 53328528793625) (lf 1117009263874408532) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624713357) (lf 6051207677487115059220) (lf 13624713357) (lf 13624713357)) (node (lf 140204243271902) (lf 891817192172601406) (lf 140204243271902) (lf 140204243271902)) (lf 1116976278525018136))) (node (node (node (lf 9739988966106397196292) (lf 954863182198259756) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 7453160220494521352200) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568620961942) (lf 765694403246637078) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227975)) (node (node (lf 10403111059) (lf 8486367063997741006900) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 855758700152225800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 8781559990880253329434) (lf 7181475939) (lf 7181475939)) (lf 3408255)) (node (node (lf 6789122479188201341064) (lf 8043735284817523802176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 7674521151578461880332) (lf 1597507) (lf 1597507)) (node (lf 1657386792661942320) (lf 7305793449980110340134) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1116991672963498036)) (node (node (lf 123708011454621) (lf 9372063002007264231514) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731143) (lf 828750302298767380) (lf 7449731143) (lf 7449731143)) (node (lf 3383707) (lf 972891881472655422) (lf 3383707) (lf 3383707)) (lf 981868288764755992)))) (node (node (node (node (lf 1106053) (lf 1116978477548273692) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 5460866824533992112136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101206673) (lf 7674701299961603538964) (lf 15101206673) (lf 15101206673)) (node (lf 3211543) (lf 127557845958726) (lf 3211543) (lf 3211543))) (node (node (lf 81605370723245044590002182) (lf 1035944469373550636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 6125039683181291503624) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 8781532967083465801750) (lf 120410684874907) (lf 120410684874907)) (lf 3342687)) (node (node (lf 99516071190661) (lf 8486511179185817124916) (lf 99516071190661) (lf 99516071190661)) (node (lf 9150449853405433594008) (lf 7453340364479616499720) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 128108608643271) (lf 127555698163744) (lf 128108608643271) (lf 128108608643271)) (lf 981868290710913048)) (node (node (lf 88521223397517) (lf 105560230625344) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778560517) (lf 972868788372684812) (lf 6778560517) (lf 6778560517)) (node (lf 7986798647) (lf 972885283060613162) (lf 7986798647) (lf 7986798647)) (lf 1117009264881107028))) (node (node (node (lf 1409392645) (lf 864776897476165660) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 1044912088490803208) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 1044949472692011028) (lf 14698569875) (lf 14698569875)) (lf 3178789)) (node (node (lf 1187857) (lf 1117015860944044076) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 7305649318299359805448) (lf 1466515) (lf 1466515)) (node (lf 15101321423) (lf 972867689800564762) (lf 15101321423) (lf 15101321423)) (lf 3457387)) (node (node (lf 10256632915856606773254) (lf 1144013269855191092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 8781541966586139164680) (lf 35738356211743) (lf 35738356211743)) (node (lf 16644907238) (lf 1071984265401319456) (lf 16644907238) (lf 16644907238)) (lf 116557292929068)) (node (node (lf 6375858207) (lf 1008922871475208276) (lf 6375858207) (lf 6375858207)) (node (lf 180325276237892) (lf 7453376395475658784780) (lf 180325276237892) (lf 180325276237892)) (node (lf 136904835801273) (lf 936857579513495600) (lf 136904835801273) (lf 136904835801273)) (lf 702645107706527768))) (node (node (node (lf 1105927) (lf 819754091852234796) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 8191020976244990836744) (lf 101166211170440) (lf 101166211170440)) (node (lf 14967054535) (lf 1044923084546768918) (lf 14967054535) (lf 14967054535)) (lf 3211569)) (node (node (lf 936836693155217544) (lf 7084369478396991160372) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512784544503578646) (lf 8781397851398063046664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556703776) (lf 127553683980314) (lf 193520556703776) (lf 193520556703776)) (lf 3375481)) (node (node (lf 101715094462613) (lf 9371900852629469298742) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 6272559594774731063308) (lf 17114325167) (lf 17114325167)) (node (lf 110621361578709332567638062) (lf 972891879727824932) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 139646432804875)) (node (node (lf 53330676293657) (lf 9150593986731289870426) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712269) (lf 828744804740546580) (lf 1712269) (lf 1712269)) (node (lf 1148553160883421374) (lf 999906881764573252) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 810731502521712664))) (node (node (node (lf 352267) (lf 100062672109612) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1044917586049024008) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368537) (lf 891795194289455126) (lf 14564368537) (lf 14564368537)) (lf 3490121)) (node (node (lf 1220629) (lf 9371810779537410097204) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 936823494652854280) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913024067) (lf 1044957169676173338) (lf 6913024067) (lf 6913024067)) (lf 83571943604235)) (node (node (lf 10404098780955983101962) (lf 954868681233039424) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5570617411) (lf 6272586616372495335436) (lf 5570617411) (lf 5570617411)) (node (lf 811091) (lf 1044942876830105638) (lf 811091) (lf 811091)) (lf 1008906381149601846)) (node (node (lf 8264866511433774596240) (lf 1117015860944126048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16040730831) (lf 8191075026037589147668) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 8191246189211708604484) (lf 3260681) (lf 3260681)) (lf 9150620972045170425880)))) (node (node (node (node (lf 1204359) (lf 8264952078723155656732) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 6051162634893771505672) (lf 55528894275619) (lf 55528894275619)) (node (lf 5704933443) (lf 8191237155624174780436) (lf 5704933443) (lf 5704933443)) (node (lf 3326231) (lf 8191291228506517274698) (lf 3326231) (lf 3326231))) (node (node (lf 1433745) (lf 1144030862041055276) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 7231844327605877866504) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410617757850) (lf 1044943975268007958) (lf 120410617757850) (lf 120410617757850)) (lf 3490145)) (node (node (lf 117110136348821) (lf 9371954894725486215220) (lf 117110136348821) (lf 117110136348821)) (node (lf 12752142506) (lf 7305793433487435923464) (lf 12752142506) (lf 12752142506)) (node (lf 131407143526567) (lf 7674728328156437577760) (lf 131407143526567) (lf 131407143526567)) (lf 83571944325144)) (node (node (lf 87971467575436) (lf 9150620994035402981440) (lf 87971467575436) (lf 87971467575436)) (node (lf 116561454579844) (lf 101164465389580) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712130743) (lf 1071975469979385898) (lf 16712130743) (lf 16712130743)) (lf 123154362826848))) (node (node (node (lf 4630683653) (lf 954848889621086236) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 5903624711100845686792) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1531270608053633044) (lf 1044957169273520148) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 5435957261) (lf 7517012012) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 1044925282630533128) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587355) (lf 7674593216869081333786) (lf 17114587355) (lf 17114587355)) (lf 3375473)) (node (node (lf 6715326495144419672198) (lf 7822284278442500816950) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732417495893667069982) (lf 1044946173351772168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630363545428901930) (lf 972870989006585892) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123151745122311)) (node (node (lf 14966595743) (lf 116555749556308) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 8781541968785162420236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2089087) (lf 936859778536783920) (lf 2089087) (lf 2089087)) (lf 9150287705672744402968))) (node (node (node (lf 581639) (lf 1008905279020367916) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 5903633718300100444168) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14967005383) (lf 7674584207470803320854) (lf 14967005383) (lf 14967005383)) (lf 3408183)) (node (node (lf 1812127763) (lf 819754095341912116) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 7305676339897124077576) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622460577) (lf 936849887898239002) (lf 123709622460577) (lf 123709622460577)) (lf 3473785)) (node (node (lf 101715631349909) (lf 9150566945342316298294) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592305) (lf 972858892767887372) (lf 4362592305) (lf 4362592305)) (node (lf 139654017630382) (lf 972870989140803622) (lf 139654017630382) (lf 139654017630382)) (lf 1008905281637974068)) (node (node (lf 88521357631641) (lf 1144034160576069722) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465227) (lf 7674521155976508391444) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 999907981276201030) (lf 3252619) (lf 3252619)) (lf 9150395792063801491480))) (node (node (node (lf 1400971) (lf 954868679756480556) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 6272586614173472079880) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 1071939182068629526) (lf 136904298930389) (lf 136904298930389)) (lf 3342673)) (node (node (lf 46731190542357) (lf 954862084163272756) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 1071931485487235080) (lf 12416639129) (lf 12416639129)) (node (lf 126459072495778) (lf 7231871362397781671968) (lf 126459072495778) (lf 126459072495778)) (lf 123154362793995)) (node (node (lf 10671595675) (lf 8265123235300205346880) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 7674539165976971395084) (lf 14161584323) (lf 14161584323)) (node (lf 2023635) (lf 8191246172719034187814) (lf 2023635) (lf 2023635)) (lf 954868683179196480)) (node (node (lf 8265006124671490523280) (lf 1144040757645852772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040714439) (lf 972867689397911572) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 8191291225207982391364) (lf 3244301) (lf 3244301)) (lf 1116976278525575192))))) (node (node (node (node (node (lf 548869) (lf 954848888547016732) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 1117019159479009382) (lf 6644097059) (lf 6644097059)) (node (lf 62128917192783) (lf 972870987932844052) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211535) (lf 7674755370644922777670) (lf 3211535) (lf 3211535))) (node (node (lf 9887652990688889487364) (lf 105560230330412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 7453178234893030866952) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905995) (lf 127555698081814) (lf 52232909905995) (lf 52232909905995)) (lf 3490133)) (node (node (lf 99516071190675) (lf 981883681524891700) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 936849886690279432) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 882793492458635296) (lf 1892455) (lf 1892455)) (lf 136348502523915)) (node (node (lf 8043492070650799079562) (lf 9150566950839874437184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 7674566187574735667212) (lf 15235375299) (lf 15235375299)) (node (lf 135255098540210) (lf 127557845696550) (lf 135255098540210) (lf 135255098540210)) (lf 105562445267008))) (node (node (node (lf 1597603) (lf 9371756723147742019612) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 7010393326728413020168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698586323) (lf 1044943975133790228) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 1071984268622544976) (lf 3195163) (lf 3195163))) (node (node (lf 1302663) (lf 119854284357676) (lf 1302663) (lf 1302663)) (node (lf 1482931) (lf 8191075019440519381000) (lf 1482931) (lf 1482931)) (node (lf 69825498701903) (lf 1044957169407737878) (lf 69825498701903) (lf 69825498701903)) (lf 3424613)) (node (node (lf 7822230218758660702340) (lf 1144013269855141940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532525) (lf 1044942874816839688) (lf 532525) (lf 532525)) (node (lf 9076870068535266394310) (lf 7674737335355692335136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1008892087498440732)) (node (node (lf 4228128799) (lf 1116998268758130752) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 891813890684928012) (lf 15503777987) (lf 15503777987)) (node (lf 16577781943) (lf 118760006991920) (lf 16577781943) (lf 16577781943)) (lf 1144037459715145824))) (node (node (node (lf 13221568645) (lf 8486511165991677591580) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 828743704423596040) (lf 15637733541) (lf 15637733541)) (node (lf 118761551708356) (lf 1044919786011836438) (lf 118761551708356) (lf 118761551708356)) (lf 3162411)) (node (node (lf 5436088337) (lf 1144040757645852716) (lf 5436088337) (lf 5436088337)) (node (lf 99517749035156) (lf 7231871349203642138632) (lf 99517749035156) (lf 99517749035156)) (node (lf 9371954918371161129118) (lf 7674611231267590848538) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506545)) (node (node (lf 18143619751945) (lf 864791191529979958) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575583) (lf 999917873659625480) (lf 12953575583) (lf 12953575583)) (node (lf 62129856929871) (lf 972881984123027492) (lf 62129856929871) (lf 62129856929871)) (lf 9060565036)) (node (node (lf 14966579351) (lf 9371981933915436531796) (lf 14966579351) (lf 14966579351)) (node (lf 1712331) (lf 127557845483532) (lf 1712331) (lf 1712331)) (node (lf 14093884494345342271550) (lf 15571025968) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 83569594957848))) (node (node (node (lf 1122313) (lf 1116991671687872556) (lf 1122313) (lf 1122313)) (node (lf 95668988559498) (lf 828744803935240200) (lf 95668988559498) (lf 95668988559498)) (node (lf 999917878626533526) (lf 7674593214670058078230) (lf 999917878626533526) (lf 999917878626533526)) (lf 3522881)) (node (node (lf 10403094675) (lf 8043645206227906461748) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1044928581165465608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709555343520) (lf 1044943975536443418) (lf 123709555343520) (lf 123709555343520)) (lf 3416479)) (node (node (lf 101715631349897) (lf 1035927977370370102) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115624272032) (lf 7231799293808627335180) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129856716849) (lf 936849888703545382) (lf 62129856716849) (lf 62129856716849)) (lf 98965375500340)) (node (node (lf 123705863938201) (lf 1144034160576118874) (lf 123705863938201) (lf 123705863938201)) (node (lf 6375989323) (lf 6272586620770541846548) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 7305793463174249873470) (lf 3482023) (lf 3482023)) (lf 9150449835259330035736)))) (node (node (node (node (lf 548883) (lf 1035913683047645212) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 136347495825514) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192721) (lf 118757188304916) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326223) (lf 8191291226307494019142) (lf 3326223) (lf 3326223))) (node (node (lf 702640716170477700) (lf 981901273039798316) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 1044919785072312328) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 972885281718435862) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473755)) (node (node (lf 86321931657349) (lf 9150566944242804670516) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711688377) (lf 1071957875511640072) (lf 16711688377) (lf 16711688377)) (node (lf 65427854647335) (lf 882806692772347936) (lf 65427854647335) (lf 65427854647335)) (lf 819738704125280280)) (node (node (lf 15944730714125) (lf 9150593972437638709312) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778560579) (lf 6272640659568023879692) (lf 6778560579) (lf 6778560579)) (node (lf 8121147447) (lf 118758664699946) (lf 8121147447) (lf 8121147447)) (lf 116555346771975))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 7674476113383164837896) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 8781559987581718446100) (lf 1728707) (lf 1728707)) (lf 3211553)) (node (node (lf 1695903) (lf 1035951066443415596) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 738665108900970504) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357932668928030) (lf 6272631660065350516762) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3359083)) (node (node (lf 30238650343447) (lf 9371981916323250487348) (lf 30238650343447) (lf 30238650343447)) (node (lf 368669) (lf 972886380290555912) (lf 368669) (lf 368669)) (node (lf 9076870068535266164902) (lf 7674755349754201849888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 98965375057964)) (node (node (lf 6375596059) (lf 981901273710936148) (lf 6375596059) (lf 6375596059)) (node (lf 4765294601) (lf 7674728317161321299980) (lf 4765294601) (lf 4765294601)) (node (lf 25233924214) (lf 999906875724562480) (lf 25233924214) (lf 25233924214)) (lf 9060614250))) (node (node (node (lf 11074183301) (lf 9371954881531346681884) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 7453151213295266594824) (lf 15637880997) (lf 15637880997)) (node (lf 14967054547) (lf 7305631311597431685142) (lf 14967054547) (lf 14967054547)) (lf 3309867)) (node (node (lf 10805715081) (lf 136347495825452) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 972868788104249352) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818464) (lf 909811792090628122) (lf 193520556818464) (lf 193520556818464)) (lf 3506547)) (node (node (lf 1261025489527668744) (lf 954863183272247350) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200686117023) (lf 1071984263790706696) (lf 140200686117023) (lf 140200686117023)) (node (lf 61030076833871) (lf 7674737337554715590692) (lf 61030076833871) (lf 61030076833871)) (lf 136348770959404)) (node (node (lf 53328528777241) (lf 9372062998708729348180) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663117) (lf 6124994653782087483412) (lf 1663117) (lf 1663117)) (node (lf 140204243271870) (lf 891820490707484740) (lf 140204243271870) (lf 140204243271870)) (lf 1143997876691894296))) (node (node (node (lf 684626317392527492) (lf 981884780365135916) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251173) (lf 7674521149379438624776) (lf 3020251173) (lf 3020251173)) (node (lf 1108007568218308758) (lf 7674611229068567592982) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293511)) (node (node (lf 12013723795) (lf 864790091615698996) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 882780298319101960) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778806339) (lf 1044949473094664218) (lf 6778806339) (lf 6778806339)) (lf 3441023)) (node (node (lf 7969714099905612644488) (lf 8265096213702441074752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4765294659) (lf 972859992279531532) (lf 4765294659) (lf 4765294659)) (node (lf 202317723467824) (lf 7674728331454972461094) (lf 202317723467824) (lf 202317723467824)) (lf 1144013270459334708)) (node (node (lf 123708011454617) (lf 1117015860944076896) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449862223) (lf 7305631310497920057364) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 1071984267414585406) (lf 3178761) (lf 3178761)) (lf 9150593950447406153752)))) (node (node (node (node (lf 1204357) (lf 1144000075715149852) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 5534653800828964536328) (lf 1351717) (lf 1351717)) (node (lf 123159329751184) (lf 7305793440084505690132) (lf 123159329751184) (lf 123159329751184)) (node (lf 3227927) (lf 1071975471858434118) (lf 3227927) (lf 3227927))) (node (node (lf 1187979) (lf 116555346772012) (lf 1187979) (lf 1187979)) (node (lf 62125695672337) (lf 720650710391455752) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489244874) (lf 7674737329858134196246) (lf 122060489244874) (lf 122060489244874)) (lf 3375457)) (node (node (lf 117110136316053) (lf 1008905279691817012) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819259563) (lf 7674701293364533772296) (lf 12819259563) (lf 12819259563)) (node (lf 135805726957799) (lf 7305766425083811184672) (lf 135805726957799) (lf 135805726957799)) (lf 1008889888475185176)) (node (node (lf 86322065875085) (lf 105560633278528) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 7674611223571009454092) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114800375) (lf 972886382572257322) (lf 17114800375) (lf 17114800375)) (lf 1144030862645379156))) (node (node (node (lf 2483134469) (lf 864776897878818844) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 8781280757807751200776) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 8781587009179482718228) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 1140957193) (lf 1144037459110920236) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 7453223270889304653832) (lf 1482805) (lf 1482805)) (node (lf 17114603743) (lf 6272640667264605274138) (lf 17114603743) (lf 17114603743)) (lf 3162479)) (node (node (lf 10671562903) (lf 1116991671688364084) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 7674755336560062316552) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 7305658340891777351716) (lf 61030076604459) (lf 61030076604459)) (lf 119852807585799)) (node (node (lf 10805829787) (lf 1008922871877861460) (lf 10805829787) (lf 10805829787)) (node (lf 180325276221448) (lf 7674737324360576057356) (lf 180325276221448) (lf 180325276221448)) (node (lf 136905708339416) (lf 118760543928368) (lf 136905708339416) (lf 136905708339416)) (lf 6641530511643681980440))) (node (node (node (lf 73735) (lf 864790088797028396) (lf 73735) (lf 73735)) (node (lf 127554490237064) (lf 1044916486537379848) (lf 127554490237064) (lf 127554490237064)) (node (lf 16577716441) (lf 6125057705276382412822) (lf 16577716441) (lf 16577716441)) (lf 3244337)) (node (node (lf 1543675923) (lf 7822239241346715402292) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 765686706665242632) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025179345) (lf 1071941381091885082) (lf 123710025179345) (lf 123710025179345)) (lf 3408249)) (node (node (lf 119307280507029) (lf 981884781036519478) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325151) (lf 7305577262904345001996) (lf 17114325151) (lf 17114325151)) (node (lf 140203773452495) (lf 999917875538673700) (lf 140203773452495) (lf 140203773452495)) (lf 864790093561856052)) (node (node (lf 87045020344130017658339344) (lf 1035947767908565082) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613965) (lf 7231799298206673846292) (lf 1613965) (lf 1613965)) (node (lf 3162371) (lf 909835988728627270) (lf 3162371) (lf 3162371)) (lf 8486313005409049673752))) (node (node (node (lf 614411) (lf 100063074762796) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8781325793804024987656) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 909809593067372566) (lf 16711950553) (lf 16711950553)) (lf 3162443)) (node (node (lf 29139004465171) (lf 8043735278220454035508) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 118756382998536) (lf 12953526455) (lf 12953526455)) (node (lf 7181459491) (lf 7305649331493499338784) (lf 7181459491) (lf 7181459491)) (lf 85770966892555)) (node (node (lf 85232590831888008332066826) (lf 954868681635692608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 693631311650439180) (lf 6644359235) (lf 6644359235)) (node (lf 679987) (lf 7453376409769309945894) (lf 679987) (lf 679987)) (lf 100064618741814)) (node (node (lf 8265006124671624773784) (lf 1144037459111002208) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13893198023) (lf 1044923084412551188) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 1044943978355015748) (lf 3293449) (lf 3293449)) (lf 9371981900930087698456)))) (node (node (node (node (lf 1335431) (lf 810733701544968220) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 6124949611188743929864) (lf 29140078338053) (lf 29140078338053)) (node (lf 5704933395) (lf 7453376399873705295892) (lf 5704933395) (lf 5704933395)) (node (lf 3424537) (lf 999917878088810570) (lf 3424537) (lf 3424537))) (node (node (lf 1695889) (lf 1008926169741606956) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 7305631303900850290696) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 972888580253368342) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 117110136283269) (lf 1035926877187637300) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752142490) (lf 7453367386077380771848) (lf 12752142490) (lf 12752142490)) (node (lf 127008828350631) (lf 972885282389524512) (lf 127008828350631) (lf 127008828350631)) (lf 1116976279532273688)) (node (node (lf 86321998758028) (lf 9371981922920320254016) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 882782497342357516) (lf 1630279) (lf 1630279)) (node (lf 17114783975) (lf 1071984266072408106) (lf 17114783975) (lf 17114783975)) (lf 1035951068658057312))) (node (node (node (lf 4630814725) (lf 8486457122796149047324) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 6051198663690790535176) (lf 15503515811) (lf 15503515811)) (node (lf 186922681532436) (lf 1071984264596013076) (lf 186922681532436) (lf 186922681532436)) (lf 3227943)) (node (node (lf 2214731785) (lf 136347495727148) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 6272640657369000624136) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070879) (lf 972868789312208922) (lf 14967070879) (lf 14967070879)) (lf 3408241)) (node (node (lf 1253401) (lf 8043645207327418089526) (lf 1253401) (lf 1253401)) (node (lf 11732696719620923834398) (lf 972891877848776712) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1630361895557480490) (lf 909817289648767012) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 123154362794028)) (node (node (lf 10671579287) (lf 1117009263874310228) (lf 10671579287) (lf 10671579287)) (node (lf 14698537163) (lf 8781559983183671934988) (lf 14698537163) (lf 14698537163)) (node (lf 1720444884563640414) (lf 118760812396592) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 810731499300421656))) (node (node (node (lf 1122439) (lf 98962757812268) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 6051207670890045292552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967005335) (lf 972867689532129302) (lf 14967005335) (lf 14967005335)) (lf 3522871)) (node (node (lf 3422740499) (lf 819754095744565300) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 7453250292487068925960) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958062288) (lf 7305793443383040573466) (lf 123709958062288) (lf 123709958062288)) (lf 3506553)) (node (node (lf 119307817394325) (lf 9371927874227233570870) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356162593) (lf 8781316788803793485836) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407076245678) (lf 891803990382477350) (lf 131407076245678) (lf 131407076245678)) (lf 1008905281906409524)) (node (node (lf 106113677910173) (lf 1035947768177016922) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436465223) (lf 972859992816402452) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 936859785516154954) (lf 3260675) (lf 3260675)) (lf 7084369463003828371480))) (node (node (node (lf 1663115) (lf 981890277923356716) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 693629112627183624) (lf 7449485359) (lf 7449485359)) (node (lf 123709622493337) (lf 882806692101259286) (lf 123709622493337) (lf 123709622493337)) (lf 3375445)) (node (node (lf 46732801155093) (lf 954862084565925940) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 855785093397463048) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542276) (lf 7305658338692754096160) (lf 195719848542276) (lf 195719848542276)) (lf 9060515851)) (node (node (lf 10537361555) (lf 981890278594658368) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 972862191302819852) (lf 15235326147) (lf 15235326147)) (node (lf 2023603) (lf 1044943976341749798) (lf 2023603) (lf 2023603)) (lf 981890277923356679)) (node (node (lf 2617548835) (lf 7517061220) (lf 2617548835) (lf 2617548835)) (node (lf 16040845519) (lf 7305658332095684329492) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 1044949475913236548) (lf 3260685) (lf 3260685)) (lf 9372062965723380514840))))) (node (node (node (node (node (lf 286731) (lf 981870486713892892) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1144040757645885542) (lf 11476967587) (lf 11476967587)) (node (lf 7584096337) (lf 8781415872393642328084) (lf 7584096337) (lf 7584096337)) (node (lf 3244303) (lf 972888583474593862) (lf 3244303) (lf 3244303))) (node (node (lf 9887652997286160605194) (lf 105560632983596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7449600047) (lf 7674539163777948139528) (lf 7449600047) (lf 7449600047)) (node (lf 52232909905947) (lf 7305766419586253045782) (lf 52232909905947) (lf 52232909905947)) (lf 3359067)) (node (node (lf 99516339626131) (lf 8486484157588052852788) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 118759604944904) (lf 16711622837) (lf 16711622837)) (node (lf 61029808365607) (lf 891800691847594016) (lf 61029808365607) (lf 61029808365607)) (lf 702645113813434392)) (node (node (lf 1286173) (lf 9371927879724791709760) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 972865489837752332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023543) (lf 1071984265803972646) (lf 2023543) (lf 2023543)) (lf 105562176880704))) (node (node (node (lf 7158066364012550996100) (lf 7084369465202851627036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 7231754255613330292744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295916739) (lf 7674755343157132083220) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 127558248759390) (lf 3244315) (lf 3244315))) (node (node (lf 1433735) (lf 1117012562409111596) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 1044923083607244808) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701855) (lf 1071984264730230806) (lf 69825498701855) (lf 69825498701855)) (lf 3457381)) (node (node (lf 7822230220957885309060) (lf 1035926877456089140) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532509) (lf 8781532959386884407304) (lf 532509) (lf 532509)) (node (lf 9076870068535266394278) (lf 972886381901168672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85770967580700)) (node (node (lf 6375612447) (lf 1144019866925006912) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 936849886958714892) (lf 15503843527) (lf 15503843527)) (node (lf 2023607) (lf 891820483057057840) (lf 2023607) (lf 2023607)) (lf 9060614244))) (node (node (node (lf 10000375941) (lf 1008892085552283676) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 7010429355525432049672) (lf 12416508041) (lf 12416508041)) (node (lf 118761551708308) (lf 8781343815899115896854) (lf 118761551708308) (lf 118761551708308)) (lf 3195179)) (node (node (lf 5436219409) (lf 7517061164) (lf 5436219409) (lf 5436219409)) (node (lf 101167217803412) (lf 7305658325498614562824) (lf 101167217803412) (lf 101167217803412)) (node (lf 1843297) (lf 972870988335497242) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 1261025489527685140) (lf 9150449851752004452406) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341567) (lf 127557845450760) (lf 17114341567) (lf 17114341567)) (node (lf 62129856929839) (lf 7305793448880598712356) (lf 62129856929839) (lf 62129856929839)) (lf 7113900043)) (node (node (lf 14966841503) (lf 1117009263874359380) (lf 14966841503) (lf 14966841503)) (node (lf 14027415693) (lf 1071984264059142156) (lf 14027415693) (lf 14027415693)) (node (lf 140204310257855) (lf 130856380121136) (lf 140204310257855) (lf 140204310257855)) (lf 83569997611032))) (node (node (node (lf 1677795333) (lf 1144013269854748716) (lf 1677795333) (lf 1677795333)) (node (lf 26941055131685) (lf 7231799291609604079624) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568621060246) (lf 972868789043773462) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3547567)) (node (node (lf 12013707411) (lf 8265006135112823734324) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8781415865796572561416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 7674755346455666966554) (lf 1859683) (lf 1859683)) (lf 3359103)) (node (node (lf 119307817394313) (lf 1116992771199942710) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953567392) (lf 7305586270103599759372) (lf 12953567392) (lf 12953567392)) (node (lf 202317723713616) (lf 7305766428382346068006) (lf 202317723713616) (lf 202317723713616)) (lf 98965107114036)) (node (node (lf 106113677893777) (lf 1117012562409291866) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449731147) (lf 7674539170375017906196) (lf 7449731147) (lf 7449731147)) (node (lf 3514795) (lf 972886383914434622) (lf 3514795) (lf 3514795)) (lf 954846690597830680)))) (node (node (node (node (lf 548899) (lf 85769020866588) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1144050653250650218) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078771728) (lf 891813891221798932) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3195157) (lf 1044949476047454278) (lf 3195157) (lf 3195157))) (node (node (lf 647179) (lf 1008922871206674476) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 8781343808202534502408) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 8191237156723686408214) (lf 122610245066907) (lf 122610245066907)) (lf 3490139)) (node (node (lf 99516339658901) (lf 9371927873127721943092) (lf 99516339658901) (lf 99516339658901)) (node (lf 136902151184537) (lf 7231979435594699227144) (lf 136902151184537) (lf 136902151184537)) (node (lf 13208400242012121219142) (lf 891813892027105312) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 864774700399067160)) (node (node (lf 18143888187405) (lf 9371954901322555981888) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 7305658327697637818380) (lf 55531042021443) (lf 55531042021443)) (node (lf 8523800679) (lf 999892582073237546) (lf 8523800679) (lf 8523800679)) (lf 116555346771979))) (node (node (node (lf 2483101701) (lf 864776897073512476) (lf 2483101701) (lf 2483101701)) (node (lf 98967120789636) (lf 972854494452875272) (lf 98967120789636) (lf 98967120789636)) (node (lf 1728659) (lf 972891878654083092) (lf 1728659) (lf 1728659)) (lf 3244321)) (node (node (lf 1695919) (lf 123152416636972) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 7010501413119470108680) (lf 12282388627) (lf 12282388627)) (node (lf 15101321435) (lf 738675004505620506) (lf 15101321435) (lf 15101321435)) (lf 3391851)) (node (node (lf 84022336846697872777953286) (lf 98963563561012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 8191246156226359771144) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 972891879459389472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105562176487468)) (node (node (lf 4228112407) (lf 981901274113589332) (lf 4228112407) (lf 4228112407)) (node (lf 5436399625) (lf 972885281047347212) (lf 5436399625) (lf 5436399625)) (node (lf 3080313) (lf 127556502716464) (lf 3080313) (lf 3080313)) (lf 136348502524016))) (node (node (node (lf 13221666949) (lf 1116978477548781596) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 7674512142180183867400) (lf 15637717129) (lf 15637717129)) (node (lf 14564352199) (lf 7674566193072293806102) (lf 14564352199) (lf 14564352199)) (lf 3326251)) (node (node (lf 14026940553) (lf 139646433361964) (lf 14026940553) (lf 14026940553)) (node (lf 65424633159703) (lf 8191102041038283653128) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457250336) (lf 936833390257504282) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539315)) (node (node (lf 88520954929301) (lf 954863183674900534) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292335) (lf 5534689831825006821388) (lf 12819292335) (lf 12819292335)) (node (lf 69826438324303) (lf 972886382169604132) (lf 69826438324303) (lf 69826438324303)) (lf 139646432804871)) (node (node (lf 53330676293661) (lf 1008926170010091610) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712325) (lf 6272568606372032331796) (lf 1712325) (lf 1712325)) (node (lf 140204243140798) (lf 936856486981271620) (lf 140204243140798) (lf 140204243140798)) (lf 6715425574329711493144))) (node (node (node (lf 106507) (lf 1008906378532012076) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 972859992011096072) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101272277) (lf 972870988067061782) (lf 15101272277) (lf 15101272277)) (lf 3342663)) (node (node (lf 14161240211) (lf 864790092018352180) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 891787497708060680) (lf 12416639157) (lf 12416639157)) (node (lf 6778806307) (lf 8781587012478017601562) (lf 6778806307) (lf 6778806307)) (lf 3473791)) (node (node (lf 7969822190145161576584) (lf 954868680830386240) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5033730115) (lf 8781325796003048243212) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 972885282792177702) (lf 974947) (lf 974947)) (lf 954863185621057590)) (node (node (lf 123708011454609) (lf 1144037459110953056) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027448519) (lf 7674566191972782178324) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529)) (lf 1116976278525476888)))) (node (node (node (node (lf 1335429) (lf 7084360458003596869660) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 5682227753418909384712) (lf 29140078338083) (lf 29140078338083)) (node (lf 1728595) (lf 7674728321559367811092) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 1044957172628963398) (lf 3277079) (lf 3277079))) (node (node (lf 1187975) (lf 116555749425196) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 828750301493461000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489244826) (lf 972886381230080022) (lf 122060489244826) (lf 122060489244826)) (lf 3408225)) (node (node (lf 99516339626117) (lf 1008905280094470196) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259547) (lf 972881982243979272) (lf 12819259547) (lf 12819259547)) (node (lf 135805324288199) (lf 7305793446681575456800) (lf 135805324288199) (lf 135805324288199)) (lf 83571944226840)) (node (node (lf 88521223348365) (lf 1116998268758032448) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295802051) (lf 972870987395973132) (lf 14295802051) (lf 14295802051)) (node (lf 16712130791) (lf 1044943976610185258) (lf 16712130791) (lf 16712130791)) (lf 119855828041818))) (node (node (node (lf 4630618117) (lf 9150449837458353291292) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 5534689829625983565832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 186922681647172) (lf 127557845549076) (lf 186922681647172) (lf 186922681647172)) (lf 3227941)) (node (node (lf 2214731789) (lf 126450683117612) (lf 2214731789) (lf 2214731789)) (node (lf 3557072917) (lf 7674584199774221926408) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862863) (lf 747682203760377882) (lf 140202833862863) (lf 140202833862863)) (lf 3285391)) (node (node (lf 12282175639) (lf 1144013269855240244) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672815) (lf 972888579313844232) (lf 69823216672815) (lf 69823216672815)) (node (lf 1630363545429098570) (lf 7305676355290286866468) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 119855827861548)) (node (node (lf 10805829783) (lf 9150593983432754987092) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 972886380558991372) (lf 1663051) (lf 1663051)) (node (lf 136905708339384) (lf 999907975236206640) (lf 136905708339384) (lf 136905708339384)) (lf 7084252369413516525592))) (node (node (node (lf 188423) (lf 954862082686615596) (lf 188423) (lf 188423)) (node (lf 127555698213000) (lf 8781316786604770230280) (lf 127555698213000) (lf 127555698213000)) (node (lf 14967054487) (lf 7231862349700968775702) (lf 14967054487) (lf 14967054487)) (lf 3309873)) (node (node (lf 1812111379) (lf 8043600170231632674868) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 828755799051681800) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025179297) (lf 891813891624452122) (lf 123710025179297) (lf 123710025179297)) (lf 3424633)) (node (node (lf 101715631349911) (lf 8486484158687564480566) (lf 101715631349911) (lf 101715631349911)) (node (lf 9371810785588483047582) (lf 7453151215494289850380) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140203773452463) (lf 127557845680164) (lf 140203773452463) (lf 140203773452463)) (lf 954862086109429812)) (node (node (lf 87046200935750735069642768) (lf 119853881786458) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114362766885004) (lf 7305586274501646270484) (lf 114362766885004) (lf 114362766885004)) (node (lf 3195139) (lf 936857586492899398) (lf 3195139) (lf 3195139)) (lf 810731502924365848))) (node (node (node (lf 1155211) (lf 1116992771199516716) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 6051225685288554807304) (lf 3288719403) (lf 3288719403)) (node (lf 15101272217) (lf 936831191234248726) (lf 15101272217) (lf 15101272217)) (lf 3195211)) (node (node (lf 46732801122323) (lf 8265096207105371308084) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719513) (lf 999873890375565320) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504007363) (lf 7674584212968361459744) (lf 15504007363) (lf 15504007363)) (lf 100064618266635)) (node (node (lf 10404368996933625331722) (lf 9150539929242110165056) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5570650179) (lf 7305604284502109274124) (lf 5570650179) (lf 5570650179)) (node (lf 1666396739890462770) (lf 7674737338654227218470) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064887177270)) (node (node (lf 8265006124671624773776) (lf 9372063005305799114848) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16040714443) (lf 7305649324896429572116) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 972888583340376132) (lf 3178765) (lf 3178765)) (lf 1116976278525526040)))) (node (node (node (node (lf 1597575) (lf 810733701947621404) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 6272523563778688778248) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107586627) (lf 7674737328758622568468) (lf 6107586627) (lf 6107586627)) (node (lf 3490073) (lf 999917878491463760) (lf 3490073) (lf 3490073))) (node (node (lf 1302667) (lf 119853479051308) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 7453205256490795139080) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034767) (lf 972891878788300822) (lf 53332690034767) (lf 53332690034767)) (lf 3539297)) (node (node (lf 6641530511650192507012) (lf 98963160858676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12752076954) (lf 7674728314962298044424) (lf 12752076954) (lf 12752076954)) (node (lf 135805726941351) (lf 8191237162221244547104) (lf 135805726941351) (lf 135805726941351)) (lf 1143997877296545816)) (node (node (lf 87971467526284) (lf 105560633327680) (lf 87971467526284) (lf 87971467526284)) (node (lf 6912794691) (lf 891789696731316236) (lf 6912794691) (lf 6912794691)) (node (lf 2089207) (lf 108863999754288) (lf 2089207) (lf 2089207)) (lf 123154362876000))) (node (node (node (lf 9463472261) (lf 9150539909450900865052) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 6124985639985762959368) (lf 15503646887) (lf 15503646887)) (node (lf 119311307530389) (lf 693636809208578070) (lf 119311307530389) (lf 119311307530389)) (lf 3260711)) (node (node (lf 3288473609) (lf 139646433263660) (lf 3288473609) (lf 3288473609)) (node (lf 101167217918116) (lf 747672308155727880) (lf 101167217918116) (lf 101167217918116)) (node (lf 140202699612367) (lf 1044926383350136858) (lf 140202699612367) (lf 140202699612367)) (lf 3441009)) (node (node (lf 18143619768341) (lf 8265006136212335362102) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251527134608588390430) (lf 8191291192222633558024) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1957999) (lf 118758262046756) (lf 1957999) (lf 1957999)) (lf 123151745122315)) (node (node (lf 12819095707) (lf 1144030862041186388) (lf 12819095707) (lf 12819095707)) (node (lf 14698504387) (lf 972891878117212172) (lf 14698504387) (lf 14698504387)) (node (lf 1720444884563640382) (lf 118761215098928) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 864774695634173976))) (node (node (node (lf 1237127) (lf 1035926877187244076) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616842) (lf 6124994647185017716744) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16577716423) (lf 747680004737122326) (lf 16577716423) (lf 16577716423)) (lf 3277119)) (node (node (lf 5570224147) (lf 9150404814656219037748) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 7674611221371986198536) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709958062240) (lf 7674728324857902694426) (lf 123709958062240) (lf 123709958062240)) (lf 3539321)) (node (node (lf 101715094446217) (lf 9150593966940080570422) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047604256) (lf 6124994649384040972300) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 139654017433774) (lf 936839987327270950) (lf 139654017433774) (lf 139654017433774)) (lf 98963160465415)) (node (node (lf 123705863954589) (lf 1035947768579670106) (lf 123705863954589) (lf 123705863954589)) (node (lf 6376005711) (lf 8191029990041315360788) (lf 6376005711) (lf 6376005711)) (node (lf 3293443) (lf 118761215950928) (lf 3293443) (lf 3293443)) (lf 819738702179123224))) (node (node (node (lf 1155085) (lf 1008911876090232876) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 828747002958528520) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930329) (lf 891813891356016662) (lf 136904298930329) (lf 136904298930329)) (lf 3391829)) (node (node (lf 46732801187861) (lf 9150539922645040398388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 882806691161735176) (lf 12953526453) (lf 12953526453)) (node (lf 195719848542244) (lf 7674593220167616217120) (lf 195719848542244) (lf 195719848542244)) (lf 126452897726475)) (node (node (lf 14698127515) (lf 8486484164185122619456) (lf 14698127515) (lf 14698127515)) (node (lf 13624729795) (lf 1044919785340747788) (lf 13624729795) (lf 13624729795)) (node (lf 1859795) (lf 972888581327110182) (lf 1859795) (lf 1859795)) (lf 981890277923356683)) (node (node (lf 2885984291) (lf 136347495776356) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 7674593213570546450452) (lf 1712209) (lf 1712209)) (node (lf 3293453) (lf 999917877686157380) (lf 3293453) (lf 3293453)) (lf 810733698323677212))))))
set_option maxRecDepth 524288 in
private def p24784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba631e823685c30b842be82e89c9f036c0994e3180de3ada41ac06f1d851b9602c86e48dd3016475746e380c6394a370c04100d91b660398ed68da3068c75646cf85063bba366c3e51d751b2e03c8e4e8d87068c74946b983463ae235bc06f1dd90eee13f8ebc80d70154035417380e205ca11bc059046d0216037808484bb01cc12e417580e205d20bcc07102f102060378080874701d41dd405b80b60e8a11dc059047504ce02b81328263015c098412f80ae04ba1dcc0750771020e0378082810f01bc043426180e6098212fc07304bd05de03881768d6b38c441a46a58db21b2a30ec6d90c391a7636c86a48bb31b442ec46378da218da301c6e10c05175637085d48ceb1b8435a46678dc219d2332c6670cc9188633386208d371a7434d468f8d3a1a3a342c69d0d0919ce34e86728d671b0c35946ab8d861aaa338c6c30ce11a9e36186a68bbb1ba42ee46ad8dd21ab2331c6630d711a4e33186928c631adc31845d78dc6175a31ac6e30c6915de36785768d8f1b342bb45dd8d8e15da008c5dd002117662ec80108baf175c00845d58baa00420d0c1a11d653a3e2cc8e8e9cd701ec735428980f60a22120c0610481099603d82648753018c1d4413b80be04ea077c07901dd061603c8184808b01140b34e2b80c238aa768c2911da13a8e02f81b702ae04ea0a7c1b700be053c7514eb380e2035c0c481728c2b02fc30a464785fe08ba046c077011903267598646807f00fc02e80c89de706ec26b81f29de3034420a4edb898a1a46215849a8c533b6c31446618d22198233cc6630cf119062fb86238dc2188a304c06f017209cc01a80808bbf00442ef86408473016411c406d80ba01b2049c60901253b9e00880811dce17ea761cec3010927a62a089e88c0b024c33b86049d5f3abc04946778dc619da1e0c07d07813bbe0d580711ddd19ae1128323052d181e04986070da219ac28583a29d430b347504eef81b60b342ed4eed80560212775c5f10c913ba6015826b1d86020276bc055005e07fc76b82608c1b18340494ee78da21762749c055028604c2301c60301251b9674982388d931b9436485769dcb0154017806a9d73050c05e82791d43015475c86910c8208dc00580031d413ae602a85f50c323ae2757ceaf0475197e35b865e9dc73ac43134ea78022024c75385d68c9b1a44326466f8cc619ba761cec301253b8630280929d53024c75481729dbf17c42fd425b80e6096a76eceb10c5d3b6e35b864a9db3193434885fe8cf71624250865c8bc7178c33d4ed78c9a00442efc6910bbd3a3620c8e8c8bcf179c3424e619cc2133276ac6eb0d131b9434446d78db21b5a305c60b012519fe372867e9da707ac1b346c181961b02373c6e90dce3a22768c3f301610b5e02f81c305ae04ea322c6e10c8918f6368863c9d9b18bc2f8c6d10be1185602c8ecc8bb7015c04986070bb618540994ecf8c8e3acc14c4ecd805a01aa2fcc6e30bf1194632882989d9738dc3504ebd80e601641008ebd04ba18ec764c6e30c8d3abe757863c9d8f07ac1b44ec580b23af2761c6030dc217da460c5431181178e04985e30c193b0630380929d7f1b443354ebd840208e275dc3710745056602081589d7301ac000812e9d6f020414b8eb58bf23ace37186528caf195c0494eb18da21852757c6d10c0d195e3048617025d17862f086568d8301dc0cb86c08c231b843084ead80ae00bc05e81431ccb01ac0498e650bd93a7635b86288c733a7431c4eab8dc218e2312c6e30c493aa63128ea78dc61812752c0930c0e176c30a81309d47038c09d4ea1825e01ac74fc6111d3b1b842f6460f8dc6183a74dc0c31d213a662f086409d2f39742364e958dd61abe37286ae9d27190404985e10c153a4614b865181261944732c6e10c051b06023808c8bcb179436040c9819201b271dc5891c7519762038e648bd317a432e4e8f88e216e2746c4390d0a16b42f3c5e70db917ae2f586e69d17162c2d44e898b1217022f5c5eb0da616b2743c2a305813a162c485ac9d07108c2388e7e9d0316442e04309821e0c2273fc11b088d1966374865886130a9418482c09cfb15d41694e7b884611cc08884469cf30a9408a82c08d971b2c2bb46818db21a0273bc5950b99187e2f3861e9ceb19f4343c6e90d0d39ce24585770d161b643654e71863a0c7c15882649cdf008401184fa9cdb02240f4819a9cd7084414682649cd3079c044819a85130a241324e678b7a159c37386e90d7539962d48e638996398636b86d90d31397e18e832100f6081c14582649cbb01f41fa837f0781396e17f82be9cb3026404e84c50b3e11a272bc09d015a07ca105c20b08d1395603185a30751056602e80cd02b201b230bc6b70c2d394e1d485130a2e1612728c2a5057d393e03d8320841706ec2cf84c48147028c05480268413082410585849c9b16cc0b484809c9715e42bf846682cf033402e816700d907ee071812083eb07ec04c81f49c9316542dc43f187e21052235c0ab03ed1196235857b08c9391e23384650b4639161f78e4380c60de41d44e41837613641f884c49c7f16ac27f8e3d8daa1a8e37286a29c7716ac2df8e398da638de37486e681df03bc0c24e358b1a16b2719c975064a225a718c327065a221a41ac835064a2042717c4270852009a716c2930ad938ae10682890481) (q (ReplayFast.packedGroup 6 0x2f24283806b01c217ba283c03107aa2f52070c0730402016403585ed1d563b1428285930a0e0b4c32d86c901c2175c1b583a8856f0b2432082b686ef00b402a8615040217b43228eab1d8a164c16985e91e0e01cc2788e5d193a14d4623857701ae0ddc2ea42b782ae160c0b4857d08ce06e41b08ef7056d17c60dc83611dee0c541528784856f0ac41598317054a0c542be858302d2055c234806308ce0fe40ad8165027a0d840dc8785014209d4147835317ca31bc2c1857d08ce11a41bf813d17ce0ada1bfc06307f2009c1bf8edb03ca023215bc049185a19242f88c6714be0adc52e4c678c2a319a616c26104ba080462a4be78afa160c234846707f204f45f38edb03ca01cc1ea808d0052327429a8a7518d2311c64980550c2a080406b836f180f175c2f74be780c60dfc72e8027095e022c0fb4be5942a2dbc5b08b5f0c2a08042f6864504c214d45b48e5d14d712bc52cc19d03ed1e161b081b91e4602c45b78b6100fa2da433ac5350f0a0c8c3b246418b0605a42be815708ce1274234815b02ca04f41b081b90592026c05980d101960d5c2dd84bb0b920c5418b8ea90c8229645a78b61142a2dac5b782771f1615941f085ed0cea154c29a8e5d16d129661ce8bdf18de00cc13b826b14d6097c324864d0be217fc0358081031a2962535c26b1cba2f9453a853514d52f960198b5d80d617bc2fc86b68c8319045a9806f16ba300c5f38c3504ee06a406d8ea507ce39746134b5d80de2d745f28c070352036c13e8b9896bb01bc13b8be90352036c75283e107b639746164b5396a62d745a88b5900e609dc0d480db17330f84752464181aa19047758b99172a2dcc13e83e100e206a47524eeb81aa01cc13b8eeb035204c475286170be63e2c51683e114693e2e016806a9dd709dc50b8b7b170200b4035856507c217b433a85531d9f14d472e8b788c833bac3208f8514f62a3c13b826b0aca3b3c7c4cf8104b629dc100824314f13a9602b8ea48c8300cc06a8adf0c822a1a775cf891dd519060c681a904d605cc32080809dd73e146778cc51f1609f413582010c2a3bac12d4f8b997609246764f898066035403585ed0bea18442f08131012206a46784f8784d6080412d4cf199e2331c2b2826b05313aa66068f8700aa371c63c8d8d174636fc66883e105020354039818d03523aa27c3ca7d14422bcc5318afb15aa01c40c680d70352015c1f082811d513e1606a818d1f0706a4759862702e53e060ff826f04b53dfe1b08165054a3df6189859904a216d27afc4f70b4a1612064c277052e032412d425d84ee07fc133825c9d6b09cc0428eb505310a6e2b2829a87eb0fd47af4bdf97ba2f7c2298bd685e7166c17985b88b8b152c2788e370d5a17147bdc539065e096418d4f798d1e1bc434686b30a8614dc2b785bc8a9f0d04155831a895312a42a785bc9eef38dc2de4f75880e399a7b9c1c909993dc627484fe9edf1a6c3784f6d88fe137a7b5c10f05813da6087830505813d9e2c48e8c824f10ac24b4123824e00540914f6583920da27b1c5430b7d0b9617982e49ec30a2c1ab4f5f86fe0ea27aec5990b713d6e34e86b09eb310942234f578daa3a127aac2a506413d4e33f86a309fa15cc21b4f51854a0b127a7c5a708d93d3621184469e97169c09b82e48a77150c29d4f498d2e132a246c4a109193d1e36a85ac9e8b05fc24b4f438ae216b27a0c11908913cfe0f481df01613cf636b8e349e77046c1624f398522157279bc59f0b9d3cd6152831a9e670a34798c20704c93cbe17f8e509e5b01d4039866c9e571b5c3584f298d163c9e36b85ac8cdb13ac29e400780b219b475f8e991d82001c11c4f2580ea0f9c3014f2380ee032c0584f2182d2310a768c0d11da12e8606080b5017e2e8219dc27b06ba0cea6d5c3ad1b552ef65de850b17653c7e03c84b7096202c400d81849e3b12e4247c42b092903be24780ee82a706f40a9813a9df306bc166812e9deb09fc1008ef49d7b02fc13f82011d793ae621584af0929386e13f82011d71000e2fc8ec90005382613381ff1df1177e2ef82389c0b38241ef83e91c09382670d83dd1c1130a6614814119393c6e1c183810b093c661f783a89e2f108c2224f1580c602c231cc1fd1dca18e411b4f1387c22ef2788c5ed07be180a787c59f096a173a0e2c1c5027518ce31982249da313640fb41c38386017c7684f0d8a0a0ea2316c1d7010617e43164f0b86f60e6a16fc2df05b61612766cecd03ad3aee1378eba9e1309ac75c4efd80d617b43088efc9ddb3bb42f64ef58c2a17b43228f069dbb3b740984ee3820e08ac0134c2b82623b8c0ba43d987b2309c1ef83e1185630b40e38ef49e0f09a412e4b57817e1854035802b16ad3af6135802b1d7918a60b9862904c13c16104822e9d8702fc13b82671d85010e021806c856f080413b8267007209743248637056d3c0e2cf85ca9e03070c77fc0e302753bf60d480db02613bee2748e3e9df309dc767825c9def172414883569deb0a4405842b7856e0892001c08100060972777c5f100d53bb630886c29daf0de41cd4ec383fe00bc75ec25d1dd601aa75dc03503fe3ae60408eb79db20972759ceb102613abe1be80269d3f3a7c035437b86fa0dec2c240ed85ae03b41904ead8b3e12d42e54e938d36132a729c2791c6302e401a82731c61) (ReplayFast.packedGroup 6 0x11a42da83f91dee12bc12485311cba0ea400c8379088a04946218be90282141c668402985920d8400782a506260acc7518317009606e40148049142e032c0fc84751511021e04d81f8809301c4025857d0b060d840dc8315054a01240fc81f5016603440658187142a288450f8a2d00ae06a40bb82771d3a024c1ef83e114623bdc51a404986c20c4c0dc847508ce16d42348ef7096a12bc1268e5d06ae026c0f8818715ea29bc0bb862b0c9a2d2455c8ae1166e14d412e4029801e15f42c18361059201fc024817100520c5415280ed062611d423385b508d20fe425784d90a6239741d4837907ad00a6164800f0092012c2be858306c206e40fc81f50166061c18a82a505660ac41898ea302ae00a40438a6315da05dc01b80e19d3a17f40414087816609ac13b808701c2096c7c085f70402188c0bb8a5d0486297a014c0b3030e055c0b2802900a2020c2fb86450c4605dc5318a5d04ee3e020bbc1a901b605ca0b2c095012e0b24189817100fe009c1bc846908e204940ce415794c22b540d480db02e63a742fe8087010609cc014822f155503860598097012a192c3268e9d0bfe02040148001006600dc013817702e6120c0d481ad146e299c538812506f211c472c40498092012e1b081b9019a3dfc0fc8475054a0c4a024c04906c206e40fc81f50166061c18a831714f629f41358277010e3b647c440498afa160c1b081b9062a0a9418b8a7b01da0c4c23a84670b6a3bdc26c824d151e2a1c53e8a77050202ec2b280351d69003e2be858306c206e4164816502d2056c0ab846708d20fe403186411dee0c5c1bf804900fe038472e804b001e2a1451c8a7b151e00cc140853503ee0a3c53c8a7d040202e41358eb70109003e09e816502d2056c0ab85830afa119c234864106c20c5c024807f01c239740258a6f03720fe4031837f05920d8477b800f1f0a2932007cf850352036c09886130cee3b245208a57050214d41f3800e82f30f9c29a82810176020c2fb86450cce003e1d1800f04c1012e2be858302d2055c234846702b601241ce849d027a00ac05a804b02f201ac2f785f9016a00ac041818d17bd05e60ab83171e41012e02480b5005601fc0dc857d0b0605a40ab846908ce0fe4031864106fe0b241b083171dee04f4025817903ee09d403585f50bc233c466841f786c2056c2c181690afa055c23381b9062e0d5c25a8a5882f30b2409e816902b6160c2be815708ce11a43208049009606e41b083f900c60dfc18b807f01c239740bc81b91dee07dc76884b519ce331467783570a6a0a3c65d8ebd199d05e603f815b033903860dc8a6a809700ac05a8efc809306e42be858302d2055c234846707f2018c320837f05920d8418b8ef702b6059409e80e1009601c40d480db0262184c31282091e4609d40bc8483071a01241ec82b70aee02fc75283e707a630d22bbc3d318150ade09e806303720fe4791827507b204c430b85f3056e18542bb8dbe87b303041ed8ea4856f00b403181b907f23c8c1478275027a04c475880571dee0adc6b083e71d8203041e98d5e856f04c430b85f3056d01261c6857d0b0605a40ab8469059206e41b0846707f2018c320837f009603840d480db027a04c4309862502f2120c0ad8165062e08240dc83f900c63974791828f04ea01dc09e80db035204c430b85f300e20d4c0248e410b2602fc75283d90c2a35fa2c9cd3d1b760304772438d859206e41b0858302d215f40ab846708d20fe4031864106fe012c07081a901b604f409886130c4a05e42418e5d02b6059418b82091e460a3c13a8ec91d620e345788add159208041a9825b0092099c55a438d80c606e41fc8f23051e09d40d4807100ae0dfc16483611dee05941c68abf15aa2bec100853504c10e3603181b907f23c8c13a837f06c23bdc0b2838d1d82031c2bb8adf168614d412e8ab7049a2d022bbc06303720fe479183531c810e360dc8ef707ce0f6c1e98b4286ff01ec14580b0841304f406d81a900e208240c38f82856f02fc035420983723bdc0fb8ed1096a0d5c13a828f174604c430b85f3041228d451680c7173108265d08b530c2a2e4a025c0e103720d842c181690afa055c233864108d2018c1fc815b02ca04f4025828f1e460822025c315059206e418b8ef7027a012c53582b680970ac4159831503720c5c77b806307f201dc791827506a601241bf8029009633442bb8057147229ec53c8a8114ee0354039820104ce096c32486370bb20e34113457780c60fe47918275027a02fc1e6857700d617b43228cc70402096c1338cb28aef32d46608cb9195614d4761450797d2331c06a8cbd0c2a17b4016805700e6080477a85070baa33ac1b78ce08a0f14d467442b796e62dd45a88a1717022dc47678ef484130b240dc8ef706ae02c425a8315054a0c5c0fb81870412035406d8b50841301f47c18b73170219d45bc40e182ae056c0708bd116c6055c0b28a63056e03041e98c76809301242c1857d041201dc0dc82b306fd0ade0ab81650afa160c0b4846900c606e423383f91e46298c016828b18d60a3c62f8275027a0c5c61f80d700e6080402c806b0bda3aac2ea8ec506d63c32070c2c903720d842c181690afa055c2338ef70c8211a403183f902b6059409e829d065e17c413a828f05160adc5e68b4f179e28dc5f180bf062e))) (q (ReplayFast.packedGroup 6 0x367413581410f95082618981ad054a06e4197849d095e12d426b83570142029c147828b064205c40c8817d058a3a8c10a822d0456009c21681f708d215e42c385a306ee08244e189cd138e22644bb89cb0a960e0a1bbc37707b216b41ce83e78dce1b4a1ecce291b0a142c709439d940e27ec1c6c4eb1c7d0dde1bf8377141628244cd88c30a860e0e1498dc886ff23241bcc32513410dde13a84f10b8a152c2e086a10dd61a243578537076e0e1c1c4850113b20dae20c848a856f38f42d5427591a2098619289a88097012c4c2425f930e0c94454425d91320c944bb42098b5a1b4c71b85c1138a3bec4df41f7885a117c1c185848167017c0594157837207c40fc8003062606b40ab41c388563d120d6c46f084639fa0abc1b901da000c18982a502ae07c20bcc4eb0a01055e0dc829106ae167c77b815702ca0fdc1f9855502f20c8472f8e2b058a056412a41798322064c16283d700a23c2a0b2c37f016201e4190415780be018403180a908da15742bf852a81db000c18982a5037207c40fc824d058a0644190828b06ae167c25a85cb0a6615541bf807f803a099202ac973064a2252025c325114d01262b480298bca1b6a007c6d50cfe10e2002c6810d61000e0dc81f103f2166423a85b50b7201540018583001e0a9418b82b301da14c4233846907ea0fe477b83a900320de42228125033a01fc0148049000a055a024c31700960124544415791b60c8c4a140298fba0c8c3e7400380aa16640dc81f903e211d42dc832100f205c40c8819302fe05f4751815706ae02bc1478291005211a423284170afe10b429783c10412000c57a8465093a0cbc0b281791b8e363429a8dbc82cb07dc6064003837207e426c849d06ae0a44147827503e2061c197800302ca06b412e8d7f03862d5c10085ed0c8a3aac12d8ec504d62ef212ec25d0a6a38541d78e2284bb356c0e1cd951b36142c3fa85430fe106b60b28b37035a070c5738abd15be2b6c2b2850b0fe1070e02b80750a6a28d45998ad314ae02e4019826b06e2080406a8ee682cb001459b800502ca290429a8a56835b298429a8a74800b30a40028141194614d46374005980a14d461c400382f2000c0e1802b005a2d6a001c165035a292c5098a4114ae293c51f800507ba02e4135850b00b6000c334420984960b147be41c3841205040e141798ff21fac3ef8e811daa122a014c59903f211d42dc8ea302f2137422d802883872db40e18c6e84132d6c0e18c0483ef050463c41c3817209ac0408ed904bd06b65098a41147e02e41008f0882f307e42cc84750b6a1364233842d0a620ea20b2ca2f159a2d245708b37017200cc13585351c35055e1a984b50b96137423283f31e2901560dc81f908ea166403d828b06ae12d42e584dd03860154059c06308c901562cc81b903f20dfc23a84b508ca0fec2e540298b32161423485b507061b8a007c36103720b241978583053a15f40078315054a0c5c15983131d4600a40ab80b303e207e40c3847508ce11a42da83f91dee12d42578e5d049a09242988357075209d400c836b06f21114092816500aa05dc0d6862b180a30045fd864d0402099c12d4055817e136402a8bdb179e2f8c5e58bd90aca14d4704405580e2035c02a8c2918de328c62e85350db10156016805518ce31bc2f683770baa07fc62a416598f206b460640b380e201541b085830afa0a9418982b31d460ac418b8315009606e404d80b301a2032c1ab825d03ee082477b84b5097607d40c3816518ee357c6e08d8b0352036c0bb827f0402189c74e80930c5218f42a68ec482cb05e40bb81ad1d3a17f40b28453174600ac041416588d211c42d9825502ca0ebc604417998d62d8c63d802b02f231d472e83af18e509761ab857d0b06090412485b504ba11b429085ca84bb16042be8ef708a614920fbc361062606e404d83570b76032c06880b3013a3a8c12e8ef7096a12ec0fa818704c207dc0d482b683ef31945b58c6d04f207da15bc05502ee06b474e85fd071a00ac15b438d82ee189c31e8e9d01b601c45e08b91172a0e341008ec50126153431442b7810209ac1398d99180634e4238816484c3061c130802b056e03840bb42b7856e114c2da853107520de41d88c8c856f11a42d983af193509860c38055033a0adc0d482611cba11a423885b302ca095215bc2b7071a01c47608ee10c7a18940bb8b6116be2dbc1308ec51cba142c5b342b787ba0f8415b8e5d17750e3613b827917190ade1ed8f1284c32d845af8b6f16d209dc10083e10aca14d413085530cc6193a0d6c0d7035909761b0831301963a8c104c46708ea11c42d981f504aa05940ce41ad82823e0a0b2c04d0249055e01482c906c2160c2be800f054a0c4c1598ea305620c5c18a81b902ae07e40fa809b01660344065818706ae0594233846d0b9616cc0d68cd3197e015413c820919e62dfc6228cc903620f7c0378ee8841309e45bd8cc503ef00ac135820101023b6412d41ad8a4209020b2c3571dee12ec0b285b308a633941d78cec82cb11a42da8e5d049a09240b28b75199a330c65b8cd5195e09fc29a8eba82cb059413b8279196905960d68b7319963314656802b02c906b65be802b04d602042fb86451f0232ca0b2c5651d69055e01482c906c2160c2be800f054a0c4c1598ea3062e0c540dc847508ce) (q (ReplayFast.packedGroup 6 0x29f61d783ab00ba2bfc221805f14ca291420380e10f5e16bc36e869b14fa2b865208a81827e133253ec05f00ba3dcc0b54a598dba072434d84cc8f0f029404b813d03f22592188c05d00de01d451183cb160503860708a59062216cc238806300ba007c009878716020e6c53b478780ba007c00983af07562a02385ca7d0ee51b1e3c084070f0d0c463638a5901c20c4423880a5012e04f40fc801b00261c2c5098a17027e2b4c092830700ba2c2a569c05d14a9270e17e89c2942f017c02e8a728e17018c02f83af1936050c6954311942e0c443858a168b6f16542db470b8d8e1c3c183870a951f13a427e4a8987623222540c39b15fd29ee02e8afe94f3018c53c83af0762305253cc06300ba292c1d58a4892cb017c02e89648d8f29642388a590d8e16cc02e801f002629e41cd8a810f1629ec3cd4a8194b2007c00980e1073616cc203805d0f2229ec3d34a7d880e1dd253dc39115fd29e607086c714b216cc00f8013073629e2095c12d02563a9a53cc06314ef0ebc1d88dcc94eb007c009839a94d7018c02e8e17075e2d2a363c5990d8d29662c980e11eba0c3452c4a6180c601745a283af1c212966052809703f2018c02e801f002629045268b2d07562c843aa839a949b018c02f83af192e050c6934a418e2a101c38d47558b322312070c7550622038241dc0a500c6017c64f8e0b059a142c6f58ef71c4503862cc80e10b6a20ec3aa80a9014a025c031806100be01740fc824d0a62105459e8c9f1b02382c6a98d2f1b7e050c13c86f30e320e843684a3998ba2ae40a18cf8918b018c02f842308d120ee18687559eba03863aa883b01c223124b2c17512ca291402f805d146b04fc532496580be05d402e8a9682eb05d40a1814517a505d65f581411891038607089650b66018402e83070ef60952070c0a9014a1314241813d012e017c0fc81f3030e1fd41868a351822065c0c88a3919022e9c66d802b016a036c0d480e102e928e602e8b04946b017c02e8b05143f050464048c588e223143fa8de092cb02a404b841512c9231641d805d0152025c2d98a1f118a105459f48c5827a006c0098a39118a28d251cc05f194928d60a0814317e5287e09e80a5012e0c340fc48c5860e049241dc83b0b6611e474788c4907711e441d8a178b3216da4e1c59b0b6d20ee2d883070d8e281a3aac59508f220ec2d983070d8e1d54503477b802600741174755942e270c41d85950b661b1c18384790eaa074c3bd875a8eab165441d85b30d8e285c4e1830708f21d543bdc47100ba006c00981250ef603f452a4a179386029423c80970b2a20ec2d986c703f2284e02e8aa69387006c23c801310760c1c2388125014a025c2ca85b30d8e07e44e14a078e1e1c2e191870a938b050c0a28be0938702a404b805f082a231469889a9828605145ed49a5868e0d9a391c7210e452686030805f06a2267615582ea8ef71c443c581d30ef520ee747883a9337018c02f805d18fe2c040a18d0e9077007c009839b0152025c20a883a92cb017c02e8c81160a050c68848c58e2a1c5c3fc871091270cc4168483b80ba2c1403188299bae0eb46e747f98db23d223fac0a9012e105219dc1a506751fc613c86e48fcf0aac18e477783fa0a1411c46638b421732327c07300e22b7c321c319150d154e0d48e4e80af015c0d8860a870b10b41c28584867b16ec2e48b1506ba0cf22a8c3bd1e390eee0d480db031204fc615429580ea14d410086e504720eec32182950cc6154228cc58d0b163c3c75684b5068e0a441a8835512ca1ddc3ba89450aaa02c419387e710510b6e25a8ead1e1e11bc31385530c9e13740a782db0846118c2228e450a3216123f3c4130f733cfc27047578d661a3207fc75701fe1ee407e883a81ff03e407f87e68eaf1f4c40e80fb11f11c8e383871101fe1c2a390c7570e4203f4391475781f603e43ab47eb8daa1a8c27e47df8846169c2c247dd8b360bf42dc47cf87221e1627584fc8dcf0bc4743469189421a442b985710a6e3a542de469189423de434846d987223d4a363c30d0b6d1afe154810b05891a4625084888ceb1a7435f466981e610e2333c5970b6d196e23a8f5c8c9f108c25a859f08cd192e71b85be8c831b1c315c685086d18a62c68e3e8c4f11bc7a6462389d613fa2ffc58d1d1917f620c84388bd301f403c85e88be301dc03c819a8bd3109424d45d5893a122a2e2c5110b09164e1888f5c8aef163416985ad0bd21b7a2a9c4b509bd1536250848a8a4b01f403c86908a431a9437645078b3211e42dc420f841e08442c2445b8b0a0844190445380e609dc30543fb87fa17242b0405980b207f42ea41b3850606cc76043778172030c50c427583fa0892104c113058d055e2c785be81db06e405840a186c2368a001c003037207e40f880ed02ae082478181b9062606b4152832f06ae0284053828f05160c840c8819302fa0b147518215049608b4115802706ee09d21cec325132509d613a839d07f63a1436a86a308a6264419288b688a7140c22983250722224a229c39112e10fee462832513390e762c5839d0b561b543518f71117e0c944cc43d9934e0c94467439d8b1616ac71d86d50a921a8c7b8838391760c944ca427584ea266c19288c286ef168c27b852684eb09d41bb8549134a0c9446643779b9230f45e38ca7169a) (ReplayFast.packedGroup 6 0x142c1428ec11d7e016c006837506e6176c16782cb0f5f16a42ee86d28f4f135c5284767949e1bd653a8a7885f70e2427384fd0f35037602e84c707760bec06e87f5149d037626382fb0776018c02e80dd0a5b1fd459540dd81ba0bec1dd852d0c3b017430e86738fea2d0230ec05d0fea093455b452d87760bec02e87f51609134620a8b0482bb16bc38e40dd85f603841dd80dd09a21a6430e814d0dae017429685af0e3a058c0ae452d85f60eec02e87f5167905760ae8a968a13018402e8acd15822cec56240dd8152025c17d841501b90cf61398834839b16bc1da86730db903761dd805d167a01741dd8b3f160a038459d8163163e0db401e80dd01bf2bcc047c05f00ba29b40d18061159607f4061808f01b5037602e806f00e21bcc5168a87039a065437a40db84f2014c770860b0fe2175c74c850d0a12037406f82370bba04ac36985a90e39023e030805d159609e402f8a6d034602a40528053011e0fac1d083e3168608e459a863b0c7e175c32f80db150e124419e84c485f70eec070806100be1d9c29682fb1676058c3d787a7075a2a0405e87f51ada322c0fe81431dca1bcc2f68eab1b5209e436883a104712a060708b3b150129f60b180a5012e018453e4a8182c602a4052809700c2105453ecd1b1ada18140f981971b520d640c38e5317591e9e0b180a9014a025c03180610f4e10546bb8d250c0a07cc0cb8db306b2061c530ce5317691e9e07080a9012e018c02f8415192a050c3d3871c8f5f1d9c3d783bb14c20eb41268a6b8152025c03184151a99298629682fb01c21d9c59d83bb14c21d9c12687ae94c302a404b84151a910bee1dd87a705f520ee11c82c910750bee3d7852d0ece0eec07080a9012e018405984151b0209346a9802f03fa36fc05f827914c21c74035863906160bec2f6883b1d5608e2530c0611b0209e402f8c9f014a025c09e81431a5e07cc0fc8187032e0d647188bbe918b168c46249a981c22cec4d483ad11251ebe1dd87af1353018c3fa8e0e8f5f0eec1d687af11271fd46fe47af81c21d9c2968b3b07761fd4710452d87761ebc3fa8c328a5314b42bc85288f5f0eec054809700c61ebc20a8c1e8f5f1d9c1dd87f50f5e1ec61268bf88f5f302c6178c3101c21eb43d382ff15f51eb60308bff04f202fc0fe805f17b602943028bef1352068c35c8ee51d420b242f68c131d563bdc11c850b1869181605280970c091e9e73185ae8f2f29d460b4767877602a404b8767082a30423c8c0e100c6120422187758fea20a23b3c3bb0152025c3b384151bbd1d9e1dd80e10152025c03187670902110c20a88288ecf0eec00f801308e610241d687f50736373a204c0630fea375a1ddc06300ba007c009823507762c0453b8dd90812303c35bc443073510261dd8063046a01745808dd914ee017c63f80611ac6100420480e1028203543b385ed0bde18442fc860f1df2372c35b8ba500be018c63f80d500ba2c04016814101e601846b1809700a6004c6cf8279011a0f2c0c38dd5020201d421a8603090206a40b5819319ad1ade02e8063160200b404186b7031a335c18c8d9104d6367a3b3c05d00c62c04016805f18fe050403547278e4e32a40c68b828e4f063c0c48b7687770eec1d884070e4d1d260a18d168e4f0384363471b9bca1b3c66e470380c6017c626814117d91b1e3d687af0f4e13ac3f585ae841702a4031805f00ba11cc2118a6102da3d64105460781aa120e74f86c2883716242de43bb880e08d402e8063165e1c0c2008409165a106c09e816302d2292c54e805d00c6017c53481a301aa018456380a9014a3a94142827f05062ccc56d8b110b921314241831907762a0a20dc063046a01740308ac700be29a42008409014a025c20d8a9d03e607e41b08b11035e0b3414186cf1506064c0c88a29149601bc06a85da88370384031823500ba2cb4240805f14d2101c520813f039a292c393811b0ece0ca43a442358802102420380e1075e0eac3d785af0daa1b4c36e867f1c6e196434d8a6b0f2210f421b84cd01e615c42ba841d083610640e4879714fa181c09f82350e35181e381806100be01740298a7114be12ec3d885c10b7a06941418606846b04f438181a31d4a04c430d866f00b60c2c17d86c70eea08d44494a7d80be0174583816b090129ae1d7805d14d629f45834a6b880e29ac18583050d8e0c8c3b34a6b94d6038420387af0b5e1b7430f870307560ebc2008409014a025c030805d14822a345408acd0a6609342828af5157209e40fe86e5035e068c58b8aa315c30d840fc4a8181c21c0c3d785af0dba187c5408a8d80c2017c02e8a5f0296072c299824d0a0a298c5708a5c950303843d785af0dba1a6c30f870300c20174540814d03462a345628b4b8a6609342828aed15622b860fe87f0951b017459d8749049a290c1388a3c94d7038420387af0b5e1b7434d86d50cfe0eac1d7805d16162d1c50b8b25167629545358ae100ba0ebc2398b4694d701741d78b470756100420380e109021e4409e843714d610643cb4a6b875e01740708b4707562c9459d8a55142e29ac5468a1302d2290259dc16308861202546c1a3090603541dd8131151a184c248867716962cea302c16903f10ee630283b8969f39842d74b4b86e20ee25a4c59f11892bee3a58769043e1ea2573c2cd0cad)))) (q (q (ReplayFast.packedGroup 6 0x2c0419784b502c6018402f801b002611bc22a812505720bac3b787791ece1dc206fc09300ba018c04784af165d024e047800d01ba024c23783ad07620e24031805f01be135426d8ddb193234a40b18143022b1c441c8871681bf018c02f801b002620a47068c9502c6135c09281211a4a0af40c380bd0286068c06f8d4c8127023c00680dd00c6007c009811509aa024c0b1847d0736056a049c08f01ba003408a84d500c6007c00980930d6e056e53b8dce8127003404780dd022a135426b815b012611bc05e806300be006c009812502420af40c38a75067e0ebc64482051a8d0cfe05e805f19163524102c1a301bd056e031801f00261adc0a4cd17075e346a08ac01f002604540a483af0d6e05366fd84db1a3d0526031801f00261adc6f941158126018c02f801b002602f408a8df31bb6326422181630346049409082bd030e037c6a8411581260ebc08a846f014e006c009801d14ea374c0b18125057a0f4c6a58bb10e120994139826f1b1d04566fd8111888629d206fcecd1dc9024e00f80130d6e018c02f8093075e37cc64484d70e91024e0498dfb1916135c0a18d1a8127135426d8c8f0286347a047c00d01ba03843d18111022a023c3ce858b0b521b5433f8093075e0eb406f879108e6056a06fc05f1676058c38a80df049a1fd46458d49028629f206fcb3b1125024e06e80e10f46023c3ce81150b1616a436e861f02221bec00682051676058c38a8149029a024c1d5839f01c2017430e803d0fea2cfc02e87f501bd024e0d180e10f461e742c585a90da638dc36d867107421bec02e80530a122c8c1da850b018a2c9c57682790126197c19f85bd0f490cfe13c81a30b76172458782cd06ba0cfa102c0dd01c21e8c047879d022a162c2d486d50cfe0444006805d0fea2c141d58aff0886056e21e878a811f0454006801f00261adc06e800d022204540ad80a9012e01740478aff07561342047c0dd001a044408a820502b603843d186fb00be01740b18715011e142453387f5163e0f743d0840b0b5e1b7430f814d03462d2a047c11501c200340b1806300be168c240843f08da037438a8111040a056c3d185af0dba187c0a687a30f4216bc36d85e50152025c20a836d07561bec02e879b072609342b6808f156d08160ad80e100ba0814204cb25075619ca102c05d16762c2a0adc0a9012e0ebc0ad89a9082a378a0adc01f00261adc1d683af0152025c031805f082a20a464581630e2a050c540824d1a91045608880dd022a10241d7820500c2056c3fa8d808813045408880dd00c20174566815b040b23143ce415b81c21e8c286850b0b522d243698f770f49045606e805d0f16056c08a82051641045606e80e10f461e2c1c48114843b01745a3415b81ba03843d18111075a1e2c08ac5dd0b5d044606e800d00c60454088878b02b637c4102c3910f35056e070806300ba12040b18b0114ee1022088c21d001a056c08a80dd02221e6c38a860b00d203843d186fb0152029404b806300c2017c20a87a10b5e1b5436d86a30bca1bd41d884031ad6322427e814309d208146d38d170fe207e40d783611bc91bd6052809700c6018402f8c951c1e35dc2b68143049a349453581f303f2061c0cb835914c1182e0318a770f210dd62d3899c843b00340ad80dd01c2018c02e8b0102c61c54031805d16620184563805f14d22c043d186fb0152025c20a87a10a662cac20584030a0a09342d78ab315de1b740fe87f10c3e068c0a6415b9e2e045606e86fb001a0294031805f00ba045453a84430416384c5968dd91c22325c12680c11a9e36d413c815b1a4e29340d186b90da21c5475082c907c20c2c6f38ef71c29056e052809700c6056c0f981f9030e065c1ac8e53176d045600680e10fea0872088c111022a1c94195875a843b018c6eb8b3b1c15082e03180611af1003610e800d00c601745258375183e30946078a7900be2f5c0308bfd01ba029404b820b0e2a050c5f6824d03e607e45fb8c09030e0d6472983d516a9082e006806306ea307c10e820b0de90876006806300ba292c1ba8c1f18420ec453c821d00ba018c525805f17ae308c61084d717da050c6128c0f0b661c743138711096a1c7c74285dd8daa19fc21e437580c6003461187f509aa308210bc4230891003600683af042e30dc6198c3b09aa1fd210bc00d075e037410b87f518620ebc052809700c2017c5ed8c1117fe30bc1ba871502862fbc0fc836105ea304c166877286eb1ec418587ad1815085e00683ad075e085a10ec47d14e9085e313821714ea306a10bc6270f2e135453a8c18801b017400680e108ea2942006c0dd00ba294c0068217003e004c3fa8a4f14f2082c1cd421780be01743d3847702d9003602e8a51089a1154006862709aa1d9a006c05d00c228fc02f8a37148a029402986fb0e2a1e8c3fa8a4f15a60f741b983750bba0b2c3058a570bc23a64006850d073e16a436e861f029a290c1268a3d042e07f43c0823706ba0b2477b8a46842f1bec029835905ea0bfc14b87730eb6085c10e812a801b1bec006879c8bbb01740638a4286eb017c02e8a37014a025c0d781a3148e2b8451d400d80ba0dcc0308a3f00be28dc02982cb001a295c14e85c486e701740308a3f04f2290a101c20504061772006cec11d7e016c006837506e6176c16787ae8597) (q (ReplayFast.packedGroup 6 0x212207c4db0fe90cfe38286fd0b5e1b543578f2d0e01065e0338009043a003404b806300c2017c6e68c15191235ac0b181b1032e37bc06083df1bea0cfc2078d1709fa369c13c843b046e0b241668de50bc70d8400144fd80c601846b581fd049a351a21dc06300c235ac13c80530c7a3b0403786c11755103e0318dcd1bde0f7c60a816300be32240a1843a867f018c6f783df0182058c02f8c89067e052426481430e290cfe03180611ad6017c64480a5012e07e40f9836103221c6a0cbc7f50012019c031805f1912087426d8d1702860ffc6e68c1502c637d41d985b30ce21c74088c6db0b5d019e004821d00c6017c1d683af032e103c0338829067e31f2033c40f032e04f41d783ad0012044410e840f09b6065c0348067075a002400684fd043a0eb4004840f09b6065c0a18d210b66018467d800d03620fa41e28d1900ea0dc42f18d0489fb018402f805318c2324462581a707a62d941268c57074231c2207c197075e0eb4004821d00be182c20784fd02861fd464544fd8fea29f427e8d488c17018c3ba4197875e0eb40068009043a018c305819710521fd41f484770875065e10e8009075a0ebc0cb816308ee103a088cc17022237f2207c7f5182d065e006821d00120eb41d7860b07d202a404b843b082a305c00483ad075e02a404b800d043a0fa4305843b082a37f424e840f032d10ee0d884c708ea11bc38e87110b5e1b5433f843b083a1064339c13109561a4c30d440f8cbe018c030805f0b4611b4295843f0b66103c2f3871c8c171274054809700be31f46458bd5192216cc0b1871d082a16bc36a867f0a6611bc207c1630036004c09287110572197c2d1843b082e161219fc14309b634320cbc5b30a6504461d783ad0012017c64580611ada373c10e801b0026131c2378121024a061c15e8d4903fa044468d8143067d044600683af075a002402f8c8b036208746e785b300c235b41f48191032e337c5d08da900e2178c1cf87f08013087408880088817017c02e81a70362296a004c0090057189c53a40098012003433983e90c160874030805f0816103c2d987f517b62ffc0d8802b16b20f2c6138371181601d42f1c279017e014c0008ec1027a019c75f80db0467016c00582330bb500ae3fa8c0b016a00ac0308bff00a60e843d8440f879e30ca205c05d079e293a1b9c5e3081d002633983af0c16017452a8373043a16cc006805f146e06c40308a3f07d2007c009839b0d6e1b1c20585330a0a09340038a3d00b607f400486e48d8f11bc3d046b7843a182c339805d075e29542d983890d8d19ce305821d001a018c1e786730d6e307a363c4070d8d1ade031805d1496309435c85b300be2f5c0d883df018201845fe80530d6e3b0431e85330a0a093411c81fd17ed1b463688bf68d7301840318bfd04f2302235bc06300de01d45aa83cb183919ce088821c8bcf179c2d7465f80c6017c2bf857908d918762a4833502ad182e1e7821d00c6017453a8443148a303c1d78c10852b179c21b421d801a081624e80b2800302fc13c86031d4a17b4000806a81bf018c06f80dd9bb20ebc6ef408f811e0872049c3ad1c01023e1d78e20801b003406e808f01260a541d680a700c2017c029801d079e37fc6468d6f1b5613641e280bf04f234746fb81a307a60f8c1328baf040a364a14ac3ad075e388414a8df881bb024c00680dd00c6384c70583b1052a37c2286c27f1d890376006809300be018c64b808f0a1a13646938143017a03741e78df1006201ac02f8063192e136469381a3028602f40308d79014e029404b80530bda17cc31881d703b2061c1ac8db504f21ae41ae82c91bce0d5c77b8f1f1c2a338c792818b1c0e0f1c5db4205805608122eec0bf00c6018469a8b8f005e09cc5ae450d80c63842284c1af1d410036049806300ba0034596805d07cf2cf45a383ab052a2c821c9c3e71d090a5614a8a7481bf0174583400d81260174583808f001a024c06f84d900be01741e784fd14de2a8c55c8b21034600f457a80c307250e8613c81fd04e620d404283a10bf618f411c439380c20174566827900c62cb40538053003a0f141e98b3704ca28bc1f18393106913f615e877a89a3018402e827904ee2af21c9c26b04e62aaa14ac8c50eaa14ca06fc05d1689024e047800d00ba024c06f84d509b62a9402e8af700be017453881a3018601740888b2300ba0184567827900c62cbc0538053003a0f141e98b3904ca28c41f18ae3006e0816135883481bf024c006805d003e004c06f8205167e0eac35b8b22840b0034047809301be135c10283ab00ba007c0098393052a1adc57f439380c2017400f80130d6e2b1214ac05f00ba04445928a671536068c06285b300ff0f7402e807f15b201cc5a5407f814e01fa102c0df01260174006808f160a11bc02f805d14da135c55081a302c6006c0098125057212d42578455089a1614030805d159602a4053801f003a0f0427d82650abe2cd42828adf16860f8c13f829515e5056e2d089a081bf024c02e806316022cc42d9808f01be11bc3c98a7516360e443d440df81be024c02e8063011e2cbc0068061158e017c534815b059e0b342d486d50da619fc71b8e8908de12d43ca85fd0f31056e02e80631602058c05380a50036004c0ad8b11096a11bc09282ef05fe0d5a0adc05d00c6) (ReplayFast.packedGroup 6 0xcf405b86c6867b131c02e806300be29a40d1813f03ae063c36342cb898e0174031805f14d2068c06a813f02623ac43178097002603140eb8187031e0234514428580ba018c02f8a6900122c040018a9d0346035409f81311d6218bc3fa8b2b018a08740eb8187031e062c514421d89920eea01bc18f006d062e04b80130119058e03982010bad00de05b80828007018c02e8b2d00be29a406a80030a5a181402e806300be29a41b08b11035e01845638aef04f20b3401b80c702c6176c367806f1506064c51441638802100c3d0400380c60174596816909b6017c53484d7165e06c459583df01aa00dc0f58061158e025c0b18a8300e2062c57780c70d9e176c58882c90005062e02e806300c22b1c13c8aee82c701740318b2b030e01845638053032628a403780330176020c2fb8aef04f2180a01bc16900c2018c02e8ac700be29a405280971de607c40f98b2f06c2136c0d88aef16222cac13c80c7059a0f7c2ed83750ded00c60c7862c801b085c2404009815200dc04b841500620024031805d001a2c0457f83ab1609003600480310ac20cf401b821d001a1274031806100be017402981630b66062c240840b087e180423685a30b3e1b041658b33158e2cac1f68285018a132437d879d0f4a15241b942cb801200c419e8561043a058c2d9800d093a018c02f8037090210fc23685a30b3e1b040c586010816018402e83e90c620b2c1d584c9158a2c9c285879c8597018402e805315962d0c285879d0e321eac37f81d105951b0605480a70ac51806031805d15362a841d58a9c8ac3018c02e8b31095b2c941d58b408317003424e805f0062002419e821d02c6029401b809703f20d840f9819100c6393421f846d0afa0c7206dc3ab159501fe51683ab144d019e57683ab15e500de0188009043a0034053806300be0174029801d00ce036c0c5807f16362a745348a4b09b606c459586c107be28a401b80bb15de09e441a826b04ca2b6a03fc05f00ba12b45248a67153606c426d8b1f0d8211d45928a27017601fa256c05d095a136c54a805d095a136c55385b3000f09e402e840b07d2014c1e98533078a0ddc2828a9f000e1b32256c36d07560fa426380a9014e0174029833d0c622a840d886c1145a2bcc300866f0d26016c25685050a1616ec2b08b428c0301bc13c80b90c19062e06d803100120874031805d16022bfc54b83ab09b62c1206dc067098e00c4004800d00c601740d380db16022bfc1f483ab06da2c141f2818b07a6288a0c5c60100ba014c03780b7006e1834141827f15fa2b5c041818b0deb0c6453f43e580ba018c58083e90152029c337869300b612b4282850b0b76158458640db80ce00c4004800d01b6018c02e8b1b0dea28a401b80b7034e072424e83e509c11bd60e4849d0da30f4c27046c787a628a21f2c0a700c60174029801d078a09945948adb07ca09fc41a826b15dd036e006849d0392002401884e100ba1b1c1e980db144d1b1e10e8031001a019c23a849d039213841f481a7014e00741b683d3067e099435b86b98392017402984d10c1a0ddc05b8a2089a309e426846b787d2069c26380a9014e0174337869300b612b4282850b0b7614cc2b08b4c8c63017c02e8a67075629b219ec05d14f2293a119c0290acd036e018821d00ba006c00980db0b6611fc23d8307024a295206dc0b700de0874004803100ce00340d3819707d201741198a49164a058c1268ab115da07f401a87f1073e036a119c0b700de003410e80090062019c0d3819707d20174029836d006e0cf41268af914aa09e40b1860d01b619bc119433d806e02dc1f481a7014e0174029801d067a2aec1328ae504fe09bc41a433d816e01bc0d383e9014e017400e833d155a07f4299850504ca1b94268c27f15a90cf61b680b700de0fa40d3805304f21834337805b0a0a14ca0cbc05f00ba014c5338a15006e02dc539824d14ba0e8453140678062002410e800d00c6018402f805d158e2b0452f8ac507d206c41d58acb15a2136c549803d80ba01840538053003a09341e98aa9157e099450e803d0186134419e4031843a018c030805f00ce065c1d880311ac6318c6bb8d7d0fea136c67e8143049a0f4c2ee8d5c8c17050c02bcecd00d500c60cb83b100ce087400680310c16015c10081fd0c62029c031801d04ca365a318c0a700c6007412682651a6d182e031805f17ae307c61283c5081e1ae460e8bed00ea0f9412686d08063065c01883b100ce002410e800d014e018c02f8053003a20a463f83c5081e06c46ea899b1a1e01d41f280bd04ca364413f8e6489fb17b40354057832e00c41d88067043a0034031805f0036004c0b180571936383c0d887f5081e131c69580bd028601ac2f9863103ae061c237812080af08742d98163032e00c41d88067001a029c031805f003a093427e860b078a0f4c1328533067e141402b8c731a0e36246d881b1017a09fc1f286e480af018c02f80bf04f208e431d8eab1d3217e42f6806b00ae316421d8b6680af015c0a183e51a45182e24e806300be014c64a8db31a4a13840d8814309021bcc38a843f00021294236859f0e3d13f60cb83b100ce0874031840f1a9a36cc0cb83b100be019c031821d081e3254018800d093a02fc13c85330a0a08e431d8e990bf20cfc02b83e51c0a0f345da843b84e6))) (q (ReplayFast.packedGroup 6 0x1bd456b405780ba017c0058a6500c22b04001805715fe2c1c1b680710c3601cc54b81a30fea131c26a83e5161101ce02e840f160d01c602e800b160e103c02e800b0012017c53280d5152e068c09840578152025c02b841480d7018402e8ac1014e014c00e816304ca2b5a034c03300de03540d18037016e17ec2fb8eb10bb2180c118812e80af002402e800b07a2288c019805f14ca035402b8a97034600dc75985fa80af136c059400b801602fc05a8003075e36841e98b9a80170024016806b0016015c1e4800900060ebc02f8c8101aa01846b285ef0c1e17b40168ddd00ea0dc402c8d4114ea10d408182b50ef5015e0058285079e002402f85ed0c22000c1d78d111902068c06a8130803706c4098400b8bda184400183af075a002402f8dd11b9e31f406a800b09b61b0c686400b80060eb41d787f51b9d000e054809700c6000c005801b00ae01c453b80691bad01c602b800900be018c00d8c7f00060504005802d081e375c06084fd0036000c004805f00c631fc0a080d50016015c2078dd7018201cc26b8ddb03620f7c06e8d9f00c601846b1805304f201c2039c0030036018c004800b00be31fc0a08057081e375c06080d500c2358c02980a11bb606c41ef80dd1b3e09e430a85ed00e3180c03980711b220c6466b40dd80be018c63f80611ac6014c1708dcb05060b3437b86568143000c004805f00c6006c63f81410016015c2078dd7093a0eec38a808188e629d2034c4db0829015e00180630036002c0f680dc8037018c02b8db500ae006c0048003005a007c009806902820354040820b0c2a17bc307839b012e004c21a8101010b061c046408180c6384c0348141017e00b4031820b0c2a17b42f786110bf209345db8063010602140c6843b04d60ecc65883191a6d01a6031805f192d015e00d80090006002c016806301e6017c20780570b660934050814100d232546398c590316321c07a805f00c601840a08c6302d200b404b805300de09cc040818701f23bcc13a8c990c6e0f7c0d9408184e607f413c8e3101020d642fd86370c7a09d411b82b505920c4a0c5c05f00c60184631824d18b207f413c85b302d2029404b8361071607c41648187046e18ec2fc808101eb0f545b3408184e60202050c0030012002c031801b081e015c12685b302d200b4079805f0316030403585ed0c22089c07a8c7301aa3be40508da30c0a0e2c26b82c91b6e06c4097422780c6103c02b824d0b6600b4079806100be318c6ae80d500be018c0308c63018205a4379805300d617b430882271ace09ec0d7860307b617741e58d74844f017c031806118c605a41b0838b0c0a0b2426b812f036235ea07ac0c10e3a1bcc01680f300c6017c13c86150bda17bc2fa86111d5618d42f0824d06e60b242c685a90db61aac1c583b303fa08e407a8c8701aa0164279850f05361594192829881eb3aac13c81fd04721bcc031805f00a60b34200850f09e613a402c82270452035c13980f518822d9c0c9870688030a6c1f083330c050ece031805f18b2350c06a8ef887170d847a8831286e71c3417a82ef140d062e00480030016018c00d840f00ae16cc0b4871d071201846bb8db3076609e405f86710db609342d48d4d0b1a18e202bc16900ae0504379818b06c2181426b814100c601840298d7d1c1e36e470b8279018218540d88f108317015c03180611afa383c6dc8de904f20304284405780c6017c64d401b8016000c031801b1c26103c06c401b8016000c00480f300c60a1402b801b042e393200dc00300c60024005828500ae05a4079837306c207ac0c580a5003611242c18425030a0c721b9c00b0006018c004828500ae05a41b981410e1e0c94384437380c6017c5448c94850b103c0f6c7f50167136405941a583da07ac0c5c2ff0e4503666fa83b11c1d015e6f883b11c15002e031800b1a0e0024031805f0016313406a806119fa343c07980030e06185413c85ed0c8a184477c8d1500ae03645c1872706323e1c68140d98012000c00580631a1e015c0c3818a80af018c02f8c4d01aa03cc381806119fa18542f685ef0c1e17e405f802d020210d402b8d2501b2345c1c58d2b01062e0c1268cf500b201d41e38d2281b3018c1e880831705015e031801f00260ffc1d8839b0291002e0048003005a018c030805f028a0a141b980570122068c0d28c7f18c6325463983b1043a18546448c97193617b42f785b31d56183c53a84350202002c06c82370aee1e8c23e871c80af000c004814500c6018402f80571aee32546d9836f81aa0dba02bc0030012051405e802d00ae0876263821c87db02f4016848286eb02f403543738012063c0c38063012e017c0098373011a2d9a1b9c1870012063c031809700c2004c1b9808d171d0dce00480d5030e000c0c7814500c6062c5cf836f9dda185219fc21d0e490b2e0d180bd0c150a1616581a300be018c0d38c99000600240a2805d01e61fd426a828502da0f4c0cf870685970b2c3fa433d9dbe1852165c0030012051405e802d05963bbc31742cb898e000c0048145017a075c142c0630012000c1e9818f00be2d9c06a8061171e2e940a280bd005a0f3c5d58bb7177216cc1e2824d176601ac5c4833f06de01642f6400380c60174004805f160229a406a8003153a04fc0d181311d6218bc14282cb1656) (q (ReplayFast.packedGroup 6 0x18402e83d5079228745198a21144a28ac2d98533018e09e40d782cd00ea1414374407380b6000c1d780570016017403984d701020f54519408187ba018402e85b3049a0f541e48533143a28c450d8a21145614140d881fd018e09e403a86e480e701741d783d5143101a602e80611526014c2998505049a01a4548405b800600ec02b8009001603cc0198a750792189c05d83dd075e029404b806100ba014c009801d010218140f981871482020c32385fb1d7e01cc2d985330a0a0bd402d870b06e204b45648af107422ad2039c0bb075e018402e805315a22be40398aba810301741d78a95075e284c02e8061152602ec0298a4100ff0214039c1fd04f210ec1d085fb025a0ba2037c553026606c4545403b80ae020401d406983fa177a01ec491030900ee03f83c50006015c047807f00de002c0b4813d00120354030805d00a600f403983e306e200ec5628a9b15da2c3c13c81a301862b9a01dc0d500c20174029803b00d22a4c5538a991df2184c2eb81fd010b0934548406980760354030805d00a601a45758abf15f23be430985d703fa0934556406980760354030805d010a2b0c13d8068810b030c0d180d500ba014c13c8ec10cae176416681fd16320934557407380ba2a7c5788b130346030c1ae8edd03b2131c3fa403d8006015c047800b02d204f400480d500c20174029803d153e2b2458e81a306da00ec042862502c62b7418c8a85031205da034c1a300e500f6001800b00ae023c03f800907a61fd40378169027a017426a847f007a068c0d88aa4807b0dc41f180a700c2017400e8265017e00f45498a95154e001c552403d87c6018402e8069007a2b42034c37107c6017402980690d721adc51840bf80c201740298ac5153601a4513406f87a601d4037805d078a28aa042c613026101fe001808f00ba019c02b800b02d2180406181a3027a002406a807f010a087476e81d8810b02dc13c81690c02030c09e80d5010a3be416686190cc20cea042c05d163e00ec1b6856102d2180405b813d162a0c2c0d180d500ba014c37c8edd03aa037c05f8adf02c63b8203fc05d011e000c033856100ae002c0b4860106b20d7403f83dd017e2c5203fc05d011e000c0338057001605a430080c100fe030c0d1813d0012025c00980db043a037404281d681eb096c326845281bb068c06a8edc81b705a4300835d016e09e406181a3027a017458a80dd01b5037e02e81890c85037602e864e81b7035475240c18006023c05b805d00ce015c00581690c02030c0d18561027a002406a8053031e3b740eb81d5043a0d641ae8b1f162a0db403480bf80ba029c05283eb07d22d0c59f83fb1dee145428882d5089a161205bc06100ba036c5624091834603540488eb10c5e075c0c78b9c816b02f41e88e9f0123006c6d6408f811e015c23b87f4811f000c0048057001605a409e808f075a0ebc01680d500c601840a48cff1a6202d45c2824d012233da05ac0b5049a33da05ac06119fe00b402981fd079634b4684807506e2301c30a409183fa01bc05a8ee50bda1844755805902620e7c048823881670024047c0d507d901c62d784190529015e038800300ae0ebc059808f0012002c1028e1f09ca36fc0308d810282035405f861504f217b43088eab049a3be46a98deb0c7207f41b0883a816701c400480570282000c1d6802d01aa03cc030805f00ba014c059816d0de6081405b8627096a12bc388871f0e26106421b867d0d0e122424583e306e206a409886130c3618942eb866f00b6163c10181a11a0102de00183ad1bfe0f0c1e880b6816702cc03840b780060024016800b00c2389c6c18bc31c3a370c03783710c2a17b402c824d1aa901c60548097082a002402b8003075e0eb40798df914ea017c03184650152029403840a18d36134a038cf591692131202bc00901aa000c02e805700e22a8c0d180a107ba0f8c59e8131166e184c1e185f9164200ec01b83c7145d028602b805d001203cc02f807102da1bcc55181a300c2017456680d515ea09e4039c0c31d4901c602e800303da0f9a02bc05d0016000c00480a5012e04f409f8aa300ae2c841d58b3d00e202cc0fc407181e61fd422581a480af00240798f4d14e9002e004805d0016015c0388141160d01c602b805f1905015e004800b00ba000c02f805714ca0eb41d78c7d079e287a02bc0090016050402b805d001203cc0058965000629ec1d5840f1609015e02e800b001205041e78057160901ae079802a80af002c00480f314ea015c313878680af002c004814100ba0f5451180bb0006015c0308ac101aa029c00e8359079209945818ad709a20dc40358ae904d6194c14b405780ba002c0048141006600ec51183d515fd002e001800900be01740058a6501aa015c58283ab07ba2bfc03881b115d2017402f8a6500c22b0413c80c706223a92038c071001601740018057160a0eac57f80df00c22b04031805f1612135c11a80e10f4601cc3b982e1065e0e4c3d285c90b8e2c34173850b0b0214bc3ce407381c21e8c02e8b0900be29940308ac100c60b341678afd072616a43d286d50b92171c3518b0d0a161e7417d852e80e3002c02e8057160a000c1ee800900be299406a80f302d62a5c37981a3018a0874759805d00be29940d180611582014c3178ec103ae0a0c13f818915fa) (ReplayFast.packedGroup 6 0x6060c08355092e15ec2e7429589d2162c71f42898b4a0b9a142c32911e109fe4648275865224c211dc329110108d636a82318d461f3a114c32511d9089e192885c82d302240cd81690339089600582f500cd0876146831a841b24e42a5892a841716542e542058652200a101c7ff064a205a0f6c895065223ea0ecc3291025075e31b8224834f0c9c0d341d586460736194887a83770ca440541b38b4a019a0d8c32d10c106be194888483530c9443041a7865a21520d2c6850879068e1a885a10b9d054e0a98932834306d40dc831e832f167c2c2418f8b4614ba0c6c3991e81062e358869d0f09062620384d2826b04d42324177885a009a0b6c0fd1d1905ae2c883350b7d05a60f0812482c70d442d085d282bb1a143544153866a236a0a6c3410fcd052606f8e84827b1b5c2d741338daa16ba002c005087104c61c283c0817f0cbc0b8831c817702ec05f412f853a0c72093c6bd0acd04562038566821f0cac42041038a86152c4e041018a86152c49440f9885e1612077ce75086d037e1c88f530da90376250839281b7150c00640d98a8638ea06ace391c69033e2a4815681873d6c27f40c1872205e205fc81f064e23b205bc0b70a5102f62ca85ce81770c8c1958832816f0a342af40b59d0a02ce71a88e0815308b477140a5819e1b82019c3ff0065024e0498e128143150c348409783ca3db201ec1c1007902462cf82da811f0cd4740408581d6054a041c1bb1da10206238875480eb043c3734073861e141a038c1c101dd01be0bf849880d70d1c79b406983d61382016c17f0059019e15582e280c73d942694061861a3a3a02fc5310b6d01762cf85cc80b7038c00a80231e9a0e6a02bcf1b1e31014e2b680290b5d00ee152831c807312ec093403786560cb44324033875e0362018c5030cea15a2016c425092d00ae2c2837b003713e4013400d8b1201a2005c20d051100262ac80af0ab5001e2c584e90fd616aa001c0a9014e1572000c0070002000c004805f075e327c1d683cf1919002602f805d14dd001e02f805d0002002c00180a5012e018400680090036297c52d8169081e18140f9800706b2061c50b8a63049a297472983d51429006e0548097082a006c0548097082a0ebc02f80a5012e01846328c4f19422dac0b4824d0c0a07cc62d8359030e394c63b4009801a017c000800300120184018802d075e051401587f518ca2dac01b833d18ed00c6004800100be01740188a15031e072400680f3033e0cfc3fa8a6c80630004001800d00571fd400dc3d5000d003600080030012003400d83ad005a135426d84c700be0f4c1e78c4b191e2d9405e8145034e00c200dc00d0002002c00184db09aa017c02e8a710816296c0308a5f079e0f4c0cb400d8002000c00480f30056001e02f8631075a0ebc64540018006018c02b8033000e0eb41d78001003600e40a484d7029a06c400640398006001c1d683af006600040308d6d001205041b78da88037015c0058003000e0eb41d78033000237f42d98009028200ec0ae86dd0d3602cc03a400180ae103c01d8009000e050400183ad0066015c00580f300c2000410b84810b6634846b9836f1b5d000601d8009000e05043798003075a00b4019805701aa018426384d50002068c05e800d1ae20dbc05a8090801b131c00480070282000c1d6803b00ae035407983e90036189c30d84750e221a4c38e80710955000603080531a3e33ec0d883e900023412003c0330076015c004800b0006018402e8039027e016c006806707fe136c26a80071549019e00480030016015c01d8033007203cc06a813f001a180426b865f016e1584313805b0152029c031806100be017400f80670a6609e428285a30a5e0934236855f0b0610ac78782c507820e2c39083d70592064c11d863f0c2e01ba003ca93152a001c041400d81e6003402dc05d0b6612b41ff8082807300cc01d80570016000c004803900d6016c240406b81e6085a02dc05d0b66102201cc03b00ae00e423a871c807300ec019800901aa000c07986270e2216bc36a867f00720eac1ee807f098e017438984af164606c433940398b5e1b6c33883b5007600240798627022900ce01d8057001600241c4803900e616cc019813f0e3a073401980bd001200b409f86068067007c009839b001203cc31380090006002c02b803b007201cc02d80330b66020202dc00b00ae01cc2d980390076002402d814114ea01ac040405b801601cc02b803900760024079801f0026016c207824d00ba2adc0308acb014a025c30281f306b2061c5798e5307aa28b203fc419086d01d626987148067018402e805302822a4c55083d114322a54019837700fd01ce01c8057001201d40398141010701745a0840f154d01ce02b807308e2002c02b80730b6201d401c83890076018c02f871108ea1c54070849d08da105c21b867f0d2e134a039ca75007601d401c807301031c540ae80a10db901d601c83890076002406a813f034601d40ae86db026219c430b85f3076a00b41ba407580ae11c453a4073801201ae079862680d317ac2de4039801200e409f803b043a01ac38a405b8c4e0e6a01cc00307ba0ebc02b800b00ba016c03980811426286454a83cb153e01d41b8808500060ebc02e8061152609e402b800b142616cc00480d5007201a2040c60506c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41e6849d09820d4c0cd80e103c202c2001c0030646000c069820b8652221a069c0030bee08ec194888501a60686442870110f5000e00181a10b02082c113820b064a034c430414b8296134c310869e841723b447488ef01a7101c0698785071213420d0ce830005034e35486a30d361af435b40038bee000c37f83d5064a02a643088590832081442e4003834205ec0b880790b2a0a9437c80a9060e0afc16085b70b7208541278191032a14c4001820b093a113426180e10b0a02c427380d307fe157426583250d2e1a8c34484ff06d6227a2aec55d09fe1b1e19288908abb3a4c354437d880e1fe2054c6f9054a06840bd817100f216543638307057e0b042db85b9042a093c0c881950a62000c105849d089a130c07085850162139c06983ff09961a5c351868909fe0dac4be400387ee000c2ae80a907e619cc1be83d68e070e44315470190fa080c44046cd880e1b6409346c792de25d44b9840709d60c1c15f85b7042a14c427f89710d46150409341a18d8e17ac15986c1062a068406581f9024a011c04e8019009e0f0406883d6862b0ac418a86cc8dff23b447288e911c6080e1c8841904050a2e25f86cb081e0c8418e8017003a0084145820f06aa02c42128168897f12fc1de84988bd717ac20746fd92fa1bee192889e87ef0fdc09846f986a639dc1468f348c5718ac1b546f7868e0a941818f350d26081c15f46f5864608ea379c6f30646089a379c23b11d11ba60d782288dcf0c3c19286e586462162187c30f11c91b860d788ec8d9f0c8c17441cd839a238a0aec15d0a051b3673b828d04c91b1e1528e5f060e394235bc5670d6e132a361c46708d20fe42624647854a0c0c32346c18332066c02381248d7306541604693868e3cd434982648d6f14fc24e820a8bff17fc49f4693851a0172348c439082e065a312c625099519d619782591e6919ce21681968ce303cc17782c086030c047b5466f8f120c943a5466781321862331c54309a919860b8854c8caf195c2a6465f89421624793868b0dda1534744865782e20cbc01d465381e60b02327c8b3064a2632326c3251309191e72f82be8c8b0c944b9464391360c944bc463f93020c94451463993060c944524637911e0c944b6463193160c9445745b1854a1b2c01385b1014e0d5c79a462f93460c94465462d92d60c94446462b8d161a0403f45b3913616cc43546258d361b1230dc9df12ae25fc2a1816a8c330c847b0831c8c2f0a4c2b445eb802e00842f546158d7a1aec3578e370b7a170c2b78f7a8c27150c2c885bc8a770d1c29d461186ae39c2307c65d110d182e2a1829309a9132626480291d15181e0b9836a8c0b0c94469460381fa17f2300c1370a5905ce24e806a802305cc74e801088bb14b422e84828bf314b422ec5a106a20aac0d186631cd611742c2454d883215322fbc4bb038517d619d82fa83ab07542f9c3d511c517c6194888e8bdf0a7c2c682d08bdb053c72345eb824a15da2f0c9d3083226da2efc09f0959177600e821304c602c22d8c5b10ac1176e0be8e5e8baf1d743ad85608b9324cc25089088b8f13c42a085388b67150c2c88e668b63029c132459b82e2397a2c0c8630af70c94477457781960c740dc81988ae3025404f81f90be115862ac80270ab705f4207455985620acc013407780f201dc0ce453b863e0c7403d857d0a75032e0cc819d019607e22a9c259063d14ee1a38e71063e14be14685cc8a5b0aac1a885a108760baa0b1c2ab02c60d442d08511863639ac2c2450b868e173a284c58d0cb9141e1df802689fb16241dd85ad0da60ca471b88b109eb150c20d44f3865222ca26cc47f0b59055e278854b1ef6055a16ac571065e14e4245825905a9135e19488a489ab012474244d1884611c422244c98a92159a256c0ab038e39c2119c2331d0912ae191888a8807096420144a98a8616447428e3b0daa1b6c369833706721abc2f28e370a7614dc2b48567095213d406380f4892f0ca4191887e844b0d042a785a704491246298866689130aac1a8831c89070aac1a8831a88ff16242c68968835f0c8c0d7447d800e27721e4c3c908e706c440f42fb85f623c2229c95b130a0cd44f5444b8942023a21fc32d104910ee005831a85370a6c42e440f86420c74145826488170ca4441440985561f7a201c32f063d100673085ac87f700dc41143ed871205e21f5c5a30b090fa671b8e8087cf0144026844887cb128434586ed091a02fe05f8e8887c70ca444d43df816209941a2831a856f0adc3c243dd8a7e3ab21eac32510ad0f46191822984522182102c39104071f3c31586a8834f069c191832b040906ee19581ba834f069c10143c986520cac40743c7864621f21e1c8eb064a217a1ddc329115d0ed6451832912110ece49983a18652232a1cfc32911910cee191833a8733096419042f985f2239a1c5c29f0f5d0dde194889c86eb16241b9c2350b590dc6194889e836708fc0d9436f89d63a1436a86a30d5e13fc1b6c26d0cd90d8619488d0867f0ca445a433d865222a219dc32911110c46191830f865221f217dc32510c90be6192885a85d32394192885885c30b84171c3230652222a170c86705b70c9447942d582e20c7a167c26506350b2619288f085370c9447441a5834a1aa214cc2ab0a9e0d042cd82f900160b8a14bc32d1039) (q (ReplayFast.packedGroup 6 0x1b5436e86af01ea1a6c3368485099904b62f986450bee167c192858d1e6a096401d817112d638d436a86af01ea19b4242865d12e903d634486af09160a2c24e853f0ba5018615285f7065e18b41ec88950e6221ec43584eb0b1a3da43e081d31c6a018436986dd0dbe196434d866509a613341af849f018e09dc2ba82d305a204b4242853d040203d213bc58d10f613ac39881d31c6a018436a86dd0dbe1b2434d86650542134c266835f0946127c06380f50516159471940f584ee03d213ec0c70aca09f432843d987b217ce192893a87b30c942c68e350db617944ba83d904e2101c2b645c3800622642e185eb865223fa2e1c5f71362271c2cf859b04b916e61a885b785de019a2cdc2a50a760d1c28581710b9a3cd424e853f0a22096420b828b0eae122a2c9c8b30aef0ca448c456b865223da1c5c58d07151576152855b9e6a1a4c1038e5a8ab30c8c2f944d79c7a188a267c325115e1246275845b9d1a021c71f443b8006193a1f6c62b13090f661c6897285f30c9443540618d621b5c71a825c8007018400188ab06120c0c17c43098652244217cc00300c222ac192898880fb192c35d406180060184457807d05330ca448a407d86060184001863080c301f400182f90612018414c889d0406223a187c329122d0a6614c8329040623da184c2f900060382033c2ab0876019a17cc07d00063a0c181863705f2080c44e42f9864a080c4bd429986ee240a0fcc0210ab5043607981710195040615280e1892e0be203ec17f0a4a070c24e84b9097a03841ec81c3093a0384215817f0b3208ec15982ab054a12e42fb84bd1db61494308809b0202032c03e8080820310ac0bf859904761494045c17f077e04342ac408183f21b02001c0810532000c18183ed01160f341b884a102020ca445c88bb00e61f1443884a10c261bac33f860300c22242080c91f11b224842c880a98a863dd2045c0a906520c241f6808106060a64001830d07063a3c04584a1020222541be88c6820312841948203112e101c2d9408b876a0c3c446808b0d9902a618483ed01020c0c001845b015224bc1868e8f06fa23ea054c30308b60a6418683831d1e040426784910152215a267c30f040623f2248c4910d9a2352248c5430c261bbc2f280c288b712842e4830f0a860c3474786cd11e90c26001808106060ecc1f6830908b60ca41868e8f0406226a22dc30307660c241868e8f040624021f6c08102fe14940e1849d097212f407083d99cd202c41a183d5861a0d8a181c2a50606191c160819106d10dc61b88904879b22fc194892487070c3424840a1894202842a183b70b8618542b586eb07fe1a8c1f683d6861f135c485430991520ca448741cd85163a542e1412f82e204ba0c4c4790b25021e07982150589020604083830102021c37940fd8dea2172043c0810006021c74180fd0df61b1c18482a50aba1284192830f0f8903f6152899912fa25bc250840709961a5c183867f01f9020604081890343133c192832310c50626001808701020f6431c84a1054a0c2474181890f92221c187889683130c947418003010e02041ec8639094225d41528391060e18ac2cd82be81fb194c2fe40818312068404081af10c102060d08081039a1284070818901fa150c191872d0d9a150c19183d510ad0b5625084eb0a86170c16a85bc839b062407e80870dca068619280fc831303f40408087054a0c2474181a109420c940e681890f8e0c3e0e984cd0d2e19fc34485fd0a9a03cc0b885768313020407e8e83010e0684250832503120736152845b11290686192888d0312228a07ec081010e03f41848e7b061e068418485b70942150c19480c30d76185471b82ab0c26234a07ec081010e0f342b881cd0f7e21f44428855094213ac310887b01fa16e42fe88690cfa0aac34386610bd518862a1872f07a907361e685b7010e02041e68571098212840708189039916e620c84350942164430986eb0d121b242a6829d02e217aa0e6c1cd0b6f0ca447641cd8a8607341eac47109a23d3408c83970ab20f521e6ce830102021c1e684a106fa16da061c4eb0ad209a413880c3051516de152897308b7150c1eac61502290f364c0896b0313150c3664005800a0a2a040c003079a0204184845a8103000c0c483d5064a0f3203ec59908461344040811900fa08ea0c4c003079a0c94741889b0db21f340e9869703110f360018087130e268c1e682a51d0625e418382c101e617f434186a70f9d157619288be899f082c47744c18652239222dc32507ab0b8c43343cd85c623ca1b2c17d00f20a9408d802b08910c5615286f28197066406580ab037239c2145c4eb0a71022e2a588c0810f05fc00185990a4a070c21584bd093a126c07083bf04760aac2ac808b0c220434043819a8477116c207410d821a022c0ce41db82fe1b2c30c81db095a08ea127c17f054a00ec3658619095a06e411dc49901a70f340cd40038b2a000c29d83470a1605c40bf8e77093a1bdc29f806101a6089c11d8329117508ee19488a50e06225a113c4070c4a159a069c0d31242242c38188fc81a714fc20385670d8a1a6c26781c9061a0d9203ec3970ab1000e001830900fa034c19183291cf606820f0c39100fd034e0698325015239ec42b40d39cf61bfa03ec3090b2a05fc25f828b0b060c5424d8f45063e) (ReplayFast.packedGroup 6 0xe441f643b9854a397c1bcc2ef1ca10b66152820782fe00ec72f8e5105b210ac11d40c1854a02840308003049e030446888a7111221dc2508335011e0ccc37581710cfe397c1dc82c48183000c03080a101820c944a340c186f2093c1528207007605c41308325130a1534345869d0d020ee4162821501810ee607985fc840f093c152832f040e397c0b882610c9a0cce250854d1daa3a02103c2a5058a03cc1308325130a17f425083e90cf904ce365817f0c3212b40e140a1800622642f58133000626dc03089cd040e26c4050895105db0d0417685a700cd028625089c709d6226419980a1065e3cd412c89cb071f150c3098e950a71028625082a51396150c0e6826d04d2028417f86b88667128415289c700760c841978259039a150c4e54207854a04cc0b9c17f1cbe396a099c00304b903f624e84171e890186030800f01fa14ec0b8817f0266081c1dc838f10e216340b983328773089407e438f8b3e142c24e83330b1a0df619488d8866715141b84207868e0a9479a8693040e084416280f30bce1a42099c00f112204cc16bc32911f104ce00780fd0a7605fc4d68171068e01841528f350d26081c1088e5105da253471a86d50d12167c0cb850b082e175207ec061001e0a6419980fd02660a944388e350daa19fc34485f7113e106421c80f30b3e0b041628e5f02e20dac24e838f093a1d0416b433380c2003c14c8333064a0ca44744333864a04cc15289410b1a17dc4be8f270d160ccc72f817106d612742cf837d071f3cd479985d286fb0a944a0858d08323c9c34583331cbe05c41b5849d0f0616b436a867f087203cc16082d7860a0a940fc86cb05ae08ac1168561085a3c6c2364333854a0b140798e8c85331b1c4b7413386a216842db4061801e000c45e89bd00c203d6194892280c3000c15280610a760d1c0b8817f1e6a27643498207058a03cc2fe867d0d0e181a030c00300b322f41928996801f167c2fb800f00b20184099853b068e142c02e8171093a03d41128299115e216c44e886f09d610642c68332853304f414c4333853e39ca09ec53f01860c3a099c00f01c2003c099813d08ba21ba09ec059001e04cc43f85f7113a0a94030858d099d04ce0308059001e04f41928f350bf204ca09ec351064a04ce2fb898b12f624fc275858d025e085471f412f854a0b1407985fe80c3016400789b5111e13ac03080f511ee089410f8629129503d61a3855c80c3003c31b40598bee003c2cf800313e622cc4e9843b0b3615da007c5f70b3e01840078059025e0ccc07a853b0a16089402e8171093a04cc10d836b027a1a2a10dc53f06b2228c436858d114a16b436a86db071a1abc2f2821b0516159c2b480c7019104ce42c885306d6163479440f58b3e03d4191859f110a21f41988419026503d642c8861083203d4099885281eb13ac2c68e350daa1b2414e831d063605c412c80f486670d1c1a8827706460cc6442887d10d213ac142c419071509de4308853046b08d471a412f80c2016413b8285064a04ba142c27700c2003c2fb859f0a16017424e83290a7605c4142836b0d121a5c26682a183920d9a142c53f1212030c485412f865217dc00784c10832167c476812f02671224241817104b203d4099412f801e23b42fb84c10832167c469858d09d616a41c686d504da1b2409780f484ef0c9419480610bee003c1a3814708320d1c10288ec828f0c94260405980c2003c0018059028e219419d85f7114e167c29d850b02e212741b5868b0d02180c3e5830b06c5051e03083d900c201640a384190006003c2cf853b0a1601740b8849d09161a2c346869d0d6614fc19482a11261051e00185f7001e04ae194890c80b3000c030800f068e0164043c33b10c901660018061001e0c941a38284801f0a9413b85f70ab604ac1be8059001e229202cc5f71e6a0964152800f10fa228c02c86010a5a1f0c09481d30b5e1b5436e86a30c3e188c043814680b313ac39a873910fa21b402c858d1c6a0cc4199835b0daa0adc02986af071e103420283b90a790df6192855b02560df42fb800f13050df6192800f0bee0df44c0400f807605c479a8419001e08541038265051a174424e836b0d161a74793856f09fd0df6061853f0ba212741be412b82560d4419785f700b2086610c887280b3016420ec419001e0b4610a812c82231a9c0884059856a21b439c858d1c6a0e3436982b7042a19641c78395001e15d420e82d100b207f4319412b825616e4192899e8b730c9409583510bee260c20c800f042a0e342c689448a8b3ca41b54005854a397c19082c504b203cc002412b86a217dc095832506a208864a182198b1a037e06f85a882570cbc101812a801f0a9416280f3001e16ba095c2a5064a030c2a385450efe1df449e858d0b520e3436a86db0da60854110821904e219fc7a985e50cb23944162856d060a0e3c079840d0fc610e40958e7c8ab70f6400188c90bee135e10188a687b3000c1bc83250bee0b4e101898480c3167c2e1806103aa0d1c28585cd093a0894169886b0b1a197444b42d38a7e0ca447e88fb0187030c35e86a30d5e0a86311826d05150186152806104ef0d1c2ad418b83160a2a030c5c30b3e000c2dc8060825b135c2d74061854a17dc2cf806100763cd40b88259025a2254446887b10d63da43e081d31c6a))) (q (ReplayFast.packedGroup 6 0xb240b1821108ae0464222837b0ac1059607e803b0dce07e40bf81c3063a103c25e84b9069e005c00e816902c903f601d80fd0b760734099820c839b03f42dd803b02660ba207ec075039a03f4188420d828e0f1a0e6c07500760ba407ec02d02fe17dc07e412b8076000c037812b05f608942118261067212840e6820d02e20ca425088c910ee13ac2c882d904b20c6c19785c10dd61bbc34485e5091a14d408a88cc85b3128417b420d863a0c8411d832f04b2161c2d185c10dd60ca435788c91186152c14541cd8846098419c84a11262237c2c881cd02e2083412c831b065e170437586ef0d1217942468535022a24d2106c4a105b10736498831d064208ec19782590b4608340e642d99262237c27582d886730d8449c42fb800600ec19d820780060bea095c0030076081c0d9812a84c30d1c2cf851100b904ae09588a6840f01bc00182610846169c103823a84c30984001820700de16ec00186190bbe00b402542618076000c19d826080cf0d442d0806684c3000c49c85f7121903f625e86188077098403780750076162407e865f018a0bb40a689591c6a1b5433f8e5b05fe085416080f3087215cc71f426182360b0417f826102360b1472f817b02e2085416081f9067216ec2c4834509420e3c1d9c22b045a0bbc2d8438f884e11241c485ad0daa1a8c34485010ae6122a1a2c261067216242dd811b058a397c0bf817b042a0b040fc85ad0daa1a8c115822d05de16c4213844907120dec0bc85a308f90ce608d82c504c207e436583390002097c3174339842a108c2248389022205e2130c11b05820bfc13085bb02360b1472f817b058207e4115822d05de16c421383970891098608d82c105fe0982164c52d08463d3422b816284c3046c16281f90d96000c13088d10e96097a130c11b058a000c0fc86cb0592097c13042c9864a1e2212fc22d0456066471784490b3e0dea103c17f00950666115822d004d03f6062865f06ea18fa062c58902fe0c7472f832f058a03cc2d686d50da619fc71b843901fa3a2201dc07500de066410382ed04be26bc3c6878f129e128471a86d50da61b7436b86891c6e1a6c1f28e8908361334265832f066e0ce41f080c500763b840b886770916107c1d1425f840e01bc03a814d8b120532103c055033201bc03a862d0942036c71940d590f621ac06a808e83331b2c030817f0642397c207800b059205fc72f8e510386177c177861880eb01bc03080750332097c1038225076613ac1a083290406243a1a0c8a908320cce433838b10f1097e030819900ea01bc10382ed04be279423f82d187da3a3212fc2ed09d610744ae858d018238fa103c07503671b2c1a2419980ea01bc030819907c624020ccc9c905da254c2c6814d871a030610a8e5a80eb01bc030807505c2190c060862f05a20de2060c62f04be0304192823510f1030627589490b1a116a043c35705220a3c294407580c20b840308643040e05fc1908259063a1b2c03780610c3212b40dc8f450932066420b83b701e610e434186850d661b7433684d880df000c03788bd00ea0a9407a4075800601bc4de88bd13da01845018075132e021c4ec80f509420bb44b0840d0cfa1a542fe84cd01e607241628e5f02e20ccc050c32f06cd021e037800300ea265c45e80c101e901d619288bc80df000c03788b300ea15da037c07500060284030808700de234443288c909d605342c182ab10ee06cc453841907d21a2c35886ed05aa23320d9c003119213ac468817f1e8a12742ef84b903660c7c12c82f7871e23320d9c74d0e960d0c73480b0829b000c46488d1077a229c20c84a1029a05c42a6868b0d1a1a3c34086b30de2180c0ab87cb11860fa443b834105ee06ca1f4c29f0b221a920a6c14d063a21dc197829f0b22148474043bd80061d341a2c17f0642397c207800b059305fc1908211063a0d140e184b91cd21772037c087014201d4030806f05560a742c1800305920ca4001893111be13ac2c883bd121a1064352868b0d621bb416a8934877b000c49884eb02fe3d1424e85df09720c2e3b4876b1cd202c449a83430aa60e3a13ac30b06d101be04380a100ea000c030806f04ea000c16484eb077a0ca40a681710a9e0964486854d0d1a1acc29c854312690ef600182c90652000c46f890d09420ef40b8854d0d1e1bc43098934877b128418e832f1d021bac33f81e080df0b2413a84eb065205fc190800b081e397c365817f029a237c190821104b20c741a28e690bba0ef4037849d05b30e3c49a42c9865224e2043c00300ea0b24043408182fe01842c182ab05663d1424d8525097a1844053809b01160202164c00300ea0cec16440758142000c03a82d901821784001820513e50b66001864f00eb0a9400180a100c201d406082ed05b2234443b8405114d0b66050807501820a94030800305b20fa44f18967080b103433e8404881b128471b86870cae3a021f4c00300c2028403a80c105b20a941f48f2f1cbe05c42a6868b0d0210162fe83ed81e604321f4c00300c2028403a80c105b2279c1dcc54301850b66507820313d5043617f82c081830a940b9407581420a94365800300c2030403a83b911a222243e581d305b2229c25084cd0d2e19fc34485fd021a15321dcc00305b2098419283b887b310b47af43b98006261425083b902e2) (q (ReplayFast.packedGroup 6 0x3a5c66c40d585560a9406a82e9026621544338853066a0372099c2db0772160206ac43509d60aac152829d01aa215442c872b0e52214c17b8e350b1a074c36a86dd0dbe1abc364869b0cca1334269849d0946127c24285370a7e1744197827d06bd035615282e905560a9430284eb05560a9414e858d064a38d436a86af0d920594275857d03a1029e0078081005a0aac1528061014e04cc10684ab09420c8c19880d482670ca4053c00f005a0aac15280a704ee215a053c00f01020a94030802d053a051c27582e10b120c94471841907221902040c2a5014e020205fc341113502a60f18274807710643d7402d817e00b401d800f0556000c1948877114e04cc46884a10b2202a446641338006003c2be83470a16017424e853f044e233205fc00f054a000c432803b017e24e41dc8934817f003c152800310ca0d1c02e853f018624d2016c03b00de003c15582a505660ac42c18003005a05fc24d85f7093a12f425c8075023202fc2f483290e96141a05fc4eb11be0c2c49c40a79cf615c415582b30562160c016817f093617dc25e80cb0c22046405385068077000c19d803a80eb11241e5819c8077003c1528206801f00ec00783bb00ea089405f80750846098409984eb007606cc00783290e761cfc44e886f116a163414f8e850daa1b4c35186af0d92196420f84210402121427e4133801e00ec00184f2825f168c2c2801b89ee006a088c02d097604ba05fc00f00760eec05f807509d601bc030800f00760cfc2c485f106ee1064194822510de0a7c3648f56817f06cc03ac00f0076125a007c03b017e003c48a88af02360b0419282ff1315003e05f803b022201d40078589084616b436a86d30d5e38dc0ab89130b46161427b84f9031a175a097c42502fe04ae11d85a70265044605f811b05820bfc03a800f0b123d1c00780bf02360b0416282151cbe05ec2dd81f90d4605e41c48449084e0eca05fc075001e162401d80bf122a26d4088817305a22742088c03b0c6202fe01d80bf11ee01d41ba800e817f02fc03a814d001d02fe03a800f0b1202fc09582be817f02fc03a800f0b1200ec08882c5025708541c6411181e60af408840bf80ea003c05f858900760dcc4d5411182220bbc192812f12d904467b3888e817f16240bf831d06420cbc12c8162801f00ec0fc86cb022224543cf89f5017e003a088c03b0222108c095810d04c2246a086c11b021904ae088807500760384275811b01fa0b12088c4eb00ea00ec030891b116a0c944c78e5b01fb085408840bf8236097c16240758076000c48c803b000601d44fb806f02360b1472f89f302360b1410a84eb0f46108c224838900a214043508e370d5a055c4f885a306c901d601d800300de046c16287a303f21b2c12f402b8b4600aa01dc19501fa04ac01d807509420ca40ad8e7b017e22520adc3290e861d1c25085890f8e072c2d640758076065403a8423035e09841d0403b832a03f4095803b069e056a111c5ad04171284150415b8942036c191820a8077065407e812b007601d40ad8329044a108c13087530e9e13ac43c83330b1a38d420f84210daa1b4c35186af0cb20804242865d119d080627585370cda0964140831b065e17bc100825b0c9218f42ec850d04463dc20adc03b05c201d40ca80fd0256056c19481cd065213ac2c6838b064616b436a86af0c1e167c27581d1893a121416c8536839b0c8c4344195839a03f4095803b032a0ce425081d10fae39ec47d80bf9d0a106405f41d1894216243af876306c2072e36986dd0dae02fc71b869b07ca107c74485bd099a132c1ed828703a2072c306867907450d8671a822511b502fe36a86d30d1238dc05f848a867300ec0e6819500ea0d844994195832a073407e812b00760e3c2dd8338871f073401d807510ce0d862118260832b073407e812b032a0d3e25083458b120a842d64195839a08941a281cd025600ec211826111c202cc2c686d50db61abc2f28937084613ac061854102220adc496826d04e20e242d1866d0ada112411d83b707fe06541eb4345839a03f4095803b00c201d419cc22509420a8405a42fb894238d4150c6d30dba38dc34d8e89099a0cbc15042f790ae39ec3de41cd807608a407e812b0076073473d82f710aa1ef40e982fb02b6219c2c484a108010bee42a8e7b0f7a074c4298e350dba1a6c26984070b010bde07e812b00760bdc25080db0af50bde0e6812b00760bdc0ad82e085ef0b6c17b849d064a0596469858d02c90bde192859f09d6234c71a858d1c7e1b5413686af0a720b6629f85ca839b03f4095803b00ea162425081cd064a215c164c393065e0c740b88544839b3d5c11888e282cb197447740fd81fa06cc01d83b501fa08940b24111822213fa0b2c2c901fa06cc0b2842304c204ac365833d065221b439b8e350daa1b4c3578e3702ae073445042c981fa089401d80fd036624240b2842304c2243c3ac812b0d96235c71a86d50da61abc71b8157120e07362d1858509f213dc0c6856082cb00ec07e81b3076a04ac03a8589007603f40b281b306520dcc4464169818e3a420b2c1b311ea06cc1ba890882c716b436a86d30d5e38dc3368e89076e127424c40fd807603f42d38165084608ec0bf831102d1056e0ad816282d3108c2d3823b02fe0ba20b1c7df0846169c36584830a5a) (ReplayFast.packedGroup 6 0x26e445c800f003f0a94062401193ae197c007c329123d002e00f801100160a94007800706e200b4003800f00160a9415580110afa0d1c285849d06ce0724266802b1e7a1a6200fc01100160a940078007038617dc24e83450799002e003800f0022002c0d9801f06e2108c130802d869e0f32015c37d10e1007e008810d00170044112801103660184007800700160f341b884a10b120b24045400b802206cc030800f000e01bc00f800b0cbe128471a86d31c6e13d44dd400b800e003c0308011036601bc00f89ad005a1b54369867f0d5e38dc0ab89d50b4600ac0bd8051093a13141fe83f91d0202bc1978f3500160994108818e80a307e400883010366001c4d6800f005a1b5433f806100de007c35786d31c6e055c4ea85a3005605ec09d800300a2105c240846680a300440d98007135a003c01686d50cfe0fb421c402b9cbe08ec16284170cd1007e007858d000e018400881b3137e0b444ed4011800e0c5400386f300a6046c16082ef00a6046c1628423089201443658e7b019605ec160811103f2004400780070766007c1bd802b0b0e16b436a86d30dfa1abc71b80a7064a21c422588be814f26640ab899080a7004400780070102014a045c2d7112102060bf842b0255014e37980530dfa0c94448865f117d01be4a689550cbe258a029c96f1332197c4be40118022001c18a402d9c6a2552008c0070dea001c14d81f90d96018408d82c50236000412f400f800e000c45e80f5000e000c152806f02360b0445e832505fe265a003c00f054a004400383bb1229001e01680070102004400782ab00a60ca439d886f113a22d4458807589d60e2c06d84850951014e016800700ea0202016c02d000f022c04080530022003c2be8583014e0d1c29d850b00ba01e40bd84c306ce03740f3844906520e2439e80070162155c45640a780220404007408b801e0a94008885b01c20d1c09e805c8103000c008800f054a164a029c06f0022003c1558053010213ac194888f10de0a1444e408180a601bc03080758022003c155858302fe3d1424d849d076e0ca443780d51169014e030802d8022003c152885b12360ee41874011801e00b40088053010201d4155808b08fe06bc19488a30446232a045c00f005a014c040857d035e0d1c285849d06ce07245a740758b0605fc24d8075023217a415982b106521d14283408180a600b4001839e80a700b400782a5000624c44308053126602042e4832511da0a841b04081801e0a9401687610eca004415982b10b0605fc24d80750232141a029c02d001e0a94430800312620aac46d858d0afa0c94476850b093a19744974011801e0aac037802d00c211fc0c3805301020ca445188cb0e8e1d0c44a8873083212841c585ad09da13bc36a86d30cfe1a2471b807f08721534744839501ee0042040c00f005a01bc03080530a4a160c7a2849d02fe126c155847f054a0acc19487450b5a1b7434d84cd0392022c3604053801e0aac037802d00c211fc152829d030e1d8c3af893311f6014c48485c9083202d436a86d30cfe1a243648f531c6e10e42a684ed09de0e5474480d7002306ac0084053801e0a94016806f10c20c9447687610eca160c0bf8f450936127404582a505661b0452c8360805b003c155857d005a02040538053016503761a3853b03220d9a029c1330652014c2c480dd044621b206ec58906b216b406e820b1149014e1ac833d10f2163471a86db0dba179434d88cf0ea61d3c203865d022a014c26984a3093e151c74d4133868e14ec28585cd02e21274194821b06ce072426686970d321a2436b8f43091503762c485ad0daa1abc79686d31c6e1b6c2f286890a86036c16a80d909aa159c25284a70e6a0cdc0b440b3801e0a94155802d0102029c05980dd10b2219c17d885281bb02cc0538081005a003c15582a5053a03740998345126d04ce1dc850911c1037606e81330942242a099c93701bb13ac1dc80b5121e238436a858d0d5e1b241c6848506d902ce0598081005a003c15582a50afa160c1a3853b0a16017424e80dd10a6163432e886281bb14fc1b384eb0392064426684490d2e0e2435186af02f209b429c40b3810202a400782ab014e0184159857d0b06000c06e817b0165037600782a505661b04053800f00c2020415582b30afa160c00181dd016704ec24086c2814f00b400782b30562160c0bf849b016601d408c80dd02fe126c1db81c3093a17dc19480a70a4a1d4428340dd8b06070c0bf849b00ea04641db849d0bee0a9415982b1014e14943b685068167003c0e184b9097a127429285f7010200b4059817f0b06126c1db82a5056602a436081c903ce0ca426686970d2a1abc71b866d04b20c7c19783431d121d4405840a78b12029c2d640b382fe003c2c1849b076e070c24e85f7005a0aac15280b310ce214c06ac0a71c6902ce00782b3054a0aac016817f0bee070c24e858309360edc059852506de0352053c6d50da61abc71b80a70cd903560bf858309360a943b6808a81671b047b986970d321a5435786d71c6e19b405980a788063a22040c02d001e0aac15280030102029c73d831301aa0374188832906460b8c25080db110d03761558329039a0c441948e7b09d616341c585ad06461b54357860f05560acc2be8583093a121c24285370a7e17441aa83170276)))) (q (q (ReplayFast.packedGroup 6 0x9c0848446810b2614250898c8103039c074858480eb0c3432d4051866a38ea007c5a30a4d00160018005001e11bc00181eb09ca0f3c78b403b88d20714231400f800a00ec028800f0dd216bc36a86a30f0a0e2478b4051800a11bc001403b801e00ec2fa404b83be064430c403b80760014001804b0b0615f415882b30556111c222818d0b6a0e5c1e780a309ca14c4721814f08d1012e01d87dd000600ec025800500a2189c2688191079e1392034c09b01320d5a028c0030c32177c0ef80888097000c04880048077003c002800308f617d2007c005000f06b40014005800e0894007800500a201a40f6847f01bd00b624e80a10725003e001800701020aac152829d0b0613ac0f58005010a00b40078075017e012c2c4803a80eb07ac10180748103001c02881b3000607ac0028069044a003c0408203009502060d98225001e08d404083b906522372040c32911c101d6194890b003e243a007c4eb001e223444b873110ae21ac03a80be801f0ca400788fc80d3000c016800680a3000c00381eb00a101560f589a480a30bfc1b4404b914a22a400fc0a101b1001e00382a50dd2012c00382ab054a0a74002801f00a60c8c275832510b2214c20c8050803f012c00382ab054a0a7400280030026007c2608419065213ac46980518b1a1eba025c051000d007e1988854801f0ee44804007800e003c00f855907a20c8c192820310b1007e0028007001e007c370804b0652080c472401f91c625cc43d821f0259001e007800502fe001c18e832f0342015400f832303510156370801f81b20b82007c00500a6003c00f805480c3066415f405580aa0184040805500c201a446788a5046a21d43388f6680d30c9402a406180c20c940a488ca80c30c9410180611151015602a89a706ea267a02ac0550292268a02ac055111621f42c4849080ab0ee41018986803f007c007806900a9020619288c680d30204192821880ab007c0408221001d007e040800f003e08d4101886c803f000c03483250006146400784911305003e02a800f003e225c43d889b00c3150c06c835b09a9007e1928975077225e2007c061010200ac00186cb0e6621ac2c68e35056e1b541c486af096a3ab42cf801f0a7e0fdc145800f07310226368819a8103000c1a88f0e80c3000c030806987ba030a030c32512e9014e0098002800b001403482ab054a000c009808100c202241cf8003002600b41018052811324c4101890c810b05fc069849a81030a942fa406980060a9432d806900de0c340d7406f8cb62184192830d11d901a6001865b00260a9418681d500d2080c174406986520c8c0254051854a0752016c3471e1d004e25781c2800b0014009805104fe014401681b3000a000c030820313d6014c4f3854f0722150c12c818a80c317ac44c4051805a06cc02889c71192278c506806107fe0e4403f806f02b901860d9806113c50146016800500a2000c0d982ed00a610640f5806107a6067c07984390d061a9c1c880c102f1018620c800303d601a4272849d089a115411d817100c1014e4f589e712b6150c02983ff0f9e015e351812680a701a424e861304621baa028c899139a0ee44e5402d86fe001412e8081005900c61c88030805b135c19282d2802707e4365800308ea00b40f5830300e6137c27284b308260f4c0cf8125002e004c1ef834306cd00b6001865b05fa00b2025c20310f900b601680a70dd100b601680810006166423a85b50cb607e402584df09ca02241e98619033e021404584170409012e2cc84750b6a196c0f281e903be178c7518619063614c40c9825900ae12cc720813107ae0e240c587850d421aa471b868500fe01442a589e8805b0154001865b05fa029c04080030b3211d42da865b03f200b404b831d063605c412c805309be139424e804a80a705c42cc84750b6a196c75181930a62015c24e84b31c8204c41eb83891c8611a40c584170206014c44d40578b3211d426e805708c9025e001802d0b3211d42da865b012e1274044861906ae05c404d80b309ca012e1ff83d3033e0214045841700a6012a045c58508d207dc2898f1880a7122c345869d0c46014c10f808b11c502ce0f285e2814f000c183865a809716cc44b4005800612d478781a3068e025c1bf8003096a3c3c1a381a3012e09742fa85f7000612d478781a3012e00ac365801f068e3ab429f804b0832001405384e10cde002a053c1e503d206442f182c0812f11d432d809709be07a42f1408b89161a3c378808f05f102260bd85de80df106421b86830bca09c42b64061872203bc2454053842a087c4808307057d014630d89e0805b18b40fc800302fe093c0ed861903be1b02015c35502f60c7200fc35306360a342e8401d8a82030a008c3530a5e0c6a007c00b07ae064c04484e1096e02c2005c413082202c2003c0030d9605fc258831d081e06041a9801d1cda12fc0584003800e002c455800f000e002c4558309000e002c00188ab064a04344c44003800e002c4558003001f0a941844003800e002c4558309000e002c4d9800f139e000c4f6806113de1624455832505a22622007c0070006002c4f6806113de26cc455801f0611002e003800b1172003c003800b002222e4152810d073900460018007001627fc0308a01137222e40088003000e002c4ff80611402) (q (ReplayFast.packedGroup 6 0x5fc05f42059e1e3ce4756420381861862100c201040507b60f6880d064a20c20f6c32703d903c615980f082af0a940ab40a1814208b41158204840f001437940a1857e0b1c08b80a0840b028c05082c084030c9c100420390720cb44454201864a20520d7c2a51ca208040d78e5e84030a947288f31063506ee15381ba838312bc07641b5838206d2043cf351cbe06fc04341ff83323d420f1c941064a21c2082c305054a394405f822b045a041400d81e283f3020409041f7896a13820f9c4bb091d07be0f7886300060cb441041ef8652000c07741e983de07a20f8c323078507be1938325101507b6196888283cf04740f3412b8256111a0f4c82f065a22020f3c10b004d044e116811283cb0bfc05f82a51cb608ac11680e903c604bc0d4810b020a076a0f1c0e907d5077e0cc81dd885a04ba0cec6d31c6e1b54357819d0cea3d8a0edc2a51cb60bfc0ebc22d1cbe02fc0e2c0e50241056e0ad8566834711bc78b40ed8846189c23781c480ef01dc076402f805e0b2a0c0c1a305e6115c0c041d3861a051a0e8c423025d073604d846a813b027405681f08397046c05f41c788e21f72088c1111a1506ee00b82c4836b01c40c282b30a21053e00181a6800300040a740ed800203b2074c00101d106c600087b88037000400d412f800204ba0d4c0010351022e000808a8113000404440a180020282005c0010015066600081988323000479140b1800202c2013c001004d06360008e2e83030a942ca835105c905660ac836882ff0414030c00100c105d60da819103e105c61cb84448147000408b80a282cb046c22440498b161504024415f83760a5c42e40ef90220cac431403380662d040778e0e82a703dc6f6403380660594598414f886610c401340c98b561b54357804904ce14e2063c58b0a823a2c092829500921b6c06485e5018e159a0a6c6a31ee1052657c8565168103c60c1843301e104ce04c80ad082904967458f2b0b8d0436215846681ef072c09240ed8b06109c21481991e75023e5fa80e718a500a6014808e81d70a0c0c040dd85ea053205ec5a3021902ee2118132814b057c052406f82ea06346f840299ede0372006c1cd001a01bc498400d805200340e84049809216aa006c029093a0e4c197800d1da611ca006c92f005212740068549124e3a1436a868907260cbc2dd87610eca23b40a982ab01760c740b8817f017a24241b588fa817b169411f82ab05d60c7418d80eb038d01f61d581d2805301f423788fb123e00a449980bd029224c205ec47500fb01f4476814f08e501f603e8931005224cc49785890b5602f436d85e51c5a218206fc1d70bf501f603e859701c101f605e80291266249c06f807d1261037e264892e80fb24bc49985490b1e01f43ee815281a315242c7807c817b0ffc27081b1103e07ac1144029817a076c01483ff09c23c3c7568091052223ec06f81ab01a2249c34280f681bf1d843b280df0f7202ea068c551121201fc1c8891e805300a40d188da80533ab429f858d005224ba05ec4dd07fe02f43b2876101a2137c26e8ead07e603b205ec92f017a173c2e889310b0e14fc01441db88ea24c20e2c1c50889074e274850e83a312d4499418d831a382a0e6c861065a000c40f41b3836638ac18d41cb839628242a58a0c8397150c2a48a04824b282c5088541141d02e60fe8273017200d409240578a86015c3c2407d80fa159a0e3c5a7084611bc2048133088a083c75741c589ba17b426f403b88d2038c01d41c382fe103a0dec25303670a3c12041af837e0d5a014c0290acd06b60a18a2e8357167425b85550b95005e00b8021024106a608b8107003506860278f0a833b150c14541778b3a173a074c0e902ed066e072818482270a8c17881130585065615182f11e95064e6408c1102822c120c6c17507622cb20c5c5410acd03b614880ec83030b3411b417b8a3a148c2c240d78a36035a0bcc5150b8905d60ba8b21075e37e20bac3ab075a2cf20b9c459089e16120b4c321037e0c6a0b2c3af07562c920b1c42307d501de08d807682bb0bbc743415b818e032203dc2ab0d9501e603d80791ea9053e0f584de81f303e4426414d86920d8a0a3c34706c5051606681f281870704061413f86ba09ec718413d8b4e04dc23441338c4e11bc095c04f0889049e2a18538824b18ec31e86350caa19aa067c0cf0ff9034626e80d109bd0456148855e82232bd40a18c78819307fc13380c8821b13dc1d2852a8207046c74341018b0615f423340f9905a040407c82ff10360ca440440f990120ca407c4101905a08544218101108a0e0c42585891c7e13ac4234101909213a42c780cf065e38fc1ea884a81f3394440d40cf819e3b2c7b840f78dba3a2a077c3ad1bf900a601485aa81cf050409f8aa681c314c42da40df83de0d341a580b081bb073c26640db813602742af40d9815602b42af409381262d1a06bc51f0b09035622c8f1a81a710b41c340cb82ea2a5c51a8a44818b168c07c40c3838e0c72060c0c11b1a2e8c1378d3e818303041338273172d03065c5826b1a7502fe15282c0816b06f4075813a816702cc5f88a5102862f72059c0b314de051462840b3827e050455140a787f20ea2045c5a501161612051c107004d028615382a9004d022e156808a812f026c04e856281170abc01340899c5e) (ReplayFast.packedGroup 6 0x2407b8d33169a329c0a180c50f7501860038176808700e401183050086092c1528f51008201b404c86190006039404c80d70309013e04780e714a9010e00182a500f2013c0218023060e00e4182816309f213dc0f380611ea2085472f80b50306085c1c483cf000e07d40f4850300e21a84100807d0a7e38dc2c8808480e304e40a4808f0259018603c81e703fd013e0118307060a00e41528003009e0af40fa84811cbe02d4059812c809f008c1838039060a010c2408003054a3d4400c8031033a024c0bf813307de095430c8e5502f603940c280710219010e011830700720c1412682490a0a010c0018f5103760a940018031003203cc2408007081e07140728047009e018418c80c102b5018618d8ba91ad236946a28265017207f4050817c809f103c001832f0636099404d80ab015e069420a806f07ae124c37140438d7e01e41528f51023a0742018c019009d009606787e10ffa0cd43f2402380c20a9472880bf00463dac0ce8039004a012c10a81cb000e06bc04d80430cb614cc07b8159006102860578115043900c63fd87ef0fd21f2c01887e480c3008c03c82a51ca202fc050822d020e0772014c2990bfa1bf2012c00300470a9403c806101fa009478d838102a6008c01c81af0156069422f8494804b054c03c806101fa008c152803900520092018c293006100a623b8eb9026a0692012c07900c2040405f80fd004a03a401182a5025e054c0798e79007204842bc859901a60e240aa816102a2119424e8007005210f4341867d0d6638dc0ab812482ab00e4030810100f203f409080bf004a03a40a98023054a055409a81a5092a11840b781cd035d04d6061813482ab054c03c806101fa00e40808121017e00940748023054a11540aa84950349055601c80ab035d02162df85bd08a60214250816b12bd054e03c806101fa008c1528039077e06bc05581a4824301e405f802501d20a941bd8155035e026c04683f102f100a64db883f12ee27340148950821714cc0a94101845a0822067c7fb0fe6033c3f740c58fda073c3f24061854a02fc0ce8e51045a01e40858039018a0404090801901ca186418e80c3037201842714101817e01e4728822b018a08b40c6817103cd031615280bf1ca208b40c8812101ca397a030c1011c96119403080c51e310646237810b80f2042c15281d6821700e41528e51017e06bc115822d0216079c04d80ab015e063404681a5082a05c422183bf07ad04b60968190834b061430c419d816a3c0418e41599616344c0a18c84827304e44284043808601b402082c680730bfc05f815900720bfc7638003007105e61c283d680730bfc01c8e8f00e6076a01cc2ed05fe00e40bc415582aa11b20bcc0bf05fe05e415d822b0a6606cc12b417985fe05e20aac15508c505ce289817281c7168c09080e903f2038c289846c811f27140474027818a0774013415b82b623220c5cb6d035a2e1a0bfce011c420ec45a340e781ce29ca0bec777047209e46e3404f809e0e6a0bcc2bf054e059200cc023003204820bbc0f7001238a20adc89902b622f20b2c1bd06c505260a48b4c81f703ec0adc391034a1f3a09cc32d1199013615f82c1009a07ea092c84f065a2322063ce571de1022e7af801b0115027619283230f79014619383230f69001e003805100fb05940bc4051800e00140f14007800e04e403e800700a200442c685a90da638dc36d85e50006001445c89fd013a0f7430b409d93fa27e430e8a0080fb001c03e813880ff39bc0cb407d800e00144c94051800e1ba2024cead040a0fcc04e81f6800f001c0f4858d0b521b6c2f286ab0daa1a8c00384eb0f0a012419381a7064a1ad4008807d1019012600381a7002207b406386b4800f001c0028049040e0044028858d0b521b6c2f286ab0daa19fc19288b7117617dc27885410316143c37e83ab00fd01264408995040e00444c8812504d201220abc1ed02ae0802028c325116e014445f407d8a82062c1d5850e800f001c03e86c7000e01f4002817680fb25bc43d800502b5001e0be8011000e07a42c685a90daa1a8c36d86ab0bca1e140f6807d0d6905f610381a682ef0c9c192880482cb0c9c192880080ef01dc0b2412d864e0c943d9407d8a8201f40c540fd854a05fa05cc279017100e603c81e4802300e40088003027204b407e819d02f216340be8176833b0c941938805100216340bec37303d103f6152807902c6139c27b84f903ce07a407e8f50802301e415280bb025a0044002819d045a397c0be81de833b0a9403c85a31ea203cc0d485af0b0a1b5420b867f08720a62096c079016303341bc40118272004410a812d03d10046152813900f202ec7a881bb081e16bc07286d502421a8c02781e90d6a004405882010b1a06720c8c7b7065a1efa0bcc827065a21a20bbc87b02b70cb4415413982722214196883282730c94193880e826308f410940bb8846189c05d810b025d041627b867281af1494215812e819b0a8c2d282ef047e0b9c09c83d9033102c63e7815b10d500e603c8104802306ac152817700f2167400880b1096a3ab400584e1032203341eb8131070a10ac01c818302f2035c0cc825483430a9478581a1045a3d420adc93b0c16254a093c15b024d075e0eb8e5082ef0d54061817683e307c420583c280a3152c028417f860a))) (q (q (ReplayFast.packedGroup 6 0x42408c8009000d007e0d1814e801b22f400080f4800f001c006401787ce005a006c00d00021bca006c039001a007c0168007007a057c1e683290b121f14448816d00a60042016c039000e00f4017815f079a07ac01680ec805f00bc01c800d007a001c00883cd065222ac33d88ba805f00e400381c10006057a00fc039000e02a40af400d800e00e4490803d124a007c0058407005e003200fc039000e248401e8925006e07ac00f800c806f00e401d4011807e00dc4be8005002100fe01f802b08ea000c008403f807e0ca402083c6807f00fc020c001008200c41b84041802200144ec40118002004201fc00105d100f601f8003007900fe02a803d8002037401dc00702bd0076039801c806f0d6400086ce804f009c1b1403586c6009c1b4402b861a3d72014c4230075007601c801c8017000c005401d8fa600d43ed801d000a00aa00ec0290f7a1f6400e800c806b027401887d080670cac07c4031844a001a017c543046500ae02887d080530e0c3ea4025804a223a013c1b902890096000856a801f003c1fd400980f60022011c021002a08ba00dc32f01a1003e01b81d880130aac0454007800a001c000801b0012003c29d401b80020d6400d83c91d0a1b54351862309d61b6c2f286af004603ba00dc32d06b2000474286db0bca1b5435786a30036203c40884eb0c46008e2a181270cc5006e74286d50d461624194800d104213ac3118543019100662138170802f0004782401180220ca4195880680130024194843e8013002440a401190b20cb440c400b8016206a007c3470b3e01ac02e84bb0369002e196832b10b5002619588668003000403c80b100020024005830700bd002e00082a50012041403c800f005600447a881a90146000c0988263096a06ac00581b0802301e415285db0331000600083070cb6000c0008599060e01e41528e51017e08ac11680e9002e006407e8479002100660008017030216641838e510036006200bc001060e006c0048e4908f2005a00cc0190045006e00083071d1d006612289c28003000401c8027001d005e2cf82a500f200e400d8049002e08ac0cc8025070a07ca00bc2a51ea206ec00c8017085613ec0cb402380460a8c02682e6802f005c0174025804a000c72f8185003710bc03f400f800200e400740119e3604f2000c039002200c40008e51042a011c08180390035000602382a300620afc00080790199000602382a30062000415f822b02ba03cc01c8067000a070c01986d50cfe00a2019ce851d1627ea000c047054600c40008033047e01341444033807200c472882150037006c2c581ec800300c402380bf1ca208ac151802f008e044c03c80311ca208ac000803900ce03f415185a7032a04dc78d832f1e9e12741c982008037006c2d4403180720bbc003402f881e066c012c0ab04ca05a2007c045064a003a00dc6d503d205340f6400f906e0cb4444400980460c141838039001e14cc003800901ee0a9400d8f51187a08541258e5f004a00cc5a6401b8072003c0118307054a006c00380f70012061c2998035098e0c1415e8117009606746ac8d33194e00bc5a6803f00da2f1c6e48069027e042a00dc023060e003c29983050072001c00480f7054a006c5a6803f0496091c5e38dc91ea235646c3819d008207f405c8ca700da03ac034810a803700e40078023060e0a94182800701ee0024299801b1c0601840188f51187a085472f8025006702d40a08ca68063110c018401b800e03dc00483ad0762018470c8e2501aa3c62007c023060a006c128824b048e00cc7a8804100da025406d81a9001d00ce011801b04963d4401c8023060a00d400d8041057201b404a80990c3202ec0e2401b8036008c01c8307000e009e00280588037006c01e803500460c142d1862708de108c01d82bd0572015a00dc047007a00d40118305060e00e403c82a500de3d44115822d0486006c72f80271dae104405b8086804f02d402180270066136c02740339c96020c059401b804601bc7a88243045a08ac152807900720c1401e85a3004e02f472f81a1003602d401980f1074e0f0403b831b1e62026c038407780d201c604683d680df0a9401c8023060a00d40378017081e03941e28eb9034a02ac0df82ce8087010c3fd87e50f960a4c6d7406f80460c141528031057a00f40bf8033089e015e0bd8254808f00e4003403d804609347a8803d0046092401a8039060a11bc00b82b900f206740b98047002a039410180e2808f168c023857f08da030c25781a4808f168c2c2818f085603640d2403d804609347a8803900460c1c1828035049a0ae401e811d0d7e01e40e8403d83760ae40038031007a0ffc2098057033a103c0e28175008e28e40c5811104e62324409889901f622f202bc7f70ff61fbc3fe804300ad011640983271111010e3f783910fd100f603785130a2e07e4040804709ba103c01e83d6806b008c18283070072010c2998071007e092c123807d006a120408d8077008a067a01ac187056a355c5e28dc51b0a00d4304827303fa037a03ec07d007e3d4402080a500da025c04284430a660f5c00380f707ea380c71283ab1c310216299806080fb0a947a8804100da071433340718006008c1838039060a010c29982a500fa3d440038e5f016a01c203ec2a50a660674003807183ea) (ReplayFast.packedGroup 4 0x2400080ff024630440638368801b002400881470006043c003800f00120094203800d0022000c195883d00360f52005c00b006500561958002802701cc003400d8706001a005c40707223d4c34b80628007001c000802b08ea002c001840703dd000e0038013005611d4000830d0706000c228800b06d20d8c0e4832f09a61a5c3518015001a0b7c16e84e704a6085427f8921123a0344492400d800e0c341b481b7070600ac039800d027500560e980068027001c18680030252000400e802b08ea002c03283690392052a001c007002600ac23a80028027001c00e830d000e01cc0008009024600ac23a8013006a032a009c00700e600040048123005611d400980c70325004e0038073005611d401340098012001e00080068013004c21184710256006422280090b3206240148001002a119c02d8eff023e027c04c80ad011201b47218017047a14c412a401588e200640048599031200a407080a6802711c47a640098002071c003c009000d0046001800f801e01d4004400f80ea0004003400d8002008400a802302ce0592003c007001d002600380050019001e0038001001208943794009806200042d786d50cfe053c0d3800903aa004c0f08010801300040a7800101220b8474281a7029e1b54351801f07122a3c0f886270882)) (q (ReplayFast.packedGroup 1 0x1bca003c1a70007001c18680110006002400a83291021002600781470022000c1ac800d00160024008800f028e000c1ac8407006500260088013001e) (ReplayFast.packedGroup 0 0x400380050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24784 : (runProg 6 (evenMask 217) (s24784,get4 s24784 0) p24784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h52 h64 h84 h88 h93 h100 h102 h107 h110 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s24784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4922 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5859 u114 114) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z2035 36),(R Z7103 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3380,(R (R Z7813 u44 44) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z268,(R (R Z5241 u86 86) u114 114),Z268,Z268⟩,⟨(R u7 Z1145 7),Z6771,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2294 u100 100),(R Z7252 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3710⟩,⟨⟨Z462,Z5381,Z462,Z462⟩,⟨Z1432,(R Z6841 u28 28),Z1432,Z1432⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7419 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3959 u117 117)⟩,⟨⟨(R u93 Z641 93),(R Z5628 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1700 65),Z6931,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2962 121),(R Z7623 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4949 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z6720 u88 88),Z883,Z883⟩,⟨(R u57 Z2102 57),(R Z7154 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3439,(R (R Z7844 u44 44) u52 52),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z325 71),(R Z5287 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1250 57),Z6788,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2404,(R Z7285 u52 52),Z2404,Z2404⟩,Z3775⟩,⟨⟨Z488,(R (R Z5405 u114 114) u120 120),Z488,Z488⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6859 u44 44),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2658,(R Z7466 u52 52),Z2658,Z2658⟩,Z4058⟩,⟨⟨(R u7 Z707 7),(R Z5648 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1771 36),(R Z6987 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z3057 121),(R (R Z7692 u28 28) u88 88),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5020,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z6736,Z969,Z969⟩,⟨Z2171,Z7181,Z2171,Z2171⟩,Z3505⟩,⟨⟨(R u7 Z341 7),(R (R Z5304 u86 86) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6808 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2443,Z7331,Z2443,Z2443⟩,Z3829⟩,⟨⟨Z548,(R Z5437 u114 114),Z548,Z548⟩,⟨(R u93 Z1580 93),(R Z6876 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2826,(R Z7526 u28 28),Z2826,Z2826⟩,(R (R Z4230 u86 86) u114 114)⟩,⟨⟨(R u71 Z746 71),(R Z5780 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1923 u117 117),Z7030,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7726 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4774 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5204 u86 86) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),Z6752,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u107 Z2234 107),Z7219,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3611⟩,⟨⟨(R u1 Z405 1),Z5326,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R Z6825 u44 44),Z1388,Z1388⟩,⟨(R (R Z2504 u110 110) u128 128),Z7376,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3866⟩,⟨⟨Z587,(R Z5497 u114 114),Z587,Z587⟩,⟨Z1638,Z6905,Z1638,Z1638⟩,⟨(R Z2876 u120 120),(R Z7587 u88 88),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4298 u117 117)⟩,⟨⟨Z795,Z5831,Z795,Z795⟩,⟨(R u7 Z1987 7),(R Z7051 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,(R Z7760 u28 28),Z3326,Z3326⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4930 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5866 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z2048 36),(R Z7121 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3386,Z7820,Z3386,Z3386⟩⟩,⟨⟨(R u102 Z288 102),(R Z5245 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1167 71),(R Z6775 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7265,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3735⟩,⟨⟨Z473,(R Z5393 u117 117),Z473,Z473⟩,⟨Z1436,(R Z6845 u28 28),Z1436,Z1436⟩,⟨Z2629,(R Z7439 u88 88),Z2629,Z2629⟩,(R Z3982 u86 86)⟩,⟨⟨Z653,(R Z5632 u114 114),Z653,Z653⟩,⟨Z1712,Z6952,Z1712,Z1712⟩,⟨(R u57 Z3019 57),(R Z7636 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4462⟩⟩,⟨⟨⟨Z35,(R Z4963 u120 120),Z35,Z35⟩,⟨(R Z888 u20 20),Z6724,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u121 Z2119 121),(R Z7159 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,(R (R Z7851 u44 44) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z329 71),(R Z5291 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z6793,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2415,Z7300,Z2415,Z2415⟩,Z3782⟩,⟨⟨Z493,(R Z5409 u120 120),Z493,Z493⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6863,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2662,Z7471,Z2662,Z2662⟩,(R Z4189 u86 86)⟩,⟨⟨(R u7 Z716 7),Z5652,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),(R Z7005 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7707 u88 88),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5039 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1005 84),Z6740,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7192 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3521⟩,⟨⟨(R u71 Z361 71),(R (R Z5308 u86 86) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z6812,Z1341,Z1341⟩,⟨Z2463,(R Z7341 u52 52),Z2463,Z2463⟩,Z3835⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5442,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1586,(R Z6880 u44 44),Z1586,Z1586⟩,⟨Z2830,Z7541,Z2830,Z2830⟩,(R (R Z4242 u86 86) u120 120)⟩,⟨⟨Z758,(R Z5785 u117 117),Z758,Z758⟩,⟨(R u118 (R u102 Z1956 102) 118),Z7037,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z3257,(R (R Z7732 u52 52) u88 88),Z3257,Z3257⟩,(R (R Z4781 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5209 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u30 Z1078 30),Z6757,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2239 107),Z7226,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3644⟩,⟨⟨(R u65 Z422 65),(R Z5346 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z6829 u28 28) u88 88),Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R Z7384 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3881⟩,⟨⟨Z591,(R Z5505 u117 117),Z591,Z591⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z6911,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7601 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4306⟩,⟨⟨Z799,(R Z5836 u120 120),Z799,Z799⟩,⟨(R u7 Z1995 7),(R Z7064 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3339,(R Z7780 u52 52),Z3339,Z3339⟩,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4934 u86 86) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5872 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z2058 102),(R Z7132 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3422,(R Z7827 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5271 u86 86) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z6779,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,(R Z7270 u52 52),Z2336,Z2336⟩,Z3756⟩,⟨⟨Z479,(R Z5397 u114 114),Z479,Z479⟩,⟨(R u84 Z1440 84),Z6849,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2640,(R Z7448 u28 28),Z2640,Z2640⟩,Z4010⟩,⟨⟨Z679,(R Z5638 u114 114),Z679,Z679⟩,⟨(R u36 Z1726 36),Z6966,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z3031 57),(R Z7645 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4986,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z6728,Z928,Z928⟩,⟨(R u121 Z2126 121),Z7164,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨(R u71 Z333 71),(R (R Z5295 u86 86) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6798,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2430,Z7313,Z2430,Z2430⟩,Z3805⟩,⟨⟨(R Z515 u43 43),(R Z5413 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1558,(R Z6867 u52 52),Z1558,Z1558⟩,⟨(R u84 Z2701 84),(R Z7481 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4213 u86 86)⟩,⟨⟨(R u7 Z723 7),Z5766,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1831 36),Z7013,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z3107,(R Z7712 u88 88),Z3107,Z3107⟩,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5054 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),(R Z6744 u44 44),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z2219 107),(R Z7198 u44 44),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3545⟩,⟨⟨(R u71 Z369 71),(R Z5312 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R Z6816 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7349 u44 44) u88 88),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3854⟩,⟨⟨Z574,Z5471,Z574,Z574⟩,⟨(R u93 Z1592 93),Z6885,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2848,Z7549,Z2848,Z2848⟩,(R Z4250 u86 86)⟩,⟨⟨Z776,(R Z5819 u117 117),Z776,Z776⟩,⟨(R u102 Z1963 102),(R Z7042 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7744 u28 28) u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5216 u86 86) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1087 30),Z6761,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2271 107),(R Z7240 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3656⟩,⟨⟨Z436,Z5350,Z436,Z436⟩,⟨Z1423,(R Z6833 u88 88),Z1423,Z1423⟩,⟨(R u57 Z2518 57),(R Z7394 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3885⟩,⟨⟨Z599,Z5612,Z599,Z599⟩,⟨(R u1 Z1672 1),Z6919,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2940 57),Z7609,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4338⟩,⟨⟨Z805,Z5845,Z805,Z805⟩,⟨(R u71 Z2012 71),(R Z7078 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,(R Z7799 u44 44),Z3353,Z3353⟩,(R Z4895 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4944,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,Z6716,Z871,Z871⟩,⟨(R u57 Z2089 57),(R Z7148 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3428,(R Z7832 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z320 71),(R Z5275 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),Z6784,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7275,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3760⟩,⟨⟨Z484,Z5401,Z484,Z484⟩,⟨(R u93 Z1487 93),(R Z6854 u52 52),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2651,Z7462,Z2651,Z2651⟩,Z4030⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5642 u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u102 Z1756 102),Z6981,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7678 u44 44),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4646⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z6732,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7169 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5299 u86 86) u114 114) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1317,(R Z6802 u44 44),Z1317,Z1317⟩,⟨(R u107 Z2438 107),Z7326,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3825⟩,⟨⟨(R u107 Z535 107),Z5417,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1572,Z6871,Z1572,Z1572⟩,⟨(R (R Z2741 u54 54) u61 61),Z7507,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4223 u86 86)⟩,⟨⟨(R u71 Z739 71),(R (R Z5775 u114 114) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1893 u38 38),(R Z7020 u52 52),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7716 u52 52) u88 88),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5200 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z6748,Z1023,Z1023⟩,⟨(R u107 Z2223 107),Z7208,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3572⟩,⟨⟨(R u1 Z395 1),(R Z5321 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,Z6821,Z1374,Z1374⟩,⟨Z2489,(R Z7356 u28 28),Z2489,Z2489⟩,Z3861⟩,⟨⟨Z583,(R Z5484 u117 117),Z583,Z583⟩,⟨Z1606,Z6896,Z1606,Z1606⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7566 u52 52),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z4282⟩,⟨⟨Z783,(R Z5826 u114 114),Z783,Z783⟩,⟨Z1977,Z7047,Z1977,Z1977⟩,⟨Z3321,(R (R Z7750 u28 28) u44 44),Z3321,Z3321⟩,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5221 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z6766,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2278 107),(R (R Z7244 u44 44) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3670⟩,⟨⟨Z452,(R Z5376 u114 114),Z452,Z452⟩,⟨Z1427,(R (R Z6837 u52 52) u88 88),Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z7407 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3923⟩,⟨⟨(R Z625 u29 29),Z5616,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1689 65),Z6926,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2955 121),(R Z7614 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4366⟩,⟨⟨Z809,(R (R Z5853 u114 114) u117 117),Z809,Z809⟩,⟨(R u71 Z2021 71),Z7090,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,(R Z7808 u44 44),Z3373,Z3373⟩,(R Z4900 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4924 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5862 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z2036 36),Z7113,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3382,(R Z7817 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z269 u38 38),(R Z5242 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1146 7),Z6772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,(R (R Z7253 u28 28) u44 44),Z2295,Z2295⟩,Z3712⟩,⟨⟨Z464,Z5390,Z464,Z464⟩,⟨Z1433,(R Z6842 u28 28),Z1433,Z1433⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7427,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u93 Z644 93),(R Z5629 u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1701 65),Z6939,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2963 121),(R Z7627 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4950,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R Z6721 u28 28),Z884,Z884⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7155,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3441,(R Z7845 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5288 u86 86) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R Z6789 u44 44),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2405,(R Z7289 u44 44),Z2405,Z2405⟩,Z3776⟩,⟨⟨Z489,(R Z5406 u114 114),Z489,Z489⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6860,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2659,Z7468,Z2659,Z2659⟩,Z4082⟩,⟨⟨(R u7 Z710 7),(R Z5649 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),(R (R Z6988 u44 44) u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7698 u88 88),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5036 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z6737 u88 88),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2177,(R Z7184 u44 44),Z2177,Z2177⟩,Z3506⟩,⟨⟨(R u7 Z342 7),(R Z5305 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1338 u122 122),Z6809,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2444 107),(R Z7332 u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3830⟩,⟨⟨Z551,(R Z5439 u117 117),Z551,Z551⟩,⟨(R u93 Z1581 93),Z6877,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2827,Z7532,Z2827,Z2827⟩,(R (R Z4237 u86 86) u117 117)⟩,⟨⟨(R u71 Z748 71),Z5781,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1951 102),(R Z7031 u44 44),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7727 u44 44) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4776 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5205 u86 86) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1060 93),(R Z6753 u88 88),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u107 Z2236 107),Z7220,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3613⟩,⟨⟨(R u65 Z415 65),Z5342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z6826,Z1389,Z1389⟩,⟨(R Z2505 u128 128),(R Z7379 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3868⟩,⟨⟨Z588,(R Z5498 u114 114),Z588,Z588⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z6906 u88 88),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R Z2877 u117 117),(R Z7590 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4299 u117 117)⟩,⟨⟨Z796,(R Z5833 u117 117),Z796,Z796⟩,⟨(R u7 Z1990 7),Z7052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,(R (R Z7761 u28 28) u52 52),Z3328,Z3328⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4931 u86 86) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5868,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z2049 36),(R Z7123 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3388,(R Z7823 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u102 Z291 102),(R Z5246 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1169 71),Z6776,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7267,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3737⟩,⟨⟨Z476,(R Z5394 u120 120),Z476,Z476⟩,⟨(R u84 Z1437 84),(R (R Z6846 u28 28) u52 52),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2632,(R (R Z7440 u44 44) u88 88),Z2632,Z2632⟩,Z3986⟩,⟨⟨Z654,(R Z5634 u117 117),Z654,Z654⟩,⟨(R u36 Z1714 36),(R Z6955 u44 44),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u57 Z3020 57),(R Z7638 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4981,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z6725,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7160,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3447⟩,⟨⟨(R u71 Z330 71),(R (R Z5292 u86 86) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6794,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2423 u43 43),Z7307,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3789⟩,⟨⟨Z496,Z5410,Z496,Z496⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6864,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2663,(R Z7472 u52 52),Z2663,Z2663⟩,(R Z4191 u86 86)⟩,⟨⟨(R u7 Z719 7),Z5761,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),Z7009,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7708 u44 44) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),Z6741,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7194,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R u71 Z362 71),(R (R Z5309 u86 86) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,Z6813,Z1355,Z1355⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7342,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3837⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5466,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1588,(R Z6881 u52 52),Z1588,Z1588⟩,⟨Z2836,Z7543,Z2836,Z2836⟩,(R Z4246 u86 86)⟩,⟨⟨Z765,(R Z5786 u120 120),Z765,Z765⟩,⟨(R u102 Z1957 102),Z7039,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7734 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4782 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5212 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z6758,Z1079,Z1079⟩,⟨(R u107 Z2240 107),(R Z7227 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3645⟩,⟨⟨(R u65 Z424 65),Z5347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R Z6830 u88 88),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z7387,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3882⟩,⟨⟨Z593,Z5609,Z593,Z593⟩,⟨Z1659,Z6912,Z1659,Z1659⟩,⟨(R (R Z2902 u54 54) u64 64),Z7605,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4308⟩,⟨⟨Z800,Z5837,Z800,Z800⟩,⟨(R u7 Z1996 7),(R Z7072 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3341,(R Z7787 u44 44),Z3341,Z3341⟩,(R Z4879 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4935 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z6713,Z859,Z859⟩,⟨(R u102 Z2071 102),Z7140,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3424,(R (R Z7828 u44 44) u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z317 7),(R Z5272 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,Z6780,Z1197,Z1197⟩,⟨Z2339,Z7271,Z2339,Z2339⟩,Z3757⟩,⟨⟨Z480,Z5398,Z480,Z480⟩,⟨Z1443,Z6850,Z1443,Z1443⟩,⟨Z2642,(R (R Z7451 u28 28) u52 52),Z2642,Z2642⟩,Z4018⟩,⟨⟨Z680,(R (R Z5639 u114 114) u117 117),Z680,Z680⟩,⟨(R u36 Z1728 36),(R Z6967 u44 44),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z3033 57),(R Z7663 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4987 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z6729 u52 52),Z932,Z932⟩,⟨(R u121 Z2128 121),(R Z7165 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3488⟩,⟨⟨Z334,(R Z5296 u86 86),Z334,Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6799,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2432 107),(R Z7316 u44 44),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3806⟩,⟨⟨(R Z519 u43 43),(R Z5414 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1559,Z6868,Z1559,Z1559⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),(R Z7488 u52 52),(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩,(R Z4214 u86 86)⟩,⟨⟨(R u7 Z725 7),(R Z5768 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7016,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z3117,(R Z7713 u88 88),Z3117,Z3117⟩,(R Z4734 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5193 u86 86),Z88,Z88⟩,⟨(R (R u84 Z1017 84) u88 88),Z6745,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u107 Z2220 107),(R Z7200 u52 52),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3546⟩,⟨⟨(R Z386 u88 88),Z5314,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R Z1364 u28 28),Z6817,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7351 u52 52) u88 88),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3858⟩,⟨⟨Z575,Z5472,Z575,Z575⟩,⟨(R u93 Z1594 93),Z6889,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2849,(R Z7557 u44 44),Z2849,Z2849⟩,(R Z4251 u86 86)⟩,⟨⟨Z777,Z5821,Z777,Z777⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z7043 u28 28),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R Z3263 u125 125),(R Z7745 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5218 u86 86) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z6762 u52 52),Z1088,Z1088⟩,⟨(R u107 Z2272 107),(R Z7241 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3658⟩,⟨⟨Z440,Z5351,Z440,Z440⟩,⟨Z1424,(R Z6834 u88 88),Z1424,Z1424⟩,⟨(R u57 Z2521 57),(R Z7395 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3895⟩,⟨⟨(R Z620 u29 29),(R Z5613 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1674 1),Z6920,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2945 57),(R Z7610 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4342⟩,⟨⟨Z806,(R Z5848 u117 117),Z806,Z806⟩,⟨(R u71 Z2013 71),Z7079,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,Z7800,Z3355,Z3355⟩,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4945,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z6717,Z873,Z873⟩,⟨(R u57 Z2091 57),Z7149,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3430,Z7834,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z321 71),(R Z5276 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),Z6785,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7276 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3762⟩,⟨⟨Z485,Z5402,Z485,Z485⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6856,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2652,Z7463,Z2652,Z2652⟩,(R Z4038 u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5645,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z6982 u28 28) u88 88),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z3048 121),(R Z7684 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5015 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),Z6733,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7170 u52 52),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3500⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1322,(R Z6804 u52 52),Z1322,Z1322⟩,⟨(R u107 Z2439 107),Z7327,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3826⟩,⟨⟨Z540,Z5433,Z540,Z540⟩,⟨(R Z1574 u29 29),(R Z6872 u52 52),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7508 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4225 u86 86)⟩,⟨⟨(R u71 Z740 71),(R (R Z5776 u114 114) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),Z7021,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3211,(R Z7718 u88 88),Z3211,Z3211⟩,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5201 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),Z6749,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u107 Z2226 107),Z7210,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3574⟩,⟨⟨(R u1 Z398 1),(R Z5323 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,Z6822,Z1379,Z1379⟩,⟨Z2498,(R Z7357 u28 28),Z2498,Z2498⟩,Z3862⟩,⟨⟨Z584,Z5486,Z584,Z584⟩,⟨(R u30 Z1608 30),(R Z6897 u44 44),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7574 u44 44),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z4286⟩,⟨⟨Z785,(R Z5827 u114 114),Z785,Z785⟩,⟨(R u7 Z1981 7),Z7048,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R Z7751 u28 28),Z3322,Z3322⟩,Z4797⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5237 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z6767,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,(R Z7247 u88 88),Z2280,Z2280⟩,Z3696⟩,⟨⟨Z453,(R Z5378 u117 117),Z453,Z453⟩,⟨(R u84 Z1428 84),(R Z6838 u88 88),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7415,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3947⟩,⟨⟨(R u93 Z628 93),Z5625,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),Z6927,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2956 121),Z7615,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4430⟩,⟨⟨Z810,(R Z5856 u114 114),Z810,Z810⟩,⟨(R u71 Z2022 71),(R Z7091 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z7809,Z3375,Z3375⟩,(R Z4901 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4927 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z5864 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2038,(R Z7114 u44 44),Z2038,Z2038⟩,⟨Z3384,Z7818,Z3384,Z3384⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5243 u86 86) u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),Z6773,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2306,(R (R Z7255 u28 28) u52 52),Z2306,Z2306⟩,Z3713⟩,⟨⟨Z469,(R Z5391 u114 114),Z469,Z469⟩,⟨(R u84 Z1434 84),(R Z6843 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2613,(R Z7436 u88 88),Z2613,Z2613⟩,Z3967⟩,⟨⟨Z647,Z5630,Z647,Z647⟩,⟨(R u65 Z1704 65),Z6941,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7628 u44 44) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4951,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z6722,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7156 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,(R Z7848 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5289 u86 86) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6790,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2409,(R Z7290 u52 52),Z2409,Z2409⟩,Z3778⟩,⟨⟨Z490,(R Z5407 u114 114),Z490,Z490⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6861 u52 52),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2660,Z7469,Z2660,Z2660⟩,Z4094⟩,⟨⟨(R u7 Z713 7),(R Z5650 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),(R Z6994 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z3059 121),(R (R Z7701 u44 44) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5037,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),(R Z6738 u28 28),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7186 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R u7 Z343 7),(R Z5306 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6810,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2451,Z7338,Z2451,Z2451⟩,Z3831⟩,⟨⟨Z557,(R Z5440 u120 120),Z557,Z557⟩,⟨(R u93 Z1582 93),(R Z6878 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2828,(R Z7535 u44 44),Z2828,Z2828⟩,(R (R Z4238 u86 86) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5782,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R Z7032 u44 44) u52 52),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R Z3237 u61 61),(R (R (R Z7728 u44 44) u52 52) u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R (R Z4778 u86 86) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5206 u86 86),Z141,Z141⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z6754 u28 28),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u107 Z2237 107),Z7222,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3619⟩,⟨⟨(R u65 Z418 65),Z5344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z6827 u52 52),Z1390,Z1390⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7381 u52 52),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3875⟩,⟨⟨Z589,(R Z5500 u120 120),Z589,Z589⟩,⟨(R (R Z1655 u94 94) u128 128),Z6909,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2888,(R Z7592 u28 28),Z2888,Z2888⟩,(R Z4300 u117 117)⟩,⟨⟨Z797,(R Z5834 u117 117),Z797,Z797⟩,⟨(R u7 Z1992 7),Z7056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,Z7769,Z3335,Z3335⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4932 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5869 u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2050,(R (R Z7124 u44 44) u88 88),Z2050,Z2050⟩,⟨Z3390,Z7824,Z3390,Z3390⟩⟩,⟨⟨(R Z294 u86 86),(R Z5269 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1171 71),(R Z6777 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7268 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3738⟩,⟨⟨Z477,Z5395,Z477,Z477⟩,⟨(R u84 Z1438 84),(R Z6847 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2633,(R Z7445 u28 28),Z2633,Z2633⟩,Z3990⟩,⟨⟨Z657,Z5636,Z657,Z657⟩,⟨(R u36 Z1715 36),Z6959,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z3022 57),(R (R Z7639 u44 44) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4573 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z6726,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7162,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3470⟩,⟨⟨(R u71 Z331 71),(R Z5293 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z6795 u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2426 u43 43),Z7308,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3801⟩,⟨⟨Z499,Z5411,Z499,Z499⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6865 u44 44),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2664,Z7474,Z2664,Z2664⟩,(R Z4192 u86 86)⟩,⟨⟨(R u7 Z720 7),(R Z5762 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1822 36),Z7011,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7709 u88 88),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4710 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5041,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1011 84),Z6742,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u107 Z2216 107),Z7195,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3524⟩,⟨⟨(R u71 Z365 71),(R (R Z5310 u86 86) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R Z6814 u44 44),Z1358,Z1358⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7347 u88 88),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3840⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5467 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1589,(R Z6883 u52 52),Z1589,Z1589⟩,⟨Z2837,Z7547,Z2837,Z2837⟩,(R Z4248 u86 86)⟩,⟨⟨Z771,Z5788,Z771,Z771⟩,⟨(R u118 (R u102 Z1960 102) 118),Z7040,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7741 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4783 u86 86)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5214 u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u30 Z1081 30),Z6759,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2241 107),Z7233,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3649⟩,⟨⟨(R u65 Z427 65),(R Z5348 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1421,(R Z6831 u88 88),Z1421,Z1421⟩,⟨(R u57 Z2515 57),(R Z7390 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3883⟩,⟨⟨Z594,Z5610,Z594,Z594⟩,⟨(R u1 Z1663 1),(R Z6913 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7607,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4310⟩,⟨⟨Z803,(R Z5841 u114 114),Z803,Z803⟩,⟨(R u7 Z1997 7),Z7075,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,(R Z7796 u52 52),Z3351,Z3351⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4936 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z6714,Z864,Z864⟩,⟨(R (R Z2081 u100 100) u120 120),Z7145,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3425,(R Z7829 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5273 u86 86) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1198,(R Z6782 u88 88),Z1198,Z1198⟩,⟨(R (R Z2342 u110 110) u125 125),Z7273,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3758⟩,⟨⟨Z482,(R Z5399 u117 117),Z482,Z482⟩,⟨(R u93 Z1484 93),Z6851,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2644,Z7454,Z2644,Z2644⟩,Z4022⟩,⟨⟨Z683,(R (R Z5640 u114 114) u120 120),Z683,Z683⟩,⟨Z1732,Z6977,Z1732,Z1732⟩,⟨(R u121 Z3045 121),(R Z7669 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4586⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4988 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,Z6730,Z935,Z935⟩,⟨Z2136,Z7166,Z2136,Z2136⟩,Z3489⟩,⟨⟨(R u7 Z335 7),(R Z5297 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,Z6800,Z1288,Z1288⟩,⟨(R u107 Z2433 107),Z7320,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3818⟩,⟨⟨(R u107 Z526 107),(R Z5415 u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1560,Z6869,Z1560,Z1560⟩,⟨Z2735,Z7494,Z2735,Z2735⟩,(R Z4221 u86 86)⟩,⟨⟨(R u71 Z733 71),(R Z5770 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z7017,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z3118 u122 122) u128 128),(R (R Z7714 u44 44) u88 88),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,Z4735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5195 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z6746 u52 52),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u107 Z2221 107),Z7202,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3547⟩,⟨⟨(R u1 Z389 1),Z5317,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R Z6818 u88 88),Z1368,Z1368⟩,⟨Z2485,(R Z7352 u88 88),Z2485,Z2485⟩,Z3859⟩,⟨⟨Z576,(R Z5482 u114 114),Z576,Z576⟩,⟨(R u93 Z1595 93),Z6894,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2868,(R Z7561 u44 44),Z2868,Z2868⟩,Z4262⟩,⟨⟨Z779,(R Z5823 u114 114),Z779,Z779⟩,⟨(R u118 (R u102 Z1969 102) 118),Z7045,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z3317,(R Z7748 u28 28),Z3317,Z3317⟩,Z4794⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5219 u86 86) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6763,Z1129,Z1129⟩,⟨(R u107 Z2274 107),(R Z7242 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3661⟩,⟨⟨Z446,Z5374,Z446,Z446⟩,⟨(R u84 Z1425 84),(R (R Z6835 u44 44) u88 88),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2525 57),Z7404,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3899⟩,⟨⟨Z621,(R Z5614 u120 120),Z621,Z621⟩,⟨(R u1 Z1675 1),(R Z6921 u88 88),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2947 57),Z7612,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4358 u120 120)⟩,⟨⟨Z807,(R Z5849 u117 117),Z807,Z807⟩,⟨(R u71 Z2016 71),(R Z7080 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,(R Z7801 u52 52),Z3357,Z3357⟩,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4946 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,Z6718,Z881,Z881⟩,⟨(R u57 Z2093 57),Z7152,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3434,(R Z7837 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z322 71),(R Z5285 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z6786,Z1235,Z1235⟩,⟨Z2401,(R Z7279 u44 44),Z2401,Z2401⟩,Z3763⟩,⟨⟨Z486,(R Z5403 u114 114),Z486,Z486⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6857,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2655,(R Z7464 u44 44),Z2655,Z2655⟩,Z4042⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5646,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,(R Z6984 u88 88),Z1765,Z1765⟩,⟨(R u121 Z3055 121),(R Z7687 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z6734,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7172 u52 52),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u7 Z339 7),(R (R Z5301 u86 86) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z6806,Z1328,Z1328⟩,⟨(R u107 Z2440 107),(R Z7328 u44 44),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3827⟩,⟨⟨Z546,Z5435,Z546,Z546⟩,⟨(R Z1577 u29 29),(R Z6874 u44 44),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7516 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4226 u86 86)⟩,⟨⟨(R u71 Z742 71),(R Z5777 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1899 102),Z7026,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7719 u44 44) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4768 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5202 u86 86) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z6750,Z1046,Z1046⟩,⟨(R u107 Z2228 107),(R Z7211 u44 44),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3579⟩,⟨⟨(R u1 Z401 1),(R Z5324 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1384,Z6823,Z1384,Z1384⟩,⟨(R (R Z2501 u110 110) u128 128),Z7370,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3863⟩,⟨⟨Z585,Z5487,Z585,Z585⟩,⟨Z1614,Z6900,Z1614,Z1614⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7581 u88 88),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4288⟩,⟨⟨Z787,(R Z5828 u117 117),Z787,Z787⟩,⟨(R u7 Z1984 7),(R Z7049 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,(R Z7754 u28 28),Z3323,Z3323⟩,Z4800⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5239 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6768 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2281,(R Z7249 u28 28),Z2281,Z2281⟩,Z3707⟩,⟨⟨Z456,(R Z5379 u120 120),Z456,Z456⟩,⟨(R u84 Z1429 84),(R Z6839 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7416,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z3951 u114 114)⟩,⟨⟨(R u93 Z631 93),(R Z5626 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1695 65),(R Z6928 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2957 121),(R Z7616 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4437⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2023 71),Z7100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z7810 u52 52),Z3376,Z3376⟩,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4929 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5865 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z2047 36),Z7117,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3385,(R Z7819 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z5244 u86 86) u120 120),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1149 7),Z6774,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2308,Z7258,Z2308,Z2308⟩,Z3733⟩,⟨⟨Z472,Z5392,Z472,Z472⟩,⟨(R u84 Z1435 84),(R (R Z6844 u28 28) u44 44),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2626,(R Z7437 u88 88),Z2626,Z2626⟩,Z3974⟩,⟨⟨Z652,Z5631,Z652,Z652⟩,⟨Z1706,(R Z6942 u44 44),Z1706,Z1706⟩,⟨Z3018,(R Z7632 u52 52),Z3018,Z3018⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4953,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z6723,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2117 121),Z7158,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,(R (R Z7849 u44 44) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z328 71),(R Z5290 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z6791 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2411,(R Z7292 u52 52),Z2411,Z2411⟩,Z3780⟩,⟨⟨Z492,(R Z5408 u117 117),Z492,Z492⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6862,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2661,(R Z7470 u44 44),Z2661,Z2661⟩,(R Z4110 u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z5651 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),(R Z6996 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7705 u88 88),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4682 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5038 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z6739,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7187,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5307 u86 86) u117 117) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6811,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2454,(R Z7339 u44 44),Z2454,Z2454⟩,Z3833⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5441,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1583 93),(R (R Z6879 u44 44) u52 52),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2829,Z7539,Z2829,Z2829⟩,(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5784 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1954 102),(R Z7036 u52 52),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3256,(R (R Z7729 u44 44) u88 88),Z3256,Z3256⟩,(R (R Z4780 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5207 u86 86),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1077,Z6756,Z1077,Z1077⟩,⟨(R u107 Z2238 107),(R Z7223 u44 44),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3620⟩,⟨⟨(R u65 Z421 65),Z5345,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z6828,Z1391,Z1391⟩,⟨Z2507,Z7383,Z2507,Z2507⟩,Z3880⟩,⟨⟨Z590,(R Z5504 u117 117),Z590,Z590⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6910,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7598,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4302 u120 120)⟩,⟨⟨Z798,(R Z5835 u120 120),Z798,Z798⟩,⟨(R u7 Z1993 7),Z7063,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3337,(R Z7778 u44 44),Z3337,Z3337⟩,(R Z4862 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4933 u86 86) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5871 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2054 u38 38),(R Z7130 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3413,(R Z7825 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z310 7),(R Z5270 u86 86),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),Z6778,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,Z7269,Z2334,Z2334⟩,Z3739⟩,⟨⟨Z478,Z5396,Z478,Z478⟩,⟨Z1439,Z6848,Z1439,Z1439⟩,⟨(R Z2634 u52 52),(R Z7446 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3998⟩,⟨⟨Z663,Z5637,Z663,Z663⟩,⟨Z1720,Z6964,Z1720,Z1720⟩,⟨(R u57 Z3029 57),(R Z7640 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4985 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z6727 u44 44),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7163 u44 44),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3471⟩,⟨⟨(R u71 Z332 71),(R (R Z5294 u86 86) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z6797,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2428 107),(R Z7309 u88 88),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3803⟩,⟨⟨Z514,(R (R Z5412 u117 117) u120 120),Z514,Z514⟩,⟨Z1553,Z6866,Z1553,Z1553⟩,⟨Z2665,(R Z7479 u44 44),Z2665,Z2665⟩,(R Z4202 u86 86)⟩,⟨⟨(R u7 Z722 7),(R Z5764 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1825 36),(R Z7012 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7710 u52 52) u88 88),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1012 84),Z6743,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u107 Z2217 107),Z7197,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3525⟩,⟨⟨(R u71 Z367 71),(R (R Z5311 u86 86) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1361,Z6815,Z1361,Z1361⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7348 u88 88),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3841⟩,⟨⟨Z573,(R Z5469 u117 117),Z573,Z573⟩,⟨(R u93 Z1590 93),Z6884,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2839,(R Z7548 u44 44),Z2839,Z2839⟩,(R Z4249 u86 86)⟩,⟨⟨Z774,(R Z5817 u114 114),Z774,Z774⟩,⟨(R u118 (R u102 Z1962 102) 118),Z7041,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7743 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5215 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z6760 u44 44),Z1082,Z1082⟩,⟨(R u107 Z2269 107),(R Z7234 u44 44),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R Z5349 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R Z6832 u88 88),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2516 57),Z7391,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3884⟩,⟨⟨Z597,(R Z5611 u114 114),Z597,Z597⟩,⟨(R u1 Z1666 1),Z6916,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z7608 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4330⟩,⟨⟨Z804,(R Z5842 u114 114),Z804,Z804⟩,⟨(R u71 Z2010 71),Z7077,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,Z7798,Z3352,Z3352⟩,(R Z4892 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4939,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,Z6715,Z869,Z869⟩,⟨Z2083,Z7147,Z2083,Z2083⟩,⟨Z3427,(R Z7830 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5274 u86 86) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R Z6783 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7274 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3759⟩,⟨⟨Z483,(R Z5400 u120 120),Z483,Z483⟩,⟨(R u93 Z1485 93),(R Z6852 u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2647,Z7461,Z2647,Z2647⟩,(R Z4026 u114 114)⟩,⟨⟨Z689,(R Z5641 u114 114),Z689,Z689⟩,⟨(R u102 Z1743 102),(R Z6978 u44 44),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z3046 121),(R Z7671 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4989,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z6731,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7168 u44 44) u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3491⟩,⟨⟨(R u7 Z336 7),(R (R Z5298 u86 86) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1305 30),Z6801,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2435,(R Z7321 u88 88),Z2435,Z2435⟩,Z3823⟩,⟨⟨(R u107 Z529 107),(R Z5416 u120 120),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1571,(R Z6870 u44 44),Z1571,Z1571⟩,⟨(R (R Z2740 u54 54) u61 61),Z7505,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4222 u86 86)⟩,⟨⟨(R u71 Z736 71),Z5772,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R Z7018 u44 44),Z1871,Z1871⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7715 u88 88),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,Z4738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5198 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u88 88),Z6747,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u107 Z2222 107),Z7207,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3550⟩,⟨⟨(R u1 Z392 1),Z5319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z6819 u28 28),Z1373,Z1373⟩,⟨Z2487,(R Z7355 u28 28),Z2487,Z2487⟩,Z3860⟩,⟨⟨Z578,Z5483,Z578,Z578⟩,⟨Z1604,Z6895,Z1604,Z1604⟩,⟨Z2869,(R (R Z7562 u44 44) u52 52),Z2869,Z2869⟩,Z4274⟩,⟨⟨Z780,(R (R Z5824 u114 114) u117 117),Z780,Z780⟩,⟨(R (R u102 Z1972 102) u110 110),Z7046,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3319,(R Z7749 u28 28),Z3319,Z3319⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5220 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z6765,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2275 107),(R Z7243 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3663⟩,⟨⟨Z450,Z5375,Z450,Z450⟩,⟨Z1426,(R Z6836 u88 88),Z1426,Z1426⟩,⟨(R u121 Z2547 121),Z7406,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3915⟩,⟨⟨(R Z624 u29 29),Z5615,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u1 Z1677 1),Z6925,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7613,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4360 u120 120)⟩,⟨⟨Z808,Z5852,Z808,Z808⟩,⟨(R u71 Z2019 71),Z7088,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R Z7804 u44 44),Z3372,Z3372⟩,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4948 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z6719,Z882,Z882⟩,⟨(R u57 Z2100 57),Z7153,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3437,(R Z7843 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5286 u86 86) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z6787,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2403,(R Z7283 u44 44),Z2403,Z2403⟩,Z3764⟩,⟨⟨Z487,(R (R Z5404 u114 114) u117 117),Z487,Z487⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6858,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2657,Z7465,Z2657,Z2657⟩,Z4046⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5647 u117 117) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1768 36),(R Z6985 u88 88),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7690 u28 28) u88 88),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5019,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z6735,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2166,(R Z7177 u88 88),Z2166,Z2166⟩,Z3503⟩,⟨⟨(R u7 Z340 7),(R (R Z5302 u86 86) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6807 u88 88),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2441,(R Z7330 u52 52),Z2441,Z2441⟩,Z3828⟩,⟨⟨Z547,Z5436,Z547,Z547⟩,⟨Z1578,Z6875,Z1578,Z1578⟩,⟨Z2825,(R (R Z7518 u44 44) u88 88),Z2825,Z2825⟩,(R Z4227 u86 86)⟩,⟨⟨(R u71 Z745 71),(R Z5778 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1902 102),(R Z7027 u44 44),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7723 u44 44) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4771 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5203 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u29 29),Z6751,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u107 Z2232 107),(R Z7216 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3610⟩,⟨⟨(R u1 Z402 1),Z5325,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,Z6824,Z1386,Z1386⟩,⟨(R (R Z2503 u110 110) u128 128),Z7372,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3864⟩,⟨⟨Z586,Z5492,Z586,Z586⟩,⟨(R (R Z1631 u28 28) u64 64),Z6904,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7583 u88 88),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4297 u117 117)⟩,⟨⟨Z788,(R Z5829 u120 120),Z788,Z788⟩,⟨(R u7 Z1986 7),Z7050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3325,(R (R Z7759 u28 28) u44 44),Z3325,Z3325⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5240 u86 86),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z6769 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2287,(R Z7250 u28 28),Z2287,Z2287⟩,Z3708⟩,⟨⟨Z459,Z5380,Z459,Z459⟩,⟨(R u84 Z1431 84),(R Z6840 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7418,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3955⟩,⟨⟨(R u93 Z635 93),Z5627,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1698 65),(R Z6930 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2961 121),(R Z7619 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4439⟩,⟨⟨(R u1 Z817 1),(R (R Z5858 u114 114) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,Z7102,Z2030,Z2030⟩,⟨Z3378,(R Z7812 u44 44),Z3378,Z3378⟩,(R Z4921 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24784 ok24784)
