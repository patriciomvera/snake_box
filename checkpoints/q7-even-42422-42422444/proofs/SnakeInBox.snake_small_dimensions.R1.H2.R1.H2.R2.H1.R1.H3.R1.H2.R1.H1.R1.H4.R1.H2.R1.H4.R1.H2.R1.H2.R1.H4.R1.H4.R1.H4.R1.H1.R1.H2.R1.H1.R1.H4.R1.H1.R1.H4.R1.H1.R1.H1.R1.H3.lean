import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27180 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412417942723020161048) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 128657088397396) (lf 15235113123) (lf 15235113123)) (lf 114362968260804) (lf 1080995317913796814)) (node (node (lf 1302663) (lf 10469687324) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 131949449314390) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 118761551708308) (lf 3260685)) (node (node (lf 84023517438318590189256710) (lf 8264961094718503436332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 6493920523659648335884) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3490125)) (node (node (lf 18143888187405) (lf 8265123228703135580212) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7305793441184017317910) (lf 4765294659) (lf 4765294659)) (lf 7584145509) (lf 83571944112152))) (node (node (node (lf 872488965) (lf 102264782405656) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 126458870415456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966989007) (lf 974931)) (node (node (lf 5436219409) (lf 85769960734748) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 1080990362460094566) (lf 4228243499) (lf 4228243499)) (lf 66526963769431) (lf 3293467)) (node (node (lf 2214797335) (lf 8412634126500250615852) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 7969714092754625363980) (lf 135801968320663) (lf 135801968320663)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 2214846487) (lf 8633913996089433210934) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 7969849211738563002400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121098281) (lf 1080956277062172683))) (node (node (node (lf 92369178402950) (lf 954846691940007960) (lf 92369178402950) (lf 92369178402950)) (node (lf 3288670247) (lf 954875279242330188) (lf 3288670247) (lf 3288670247)) (lf 123709085573325) (lf 958517)) (node (node (lf 10403094675) (lf 8633913988392851816488) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 7010483398720960593928) (lf 1450033) (lf 1450033)) (lf 123159866671256) (lf 3326251)) (node (node (lf 119307280490633) (lf 1026915281094344748) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120508441) (lf 7305631310497920057364) (lf 8120508441) (lf 8120508441)) (lf 7181475939) (lf 3309935)) (node (node (lf 12819095703) (lf 8043735279319965663286) (lf 12819095703) (lf 12819095703)) (node (lf 5436383241) (lf 7674737344151785357360) (lf 5436383241) (lf 5436383241)) (lf 129207851638955) (lf 1008908580441292858))) (node (node (node (lf 774704907479523466) (lf 6715389547731715719196) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 58827026571307) (lf 116556286312532) (lf 58827026571307) (lf 58827026571307)) (lf 14698586323) (lf 1711431637323710524)) (node (node (lf 99516071190675) (lf 8486484150990983086120) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 7969849198544423469064) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122060489244874) (lf 3244351)) (node (node (lf 102814874558611) (lf 131953475846196) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 8781650059574266019860) (lf 4094124077) (lf 4094124077)) (lf 7449927719) (lf 3539325)) (node (node (lf 123705863905425) (lf 1026922977675739194) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314784459) (lf 8191327255104513048646) (lf 129207314784459) (lf 129207314784459)) (lf 1957999) (lf 983051)))) (node (node (node (node (lf 286731) (lf 92369177608216) (lf 286731) (lf 286731)) (node (lf 12148121763) (lf 15033172054) (lf 12148121763) (lf 12148121763)) (lf 1695823) (lf 1080995317645164718)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (node (lf 11068532865973856059404) (lf 1035947769116541018) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 52232775720983) (lf 3244303)) (node (node (lf 100615582834835) (lf 112161729380396) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363716799950764785684) (lf 7453151215494289850380) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 6376087631) (lf 3473749)) (node (node (lf 85837127663781805736230924) (lf 981883682867068980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704884293) (lf 8191327228716233981974) (lf 5704884293) (lf 5704884293)) (lf 8121098343) (lf 1008889888743620632))) (node (node (node (lf 319495) (lf 10201251864) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 128658162139236) (lf 100616656707747) (lf 100616656707747)) (lf 16040714443) (lf 679987)) (node (node (lf 14026940557) (lf 1053928082765594652) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 972881980969123902) (lf 7449600047) (lf 7449600047)) (lf 66526426882073) (lf 3178785)) (node (node (lf 1677893641) (lf 8634031084182186917932) (lf 1677893641) (lf 1677893641)) (node (lf 1107986125593821334) (lf 7969885229540465754124) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101321433) (lf 3490145)) (node (node (lf 4228112411) (lf 12214517814) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 7674728331454972461094) (lf 5436399685) (lf 5436399685)) (lf 61030211084387) (lf 12080734260))) (node (node (node (lf 614411) (lf 8265123213309972791320) (lf 614411) (lf 614411)) (node (lf 335911) (lf 981896877006602316) (lf 335911) (lf 335911)) (lf 132505178579089) (lf 974935)) (node (node (lf 12013723795) (lf 119858042454056) (lf 12013723795) (lf 12013723795)) (node (lf 62125695639569) (lf 7969714090555602108424) (lf 62125695639569) (lf 62125695639569)) (lf 1794139) (lf 3244337)) (node (node (lf 972865490711134356) (lf 100067638165556) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11584834534455804051498) (lf 7969759133148945661972) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15504023779) (lf 3424627)) (node (node (lf 1318945) (lf 8265123229802647207990) (lf 1318945) (lf 1318945)) (node (lf 729169) (lf 8781623053369664536624) (lf 729169) (lf 729169)) (lf 129207784521898) (lf 14630838362))) (node (node (node (lf 253969) (lf 7527082315773431414812) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 1008922872817385556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 46734814781461) (lf 210014640521278)) (node (node (lf 117110136283283) (lf 1026913082071089192) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 7674737322161552801800) (lf 3691421747) (lf 3691421747)) (lf 999919527894007962) (lf 3547567)) (node (node (lf 120407194820755) (lf 8265060178308352278580) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094009373) (lf 7969714098252183502870) (lf 4094009373) (lf 4094009373)) (lf 131407143526567) (lf 3441023)) (node (node (lf 1008894837821472912) (lf 13690912844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478226456714) (lf 8191327260602071187536) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7449960527) (lf 1008922873824018516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568200896536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347241) (lf 983126) (lf 15369347241) (lf 15369347241)) (lf 5302214727) (lf 7584210993)) (node (node (lf 1140957193) (lf 7822338307344378200092) (lf 1140957193) (lf 1140957193)) (node (lf 11879686285) (lf 1035951067651424352) (lf 11879686285) (lf 11879686285)) (lf 103367511432038939215151126) (lf 3162391)) (node (node (lf 711652314142883974) (lf 123156845821996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309031) (lf 8781316788803793485836) (lf 4228309031) (lf 4228309031)) (lf 1008928926708908190) (lf 3408215)) (node (node (lf 88521223348365) (lf 8634103146174271488052) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 7969849208440028119066) (lf 125908377247941) (lf 125908377247941)) (lf 843817) (lf 10470088732))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 131956831289446) (lf 100617059360931) (lf 100617059360931)) (lf 8781650092566125297862) (lf 2023603)) (node (node (lf 11879587985) (lf 8486276985408123666472) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 7969660047360073564168) (lf 16040468655) (lf 16040468655)) (lf 8120901717) (lf 3211559)) (node (node (lf 5972893705) (lf 94566053756972) (lf 5972893705) (lf 5972893705)) (node (lf 3691421721) (lf 7674521155976508391444) (lf 3691421721) (lf 3691421721)) (lf 15101321377) (lf 3457381)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 8191327237512327004198) (lf 5973352519) (lf 5973352519)) (lf 13355938164705535475786) (lf 1008905281637974068))) (node (node (node (lf 1663115) (lf 1026904285978066968) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 8855464088253328293964) (lf 3288670217) (lf 3288670217)) (lf 1080978823360118928) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 128654135607336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 7305658325498614562824) (lf 97318524526761) (lf 97318524526761)) (lf 50033349713947) (lf 3424565)) (node (node (lf 1269787) (lf 112162266251316) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 8191237155624174780436) (lf 105015911276699) (lf 105015911276699)) (lf 15504007331) (lf 3187075)) (node (node (lf 10625473221738958618640) (lf 123157785346106) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 7969885257028256448574) (lf 1663051) (lf 1663051)) (lf 7315742797) (lf 15436144742))) (node (node (node (lf 1187979) (lf 8486313007608072929308) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 8855491114249139077204) (lf 129204227498147) (lf 129204227498147)) (lf 102762974708232082422267924) (lf 3260675)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 8191291192222633558024) (lf 12550840499) (lf 12550840499)) (lf 6241869853) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 8412670159695316156468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 7305703369191469744150) (lf 105015911309487) (lf 105015911309487)) (lf 131407143297191) (lf 702645113813434392)) (node (node (lf 1368227) (lf 126457528238156) (lf 1368227) (lf 1368227)) (lf 100344827939109294114947140) (lf 110620845065368920025317422) (lf 1026943869403299936)))) (node (node (node (node (lf 1204363) (lf 810731503863889944) (lf 1204363) (lf 1204363)) (node (lf 125355869667490) (lf 128657491050586) (lf 125355869667490) (lf 125355869667490)) (lf 7449731143) (lf 16175194289)) (node (node (lf 3288473609) (lf 8043735265026314502172) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1035953266674679908) (lf 3288719399) (lf 3288719399)) (lf 5973401685) (lf 3293463)) (node (node (lf 1253401) (lf 11543707692) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 7969687071156861091852) (lf 100617327796375) (lf 100617327796375)) (lf 122610177917086) (lf 3391835)) (node (node (lf 86321998758028) (lf 1035926878395613236) (lf 86321998758028) (lf 86321998758028)) (node (lf 125358554316997) (lf 7305703374689027883040) (lf 125358554316997) (lf 125358554316997)) (lf 991333) (lf 11274616843))) (node (node (node (lf 92919001391241) (lf 918817894920978456) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 16107110512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7583965261) (lf 135255098540210)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 7305586267904576503816) (lf 12819226791) (lf 12819226791)) (lf 8120901657) (lf 3326247)) (node (node (lf 119307817394327) (lf 8412724198492798189612) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120623129) (lf 7674539170375017906196) (lf 8120623129) (lf 8120623129)) (lf 15101206689) (lf 3441003)) (node (node (lf 14966595743) (lf 7822338321638029361206) (lf 14966595743) (lf 14966595743)) (node (lf 5973270537) (lf 8781587021274110623786) (lf 5973270537) (lf 5973270537)) (lf 13355938164155175485482) (lf 12214919222))) (node (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 1080976068808933452) (lf 97318121824393) (lf 97318121824393)) (lf 5839167571) (lf 958525)) (node (node (lf 46731190542357) (lf 8265096200508301541416) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 7674638242969750470664) (lf 132503030833297) (lf 132503030833297)) (lf 12765561280206010400794) (lf 3359035)) (node (node (lf 85232590957989897410068490) (lf 123157382692916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 8781541973183208931348) (lf 104466155389082) (lf 104466155389082)) (lf 15369789637) (lf 3416479)) (node (node (lf 123705863954589) (lf 918836586618650682) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385855918090) (lf 7969885260326791331908) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584194605) (lf 15704612970))) (node (node (node (lf 1695889) (lf 8633895967397272535068) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 1026943867054456918) (lf 129205167022243) (lf 129205167022243)) (lf 119311307530389) (lf 3227913)) (node (node (lf 954862087519248530) (lf 100067101294636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388643) (lf 5682263784414951669772) (lf 12282388643) (lf 12282388643)) (lf 6241820749) (lf 3342667)) (node (node (lf 1286173) (lf 981883680853770292) (lf 1286173) (lf 1286173)) (node (lf 105015844192414) (lf 7305766419586253045782) (lf 105015844192414) (lf 105015844192414)) (lf 1071983720075411622) (lf 837753102903230488)) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (lf 114912724082885) (lf 132507192058063) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 155653) (lf 8486204919017992585240) (lf 155653) (lf 155653)) (node (lf 11611218083) (lf 131955623329876) (lf 11611218083) (lf 11611218083)) (lf 114362968260748) (lf 1080995317913796782)) (node (node (lf 1433735) (lf 119857237147676) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 8634085152666482901082) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 117112082825364) (lf 3293453)) (node (node (lf 84023517546408279848181766) (lf 8633895976193365557292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074931) (lf 7010429357724455305228) (lf 4094074931) (lf 4094074931)) (lf 6510338139) (lf 3375445)) (node (node (lf 33537319477269) (lf 8412697181293080428596) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033730115) (lf 7674728322658879438870) (lf 5033730115) (lf 5033730115)) (lf 8121016421) (lf 981868290710913048))) (node (node (node (lf 1409392645) (lf 837753101628162072) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 128657893703776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040730831) (lf 974899)) (node (node (lf 9731940489) (lf 8265123215508996046876) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1080992561483350122) (lf 7449468971) (lf 7449468971)) (lf 53332287348761) (lf 3326235)) (node (node (lf 1677910025) (lf 8855355984270085161004) (lf 1677910025) (lf 1677910025)) (node (lf 855784546461073558) (lf 7305703363693911605260) (lf 855784546461073558) (lf 855784546461073558)) (lf 12986944728738600517664) (lf 3375457)) (node (node (lf 4228128799) (lf 837769594302578742) (lf 4228128799) (lf 4228128799)) (node (lf 13826056326) (lf 8191327234213792120864) (lf 13826056326) (lf 13826056326)) (lf 925737) (lf 12080021511))) (node (node (node (lf 106507) (lf 981868287690981400) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 112158239801420) (lf 26940786663433) (lf 26940786663433)) (lf 132505178595533) (lf 2023543)) (node (node (lf 12013707411) (lf 112161460944936) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 7231844327605877866504) (lf 26941055115281) (lf 26941055115281)) (lf 14564360344) (lf 3457325)) (node (node (lf 119307817394313) (lf 1035922480349102124) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405189058061467672) (lf 7674566191972782178324) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 7181492323) (lf 3342703)) (node (node (lf 14966579351) (lf 8265096208204882935862) (lf 14966579351) (lf 14966579351)) (node (lf 729157) (lf 7969885249331675054128) (lf 729157) (lf 729157)) (lf 130857656139978) (lf 13690830855))) (node (node (node (lf 918820095555379338) (lf 94568469331996) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 58827831877675) (lf 8265123246295321624660) (lf 58827831877675) (lf 58827831877675)) (lf 14295916691) (lf 7449862207)) (node (node (lf 117108257235091) (lf 8634058103580927934504) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080961229026295952) (lf 7305793433487435923464) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122060489244826) (lf 3277119)) (node (node (lf 120407060603027) (lf 12080578612) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 7010456384819777716246) (lf 4094124061) (lf 4094124061)) (lf 6912794663) (lf 3359103)) (node (node (lf 725166411895472272) (lf 1035930176930496570) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314800843) (lf 8781650087062056714310) (lf 129207314800843) (lf 129207314800843)) (lf 7584211051) (lf 1138808)))) (node (node (node (node (lf 548875) (lf 756688306053644312) (lf 548875) (lf 548875)) (node (lf 15369347235) (lf 15301640278) (lf 15369347235) (lf 15369347235)) (lf 5436465227) (lf 1076488969238724782)) (node (node (lf 1695919) (lf 128653330300956) (lf 1695919) (lf 1695919)) (node (lf 11068532865974057410572) (lf 1053962167626055770) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 48934106488855) (lf 3260687)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170901) (lf 7674512144379207122956) (lf 12148170901) (lf 12148170901)) (lf 123710025195727) (lf 3490133)) (node (node (lf 88521223397525) (lf 8412724202890844700724) (lf 88521223397525) (lf 88521223397525)) (node (lf 6778626117) (lf 7010483408616565243930) (lf 6778626117) (lf 6778626117)) (lf 925799) (lf 1035911486239457304))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 14966972615) (lf 13651122103079349665842)) (node (node (lf 10805715081) (lf 1080949680529866780) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 5460866824533992112136) (lf 11879702699) (lf 11879702699)) (lf 6510288981) (lf 3244321)) (node (node (lf 5972893717) (lf 954857687056285740) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974220062870) (lf 8191327223218675843084) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025179297) (lf 3514795)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (node (lf 5973270597) (lf 7969876236634862157862) (lf 5973270597) (lf 5973270597)) (lf 61030211084331) (lf 918833289090400308))) (node (node (node (lf 1155211) (lf 981868289704280088) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 8412724216084984234060) (lf 2751782921) (lf 2751782921)) (lf 132506252353681) (lf 974903)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 8191075019440519381000) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52233044189267) (lf 3260721)) (node (node (lf 972861642219094152) (lf 102266661453876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834534455804051482) (lf 7305703368091958116372) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15772459235) (lf 3506547)) (node (node (lf 53328528793629) (lf 1008906380142968886) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973352457) (lf 7305793463174249873470) (lf 5973352457) (lf 5973352457)) (lf 1071985919098699946) (lf 15033491552))) (node (node (node (lf 385041) (lf 7822230220953321111580) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 8855464092651374805076) (lf 102816082665643) (lf 102816082665643)) (lf 51132995510293) (lf 210014103650366)) (node (node (lf 99516339658901) (lf 1035920281325846568) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 7969885227341442498568) (lf 3959857203) (lf 3959857203)) (lf 6510321755) (lf 3211591)) (node (node (lf 120409073901723) (lf 918833288083767348) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8191075027137100775446) (lf 1564735) (lf 1564735)) (lf 127008828350631) (lf 3473791)) (node (node (lf 1008894837687255184) (lf 119860458373196) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053962173263995018) (lf 8781650096957661364312) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 7449960495) (lf 123154362794070)))) (node (node (node (node (lf 1138823) (lf 774702706844860440) (lf 1138823) (lf 1138823)) (node (lf 15369412777) (lf 123159932829786) (lf 15369412777) (lf 15369412777)) (lf 6375989323) (lf 62129856716849)) (node (node (lf 2214731789) (lf 8265060165114212745244) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470540) (lf 1053965466160939104) (lf 96768634470540) (lf 96768634470540)) (lf 103367511432038939215052822) (lf 3211543)) (node (node (lf 819738705199775878) (lf 125355869110316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228309015) (lf 7969669056758351577100) (lf 4228309015) (lf 4228309015)) (lf 123160269373598) (lf 3424599)) (node (node (lf 720662262378037388) (lf 8855464075059188760628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14228750533) (lf 8191210137324945391642) (lf 14228750533) (lf 14228750533)) (lf 8121098341) (lf 954848891969896476))) (node (node (node (lf 1630343) (lf 128653061865496) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 15436021862) (lf 127005875298467) (lf 127005875298467)) (lf 1712209) (lf 1859795)) (node (node (lf 14027071633) (lf 774711502937882664) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 5903633718300100444168) (lf 11745452199) (lf 11745452199)) (lf 5973385241) (lf 3227943)) (node (node (lf 88520954929301) (lf 8412697176895033917484) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623157) (lf 8781325800401094754324) (lf 8120623157) (lf 8120623157)) (lf 15101272273) (lf 3506533)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (node (lf 663623) (lf 8781623047872106397734) (lf 663623) (lf 663623)) (lf 13355938164705535475754) (lf 1053941277911760948))) (node (node (node (lf 1155085) (lf 1053925883742339096) (lf 1155085) (lf 1155085)) (node (lf 335881) (lf 1026932873280389196) (lf 335881) (lf 335881)) (lf 1080987069898670224) (lf 16577773750)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 7674593206973476683784) (lf 132503030849709) (lf 132503030849709)) (lf 12765570287955625001034) (lf 3522869)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8781532965983954173972) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 3219847)) (node (node (lf 10625756950164884652048) (lf 125356808634426) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 8191246185913173721150) (lf 58829979623499) (lf 58829979623499)) (lf 7315742765) (lf 15435874315))) (node (node (node (lf 1187975) (lf 810733702887145500) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 1053958869091172436) (lf 129205167038635) (lf 129205167038635)) (lf 102762974726246480931749908) (lf 3318163)) (node (node (lf 810733705035423890) (lf 7527082324569524437036) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148170915) (lf 8191327221019652587528) (lf 12148170915) (lf 12148170915)) (lf 6510321749) (lf 3342663)) (node (node (lf 8043618172539944263818) (lf 8486457135990288580660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 7674638250666331865110) (lf 105015911309471) (lf 105015911309471)) (lf 135805189808295) (lf 702645114081869848)) (node (node (lf 1400995) (lf 128656551526476) (lf 1400995) (lf 1400995)) (lf 100344827939109294114947084) (lf 132507192090855) (lf 1053965467167572064)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (node (lf 125356406538402) (lf 131956025983066) (lf 125356406538402) (lf 125356406538402)) (lf 7449862223) (lf 16174948529)) (node (node (lf 5435957257) (lf 8265096193911231774748) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1053967665184194660) (lf 4228259887) (lf 4228259887)) (lf 66526426882133) (lf 3326231)) (node (node (lf 18143619768341) (lf 7822338316140471222316) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 7010483400919983849484) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3440987)) (node (node (lf 87971467526284) (lf 8855491096656953032756) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 7674638256163890004000) (lf 1630279) (lf 1630279)) (lf 8120999977) (lf 11275427880))) (node (node (node (lf 756688309946753158) (lf 954846689658306584) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486322021408760414342) (lf 8043735291414593568844) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62128917192781) (lf 991349)) (node (node (lf 1543675923) (lf 7527091329569755938856) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7674521149379438624776) (lf 16040452263) (lf 16040452263)) (lf 123709622493337) (lf 3195179)) (node (node (lf 119307280507017) (lf 8634085127377715462188) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557105689) (lf 7969687075554907602964) (lf 3557105689) (lf 3557105689)) (lf 1013431976446263456) (lf 3457387)) (node (node (lf 10671579287) (lf 8265060179407863906358) (lf 10671579287) (lf 10671579287)) (node (lf 581641) (lf 8191327239711350259754) (lf 581641) (lf 581641)) (lf 131407411962059) (lf 12214255627))) (node (node (node (lf 112710479126669) (lf 7822176177757792567324) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653513) (lf 981901273039814740) (lf 11879653513) (lf 11879653513)) (lf 6107603027) (lf 893021)) (node (node (lf 46732801155093) (lf 954855488033030184) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030800529) (lf 7231979435594699227144) (lf 132503030800529) (lf 132503030800529)) (lf 12765570287405265141786) (lf 3391803)) (node (node (lf 87421711769747) (lf 125356405981236) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 7969930269934786052116) (lf 102816283967642) (lf 102816283967642)) (lf 15369781444) (lf 3441021)) (node (node (lf 88521223381137) (lf 954865383637680186) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 7969930296323065118788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7315693645) (lf 16107233392))) (node (node (node (lf 1302667) (lf 102265050841116) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 123153356161110) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 117112149942421) (lf 3293449)) (node (node (lf 954862087519273109) (lf 7527091331768779194412) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12282388627) (lf 5903624713299868942348) (lf 12282388627) (lf 12282388627)) (lf 6241820701) (lf 3375437)) (node (node (lf 18143888236565) (lf 1008905279020646452) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 7674701301061115166742) (lf 105015844126878) (lf 105015844126878)) (lf 1108012517094375590) (lf 10201653272)) (node (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (lf 114912724082829) (lf 132507192058031) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 8855139800492854706200) (lf 286725) (lf 286725)) (node (lf 12148088995) (lf 14228062292) (lf 12148088995) (lf 12148088995)) (lf 112713499443340) (lf 8855513644349823500462)) (node (node (lf 1695879) (lf 123155772080156) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 1008926171352268890) (lf 1417261) (lf 1417261)) (lf 118761551593620) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 819749698234925100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 7231790286609372577804) (lf 3557187605) (lf 3557187605)) (lf 6510338135) (lf 3391829)) (node (node (lf 85837127663781805736280084) (lf 8486484157588052852788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 7969876227838769135638) (lf 5033746499) (lf 5033746499)) (lf 843877) (lf 981868290979348504))) (node (node (node (lf 73735) (lf 112160387203096) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 15033368672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 13893198023) (lf 811091)) (node (node (lf 10805715085) (lf 981870488727535644) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 720652914045222924) (lf 4228243495) (lf 4228243495)) (lf 8120901719) (lf 3490077)) (node (node (lf 5972893719) (lf 918828890037256236) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220161190) (lf 7674638245168773726220) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 12986944727638820388896) (lf 3408225)) (node (node (lf 6375612447) (lf 112162400469046) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 7969849215037097885734) (lf 126457663250566) (lf 126457663250566)) (lf 991273) (lf 12080701492))) (node (node (node (lf 221195) (lf 1008889885857857560) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 8265123241897275113548) (lf 3288670247) (lf 3288670247)) (lf 132506252353741) (lf 991351)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 7305631303900850290696) (lf 62125695672361) (lf 62125695672361)) (lf 15034163352) (lf 3178801)) (node (node (lf 720660063086346376) (lf 1053936878858616876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 7969714097152671875092) (lf 1531963) (lf 1531963)) (lf 7181459523) (lf 3482023)) (node (node (lf 14966841503) (lf 8634031089679745056822) (lf 14966841503) (lf 14966841503)) (node (lf 5973254153) (lf 7969930285327948841008) (lf 5973254153) (lf 5973254153)) (lf 130857656139946) (lf 14228185172))) (node (node (node (lf 918828891648401546) (lf 774704905868115996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90067113590792198824411146) (lf 8412697198885266473044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698569875) (lf 210014640652382)) (node (node (lf 99516339626131) (lf 8634085125178692206632) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961228892078224) (lf 7674728314962298044424) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 122060489179290) (lf 3309887)) (node (node (lf 120409073885339) (lf 7822338320538517733428) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 8191048005539336503318) (lf 4094074925) (lf 4094074925)) (lf 61029808136231) (lf 3383707)) (node (node (lf 1008894837821505688) (lf 1053944575440011322) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 981897982156300426) (lf 8191291228506517274698) (lf 981897982156300426) (lf 981897982156300426)) (lf 7584211047) (lf 981896878281670732)))) (node (node (node (node (lf 286739) (lf 8486258962213521129496) (lf 286739) (lf 286739)) (node (lf 15369412771) (lf 15435874390) (lf 15369412771) (lf 15369412771)) (lf 5436465223) (lf 1974385)) (node (node (lf 7600842271574581133446) (lf 131951865233436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686315) (lf 1080983765390327898) (lf 11879686315) (lf 11879686315)) (lf 52232641372183) (lf 3293455)) (node (node (lf 100615985488019) (lf 11543429164) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148162708) (lf 7969660049559096819724) (lf 12148162708) (lf 12148162708)) (lf 123710025195679) (lf 3539285)) (node (node (lf 88521223397517) (lf 8486511179185817124916) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778691653) (lf 7305631313796454940698) (lf 6778691653) (lf 6778691653)) (lf 991335) (lf 83572212826136))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 15301804132) (lf 127005338443943) (lf 127005338443943)) (lf 16040714439) (lf 2023651)) (node (node (lf 11879456905) (lf 6715389554328785485864) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 5534689829625983565832) (lf 11879702695) (lf 11879702695)) (lf 66526963769429) (lf 3277089)) (node (node (lf 2214797321) (lf 981879282807259180) (lf 2214797321) (lf 2214797321)) (node (lf 9076653868811560468630) (lf 8781623033578455236620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321425) (lf 3375461)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (node (lf 581701) (lf 7674737338654227218470) (lf 581701) (lf 581701)) (lf 61030076801099) (lf 954862086109429812))) (node (node (node (lf 1269899) (lf 1008889887468552216) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 8634085144969901506636) (lf 3288670217) (lf 3288670217)) (lf 1080987069898670284) (lf 7986798679)) (node (node (lf 12013756563) (lf 125355600674856) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 6494001586253917896712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 51133398212635) (lf 3309873)) (node (node (lf 972865490711134344) (lf 7822257255745224917044) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11584825526706189451290) (lf 7969786154746709934100) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15369789603) (lf 3252619)) (node (node (lf 53328528777241) (lf 1053942376416755766) (lf 53328528777241) (lf 53328528777241)) (node (lf 663561) (lf 7674728344649111994430) (lf 663561) (lf 663561)) (lf 7584194667) (lf 15301927012))) (node (node (node (lf 647215) (lf 8043591149838238384156) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1026937271326900308) (lf 129204361732267) (lf 129204361732267)) (lf 102762974726248130400632900) (lf 1974497)) (node (node (lf 117108525703317) (lf 1080956277599633448) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 8191246156226359771144) (lf 3959873587) (lf 3959873587)) (lf 6241869909) (lf 3227975)) (node (node (lf 120409073868947) (lf 8043735278220454035508) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 7969741119849947774998) (lf 4228341815) (lf 4228341815)) (lf 135805726941383) (lf 3506559)) (node (node (lf 1335331) (lf 123158993305676) (lf 1335331) (lf 1335331)) (lf 1053962173398212746) (lf 7449927759) (lf 9060679766)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (node (lf 15369412781) (lf 125358956118106) (lf 15369412781) (lf 15369412781)) (lf 7449731147) (lf 7583965233)) (node (node (lf 3288473613) (lf 8412634117704157593628) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 1080987063925211232) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3227927)) (node (node (lf 819742003801809030) (lf 126455380754476) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691307031) (lf 7010456379322219577356) (lf 3691307031) (lf 3691307031)) (lf 1008928926708908190) (lf 3490135)) (node (node (lf 87971467575444) (lf 1026919679140855860) (lf 87971467575444) (lf 87971467575444)) (node (lf 15302492357) (lf 7969876230037792391194) (lf 15302492357) (lf 15302492357)) (lf 925797) (lf 1008892087498440732))) (node (node (node (lf 2751668233) (lf 131951596797976) (lf 2751668233) (lf 2751668233)) (node (lf 127005875364007) (lf 131957099724906) (lf 127005875364007) (lf 127005875364007)) (lf 6510223439) (lf 1859763)) (node (node (lf 14027202705) (lf 98967321215016) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 7010438362724686807048) (lf 12819226795) (lf 12819226795)) (lf 8120967257) (lf 3260711)) (node (node (lf 84122774184073) (lf 8634058105779951190060) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691323417) (lf 7010456383720266088468) (lf 3691323417) (lf 3691323417)) (lf 123709622460577) (lf 3359083)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (node (lf 5436399625) (lf 7969849217236121141290) (lf 5436399625) (lf 5436399625)) (lf 13355938164705535279146) (lf 1080962875676033076))) (node (node (node (lf 42334217805837) (lf 1080947481506611224) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653543) (lf 1035940072535146572) (lf 11879653543) (lf 11879653543)) (lf 1080987069898653840) (lf 991351)) (node (node (lf 46732801122323) (lf 11275272232) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 7231916385199915925512) (lf 132503030849705) (lf 132503030849705)) (lf 12765570287955625000986) (lf 3227961)) (node (node (lf 50031738740763) (lf 12080300084) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454634) (lf 7969885233938512265236) (lf 104466155454634) (lf 104466155454634)) (lf 1876069) (lf 3375485)) (node (node (lf 10625756950164884619280) (lf 126456320278586) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979639883) (lf 8191327250706466537534) (lf 58829979639883) (lf 58829979639883)) (lf 7584194661) (lf 15436177510))) (node (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 1080980466855444564) (lf 102816082649251) (lf 102816082649251)) (lf 102762974726248130400518164) (lf 3383707)) (node (node (lf 954848893111279762) (lf 810742498980167724) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12148170899) (lf 8781623031379431981064) (lf 12148170899) (lf 12148170899)) (lf 6510321741) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 8634031088580233429044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 7969786155846221561878) (lf 860289795624386718) (lf 860289795624386718)) (lf 1108016365720846534) (lf 810731504870522904)) (node (node (lf 1466531) (lf 13691191372) (lf 1466531) (lf 1466531)) (lf 100344827939107644646129676) (lf 132507192090831) (lf 123153356161031)))) (node (node (node (node (lf 1335443) (lf 8412535036313332006936) (lf 1335443) (lf 1335443)) (node (lf 125356406571170) (lf 14630715482) (lf 125356406571170) (lf 125356406571170)) (lf 14027448523) (lf 132507124760752)) (node (node (lf 3288604689) (lf 8486457122796149047324) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1080989262948466788) (lf 7449485359) (lf 7449485359)) (lf 48934106603545) (lf 3195163)) (node (node (lf 1677910037) (lf 8043699245025388494892) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 7305631306099873546252) (lf 135802505322663) (lf 135802505322663)) (lf 53332690018337) (lf 3473755)) (node (node (lf 1302559) (lf 1053941276905127988) (lf 1302559) (lf 1302559)) (node (lf 5839118407) (lf 7231979448788838760480) (lf 5839118407) (lf 5839118407)) (lf 827433) (lf 1035920282332479528))) (node (node (node (lf 83572548509830) (lf 8043735262827291246616) (lf 83572548509830) (lf 83572548509830)) (node (lf 8486322024707295297670) (lf 8265096220299510841420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7584096337) (lf 958565)) (node (node (lf 1812127763) (lf 8264961092519480180776) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 7969669054559328321544) (lf 16040583343) (lf 16040583343)) (lf 15034163412) (lf 3260715)) (node (node (lf 88520954912905) (lf 1008900882584829996) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120606761) (lf 8781343814799604269076) (lf 8120606761) (lf 8120606761)) (lf 1859683) (lf 3506539)) (node (node (lf 12819095707) (lf 8633995060882726027318) (lf 12819095707) (lf 12819095707)) (node (lf 5973352517) (lf 7674728336952530599984) (lf 5973352517) (lf 5973352517)) (lf 131407411962027) (lf 12214951990))) (node (node (node (lf 112711552868493) (lf 8264898035527627112476) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768366002312) (lf 1008922871206690900) (lf 96768366002312) (lf 96768366002312)) (lf 6107619411) (lf 892989)) (node (node (lf 46732801187861) (lf 981877083784003624) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 7305766411889671651336) (lf 797232803100295312) (lf 797232803100295312)) (lf 122610245066907) (lf 3473723)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8781587009179482718228) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 3473789)) (node (node (lf 123705863938201) (lf 102262635151418) (lf 123705863938201) (lf 123705863938201)) (node (lf 120410416455883) (lf 7969930297422576746566) (lf 120410416455883) (lf 120410416455883)) (lf 7315693613) (lf 983047))) (node (node (node (lf 1433739) (lf 112160655638556) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 126451891093590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 119311307415701) (lf 3178765)) (node (node (lf 1237015) (lf 7822239236948668891180) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 6124985642184786214924) (lf 12550824099) (lf 12550824099)) (lf 6241755165) (lf 3391821)) (node (node (lf 18143888236557) (lf 1053941275965440052) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 7969849206241004863510) (lf 105015575691422) (lf 105015575691422)) (lf 1108016365720617126) (lf 10201686040)) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (lf 112713566560397) (lf 131407411994831) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 155659) (lf 702645112806801432) (lf 155659) (lf 155659)) (node (lf 15369314467) (lf 14630469718) (lf 15369314467) (lf 15369314467)) (lf 114362968211596) (lf 1080995317913600174)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 1026940569861783642) (lf 26941055131661) (lf 26941055131661)) (lf 52232775721031) (lf 3211535)) (node (node (lf 87421443301523) (lf 102266124582956) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074901) (lf 7305577262904345001996) (lf 4094074901) (lf 4094074901)) (lf 6376087639) (lf 3424597)) (node (node (lf 85837127663780156267462668) (lf 8634058110177997701172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 7674737329858134196246) (lf 1613893) (lf 1613893)) (lf 6913040425) (lf 1008889888475185176))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 126459138850916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972619) (lf 811059)) (node (node (lf 11879456909) (lf 1008892086491807772) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1071953476190060592) (lf 7449468967) (lf 7449468967)) (lf 5973401625) (lf 3522845)) (node (node (lf 2214797333) (lf 8265096202707324796972) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220161174) (lf 7969849200743446724620) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025179345) (lf 3440993)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (node (lf 15436669062) (lf 7305793449980110340134) (lf 15436669062) (lf 15436669062)) (lf 1925227) (lf 12080021515))) (node (node (node (lf 352267) (lf 83570937479192) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 8634058123372137234508) (lf 2751782921) (lf 2751782921)) (lf 123709085556881) (lf 974951)) (node (node (lf 10403111059) (lf 11274993704) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 7674566185375712411656) (lf 62125695672337) (lf 62125695672337)) (lf 123159866671256) (lf 3211569)) (node (node (lf 7969714099905612644488) (lf 1080958476622889004) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 8781370836397368541204) (lf 34638576050203) (lf 34638576050203)) (lf 7181459491) (lf 3359091)) (node (node (lf 8191210140627843104918) (lf 100063611895862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565257) (lf 8191327243009885143088) (lf 565257) (lf 565257)) (lf 130857655943338) (lf 1138774))) (node (node (node (lf 918828892453707914) (lf 98966515908636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90068884478223274941366282) (lf 981901275053113428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 119860996235410) (lf 210014640652350)) (node (node (lf 117108525670547) (lf 1008898683561574440) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 7969876220142187741192) (lf 1466419) (lf 1466419)) (lf 120410617757850) (lf 3350935)) (node (node (lf 102815008776339) (lf 8043699249423435006004) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074909) (lf 7010483406417541988374) (lf 4094074909) (lf 4094074909)) (lf 131407143526599) (lf 3408255)) (node (node (lf 1008894837821505680) (lf 116561923440716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1053955576194228362) (lf 8191327257303536304202) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7449960551) (lf 1008918476045942860)))) (node (node (node (node (lf 548899) (lf 756688308335345688) (lf 548899) (lf 548899)) (node (lf 12148121769) (lf 15704342614) (lf 12148121769) (lf 12148121769)) (lf 7449747535) (lf 7584211025)) (node (node (lf 1187857) (lf 10469965852) (lf 1187857) (lf 1187857)) (node (lf 11611234445) (lf 1026943868396666976) (lf 11611234445) (lf 11611234445)) (lf 103367511432038939215151174) (lf 3326223)) (node (node (lf 6715326495144419672198) (lf 119858310889516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8191020978444014092300) (lf 1499191) (lf 1499191)) (lf 123160269373646) (lf 3359063)) (node (node (lf 86322065875085) (lf 1008905280631341108) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 7969714100451206758426) (lf 55531042086981) (lf 55531042086981)) (lf 8121016361) (lf 810733703893778460))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 128658296356966) (lf 127005875314855) (lf 127005875314855)) (lf 16040845519) (lf 2023635)) (node (node (lf 14026940553) (lf 94569274638376) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 5903624711100845686792) (lf 12819243183) (lf 12819243183)) (lf 53332287332377) (lf 3162407)) (node (node (lf 5972959257) (lf 1008900880974135340) (lf 5972959257) (lf 5972959257)) (node (lf 3691421737) (lf 5903633724897170210836) (lf 3691421737) (lf 3691421737)) (lf 123710025113761) (lf 3424613)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 8191246172719034187814) (lf 4765294601) (lf 4765294601)) (lf 61030076604459) (lf 981883683873701940))) (node (node (node (lf 1400971) (lf 8855464059666025971736) (lf 1400971) (lf 1400971)) (node (lf 401449) (lf 1008918474770874444) (lf 401449) (lf 401449)) (lf 1008921229322190992) (lf 7986667575)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795094032) (lf 7231871349203642138632) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 52232909840411) (lf 3375413)) (node (node (lf 972865490711117960) (lf 837768494790950964) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276715) (lf 7231979442191768993812) (lf 105015911276715) (lf 105015911276715)) (lf 15772475619) (lf 3449251)) (node (node (lf 53328528777233) (lf 116560715481146) (lf 53328528777233) (lf 53328528777233)) (node (lf 729097) (lf 7674737351848366751806) (lf 729097) (lf 729097)) (lf 7315742821) (lf 15301959780))) (node (node (node (lf 81605370723245044590002182) (lf 8264952078723155656732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1035944470581657684) (lf 102815948431523) (lf 102815948431523)) (lf 102762974726248130400632852) (lf 1966304)) (node (node (lf 117110136316053) (lf 6715425585324827770924) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 7969930263337716285448) (lf 12282405043) (lf 12282405043)) (lf 6241869901) (lf 3260743)) (node (node (lf 6862900449933387776138) (lf 8265096207105371308084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 7969759134248457289750) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 135805726941351) (lf 3539327)) (node (node (lf 2886000675) (lf 125358016593996) (lf 2886000675) (lf 2886000675)) (lf 1679437) (lf 7449927727) (lf 1008926172627337306)))) (node (node (node (node (lf 1335431) (lf 8486313005409049673752) (lf 1335431) (lf 1335431)) (node (lf 98967590600866) (lf 126458467762266) (lf 98967590600866) (lf 98967590600866)) (lf 6375989319) (lf 16175194321)) (node (node (lf 2214731785) (lf 918820093944234012) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 8855473108646722584676) (lf 3288719403) (lf 3288719403)) (lf 53332287348821) (lf 3277079)) (node (node (lf 819742003734659206) (lf 128654404042796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 7305604284502109274124) (lf 34638307581975) (lf 34638307581975)) (lf 123160269275294) (lf 3359067)) (node (node (lf 87971467575436) (lf 8634112153373526245428) (lf 87971467575436) (lf 87971467575436)) (node (lf 15302557893) (lf 8191327230915257237530) (lf 15302557893) (lf 15302557893)) (lf 7584129065) (lf 11275395112))) (node (node (node (lf 79790579942186610048679940) (lf 10201530392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 15704457322) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6510223437) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 8043591156435308150824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 7231799291609604079624) (lf 16040452267) (lf 16040452267)) (lf 6510288921) (lf 3309863)) (node (node (lf 119307280507029) (lf 981879284820557868) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120623145) (lf 7305604288900155785236) (lf 8120623145) (lf 8120623145)) (lf 15101272225) (lf 3391851)) (node (node (lf 12819112095) (lf 12214796342) (lf 12819112095) (lf 12819112095)) (node (lf 729159) (lf 7969876238833885413418) (lf 729159) (lf 729159)) (lf 13355929156955920744490) (lf 98965107179572))) (node (node (node (lf 80999653353768227677749252) (lf 6715371533333206204444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 1053954471044661324) (lf 11342766217) (lf 11342766217)) (lf 1728595) (lf 991321)) (node (node (lf 29139004497941) (lf 918826691014000680) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 7305703361494888349704) (lf 132503030833321) (lf 132503030833321)) (lf 12765570287955624935450) (lf 3309881)) (node (node (lf 85231410240267290920763402) (lf 119858847760436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 8191246162823429537812) (lf 104466155454618) (lf 104466155454618)) (lf 13134604257418382426180) (lf 3391869)) (node (node (lf 88521357631641) (lf 12483231802) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291179273090748661770) (lf 7674737355146901635140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584194637) (lf 15704580202))) (node (node (node (lf 1433745) (lf 8264961085922410414108) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 119854821228630) (lf 129205167055019) (lf 129205167055019)) (lf 119311307530437) (lf 3178761)) (node (node (lf 954862087250813074) (lf 6863008545114027376684) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550856883) (lf 5534689831825006821388) (lf 12550856883) (lf 12550856883)) (lf 6510321693) (lf 3293515)) (node (node (lf 8043618172539877081226) (lf 954862085102796852) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192430) (lf 7231979443291280621590) (lf 105015844192430) (lf 105015844192430)) (lf 1108016365720846502) (lf 819738704393715736)) (node (node (lf 1859747) (lf 14227783764) (lf 1859747) (lf 1859747)) (lf 100344827939109294114897932) (lf 132507192090799) (lf 123153356161035)))) (node (node (node (node (lf 89070240874630) (lf 819738703118647320) (lf 89070240874630) (lf 89070240874630)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 14027448519) (lf 974947)) (node (node (lf 5436088337) (lf 954848890963263516) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1053968764695822438) (lf 3154468903) (lf 3154468903)) (lf 6510288983) (lf 3277083)) (node (node (lf 18143619768329) (lf 8265060173910305767468) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 7674566187574735667212) (lf 135802505322647) (lf 135802505322647)) (lf 53332689952801) (lf 3490139)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (node (lf 6912925767) (lf 7674701306558673305632) (lf 6912925767) (lf 6912925767)) (lf 991345) (lf 1080956277062172679))) (node (node (node (lf 92368641532038) (lf 8486457120597125791768) (lf 92368641532038) (lf 92368641532038)) (node (lf 1384489) (lf 8634031101774372962380) (lf 1384489) (lf 1384489)) (lf 6510223377) (lf 958549)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 8191029983444245594120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123159866671256) (lf 3309867)) (node (node (lf 119307817394325) (lf 8855464070661142249516) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120606745) (lf 7010483405318030360596) (lf 8120606745) (lf 8120606745)) (lf 6913040483) (lf 3285391)) (node (node (lf 14966579355) (lf 918834387595395126) (lf 14966579355) (lf 14966579355)) (node (lf 663621) (lf 7969876242132420296752) (lf 663621) (lf 663621)) (lf 131407411765419) (lf 981886982677020730))) (node (node (node (lf 112711552966797) (lf 756690507358601244) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 1026937269984608340) (lf 1400875) (lf 1400875)) (lf 5839151123) (lf 761917)) (node (node (lf 86321931657363) (lf 92367030501416) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961229026328744) (lf 7674701293364533772296) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 122610245001371) (lf 3522875)) (node (node (lf 120407194837147) (lf 128654940913716) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 8191327227616722354196) (lf 4094124085) (lf 4094124085)) (lf 7449927751) (lf 3506557)) (node (node (lf 123705863938193) (lf 1008908579166224442) (lf 123705863938193) (lf 123705863938193)) (node (lf 129206509478091) (lf 8191291226307494019142) (lf 129206509478091) (lf 129206509478091)) (lf 7315497005) (lf 1106040))) (node (node (node (lf 1695883) (lf 116558702215196) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 128650914381910) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 118761551708356) (lf 3244301)) (node (node (lf 84022336846697872777953286) (lf 8043600165833586163756) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 6272559594774731063308) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3457357)) (node (node (lf 15944730714125) (lf 98964100268084) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 8191210135125922136086) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076870067985174806694) (lf 954846692946640920)) (node (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (lf 114912724033677) (lf 131407411994799) (lf 8043483061248158040088))))))
set_option maxRecDepth 524288 in
private def p27180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a374c7590df91b563a686d48d0b1d4434246df8dd21b7a369c6e90da51a9e37486a68e531cac394471f8e561c7a38ac72b0e291c2e395870a8e031cac38046a58e561a9239dc7450e751bfe3a286fe8e631d1439846718eca19c239ac7650e691b9e37387428e431c843a046d78e421b5a356c73f0d5919863b086608eb71d7c33047578eae19823aac7550cc11d2e3ae86608e8f1d6c330462b8e9618aa338c7470c550046338801099f30d1c0d482a106dd339e0148ce6991f02f40138c8e998300c46604c47809e311a624c04f189130360198c0c87cb01441f240678096019a032c04b00c908de018823687cf01441f343eb80a20faa11ec031047908ee018823a847300c411c4283809e0a0a13dc04f04f509f6027827c84ff013c13f4c01809e3002140c04f0501043e017810e822b00bc08a4117805e045a031c04b00c5044e0178112822300bc0884bf7809a2fda0b8c04d02e105be026816e82eb01340ba43a780660e9a67bc0a30079335615e8cb299a3077433746c38e8a1b0a640c54b0b910b2e04e82ca8d670c4435943a5802a0e92370c6950dc11b9639086e48d670a9401481a919aa1acc64046b799a21ada645c31519151ace359874d0dc124b6282892c8df31b9c37c411b8176046c07f4cf5809a06fc676403f805a00fa679c0c1003d33c608480d08d531aa413444d1856e182a266c4d1099a300a345c0ab007901be345806e99df02d420f808c99db02d4675c421011933a60238caa8dd71a743754cc39986075266cc38519b13246648806e99cf0a7c6404ce5816a33923a9c6eb0deb1d4c37a4ce5809e0aac04643e980a20fa2649c2d9011904060378c9302010fb602883ec99c700c4156808c99c306a402280bd19bf0c5c6554cdd8b5a300a66dc44901191a3e347806e99b316bc1ed46858d0a01ba654c06f0d0a1d446544cd79906088a66ac34706dd325e08f809704860a64645c0250cf61c8435b8221001a0014645467b804a19ec34c8c969923324411246e38e7e1b8a35fc7210d7d1abe02786ae99a707cc14946f38dce1bca668c7210d41333e0f982168d0f1a1c0374ccd83e2085a33fc07505b919e633c867e84cb0d1c1324ccb89d6117428084d498f300c463c4cc9855e0dea663c04704c933163b386db8eb21b6a661c6950d551a0e35f87210d05018602580a705220182660c2ad046d31e61568c78997f1d9c38cc7590e3132f62f085768d1b1a3403747058eb21c1265dc1c1065132e632485050cd132de0de837e996b0bb41b6834a98fb029463e4cb388460232658c0a319391aee03a807b00c11aa603786a90d7532be0f78565044d32b63a686b28cf31d3433c4cab804e01bc649810499531b1416746d98eca1b62653c1b70a6b02cc29a81e8859b31fc1664c038c5619846018746994b1d8c3344ca38c7631d43b1c66118061d8a33ac6750ec619a264dc047005207bc64d82670d6232863a986ba992332443594c9f8052326a64ec04b00c11a26344806e8ddb1d343764c9b83de088a64cc385091a0e8264bc037000603fa64ac41d01191b36366806e8d2b1d3434a4c938d2a32463a686888d9b1a2c61880fe8ce719cc3664c7d8096064403046918ea21a4233bc03700de31f433b469f8e7e1a7a647c1a701fd00f6016803c807700b401d469d8ea61a72357c1f305051aa63a9868683a300a4120822103a21abc3a886a8991b07440378c7d0d5105ce02681728d2f1a5c39f86b4991703fc01b8c898d221d4433b4c2580a23092643c6730d6d32163b387378eb21cda641c6b700de19cc3464c8183de088263fc06f0d8a31f63a8868498f700c415c8c7983e208da020c02d008131de281852086f310cc2004177809a05da1bbc379010e0dda615cc2b0db107f60fd81fd0c7131d6322866898e7076c0cd4c7181d631b2637c64d073e123a636c2ef061931ae0e2837b18d3022c28b4c679852007a632c64b0cd1318e0758c6185e20c3262fc5210e0a1d643924c5d83b603b40ca4c5b81da1202615c7650d9d1b463308c2b0da1316617880ef06191d263a4862a8e0f1d3c3834c57819a18e262ac7030e2f1d9438b4c53891e3146381870f8eca1c3a627c35706b20bf413e4c4d8e9e1b42625c05b03be065a624c2b504f5311e159827c88ab0f84200444d889a01e422a4c458c7e126422c846c988707d4620c1f306b530fe1ab835b009e07cc15a827c987b00b4056825b007530ee028842507d930e605f80f2986f30dc57783b315d530de1e483b715d130d616686af0ea21b121d1c033074530ce01680ab027a00f2377c6ef18631cfc34b4c2f80fe021400f4c2d8cc21cbc615c74f0eb530a60fa81f70c71309e01984250745309621383ec984710bc0464c21818a119a60fc0ab005a050c01e4c1d817e03d20f5c0730102079a0f2c1eb00ea079260dc08703cd306601680ad04b600fa607c051181d305e20f851380660e92287c5130112143a60ac02d015e00fa609c4210a29304601680af0079303e1fc841d07c9303620f83a29817083400f4c0989de0f4c2e88c0789a63016330871718071d943aa4c0183f209ea5ffc6610d861d143ae4bfd89de0f4c26c4bfb89d613525fcc7650ec52fde067817097eb118c00f4bf389d614045f8c45d09a5282625284b514112fbe508849f14492fb621c843d149d) (q (ReplayFast.packedGroup 6 0xa7c11341598056159402485af03de05643ab82230aae1ae416386e70be1056616181590d8232843738687059217c2161c2c5058638142f847ad832e066c06081768f271d2c39d85b08eff1cec38e47718ee21dfc06e87748f1f1eb43c780db0f251eb606c80d70f5938ae0db8dc29c5316c4642866488d3189423482669b4b13cc6d24e2786d23882712c7010e65388e2a5826d0b8938862ef80551c3f1d2c37f83f69c3b0f7c2014533880e14cc23f4e1b89d6140c2694e1980be0a4a70bc4bb1b15344e028804f1a25382e279863f1c153856028804d09c9384e28385050fdd3846160828a9c1f37142914e0d8c561c2c2364e0b85da0db458d4e09872e1012703c0d303313816390868c9c07198435381869c03098c2d94dff87a6134a6fec45b08dd37d6028804d1be937ee22c849d08dd37e61e985b69bef1b4c3864df588c2139a36ec73b0db937ce39d85b28f7b0db43de4de79a9a16ca5c5c7630ccd2c6e1b08200962b2c6c58a4b3f80f6006408b4b1b9bce2cfc0bf8b1a962b2c545c54df188a6100a5c8c50309a92c9e5c88ba102fa2c9a6f7c04b009a07740cb4ded8f7a0ccc3d44deb809601340cb4de9809601340cc4d8d8e5e1da26a9cd530e8d2cd66c6846c962b2cd40c08b149bcf05ec0be8b02964305fc59047bf8a061efa6f2c2b303f208e2644cc8901fd378e15681f104aa08e26f0c61f0c4a123a6efc5d30bce1bf43b38dd28403174c13187550db20d220ffc1ff040218e25f9cbf30942140438c87250a45377602382970d191d4e208838507421d4c1ed4ddb8a56145a6ecc415070a15941d04dd7817a04026eac1bd06a605ba6e9c6470ccd3746155828d1b9f07cc13d4dcd815600ea6e5c54104cd37266e1808d009a0d6a6e3ccbf09a9331e05980a516151a0e14380430d06331a33cc67900853716394875a9b87013c15a808c9b8302ec05e8af89b7f03340bb4101804e04026dec6510c7136ee02e82929b7306ec06381169b6f10942894db586a63122172c36b04be0d5216fc2e500ee0b7a6d9c2f706a9142628485e90cc936c602f819a9b5f2fe43324b6d86262db26d6c459092e11ba6d2c4591b4936ae32f84970a0a32e46d4c5231b4f1ca43b64da5892e32e42378da38e0e1da26d0c0eb0619367e060816e9b3b178c3334d9b8c66156a6ccc73b1ad5365e15a837c9b2b118423f4d939b1a11d237dc6fb07e9364605480649b1f0ff41c94d8d8e161d6a6c5c461090136260b28d8785e20d6a6b5c5cd1ad5361623084829b07017c0b281989b0317843324d7f8dd21c926bec5d30b6b1d5439a85b49af71d2c6bcc73b0b6d35de3198d758726156a6b9c207003d35c60b28d6f87c2139a6b6c27306b535ae2f185b49ad3152c2e14d6787c213826b2c6a50eb5358e00f8d618a9a156a37dc7350df5357e38285051abb1c942904d5b82ca138a6acc50309ad355e22d8d558e36354e383846e9aa30ad41bd4d4f8a9a007a6a6c7350ea9352e21985209a9312b4237846d01a60e1c0cd8407039210cc2924d4788c21382649c2d319251bc627686f083b3077c0ec808c9a8b09cc2e24d438eaa0bac36c834c9a8309cc1aa4cb78dfe1c725c9c2f106a92d960f9827c96c715042db46f188b61362377c2b506a632da376c0290de21bb464386890d23002411141b18362069c34841b183622d8c0d78b92836306b40d481b116c914be059852e8d2306ac0d48b7e8cfb06e40598cea8237009c24684130dde0412049c023004e024c6a0811b0d2219f26a0c181008534fe14d836e9a7b153c2e14d3b8d1a1b941b74d398376031c0b74bf789ba2fda69bc31301fd34d60b78173019e13822b6c553003d159e2b3856d0c7134ce18b8cf88d53011c15083470d5134c60db837a9a5f1cbc38d84d28da31b441844d2d805e07040464d2b8a96156a694c4eb0e8d349e15882dc9a4b08fc01f4d238622339a690c53f04cd347e16e8d1d8116113a297c52f03cd346e1bd8d1986fa0bdc1ad4d17855e07146764c23838a308a68ac6090c0e344e2a785c89a2317d40464cd5838200bc66a4d0f89f21982611c2bd184534362158512991f0c5464786970449342e21085169a1310ac1d14d0785d60d22682cc29043130d614c85610c2230d41114d03891a0412680c205003d33fe621821699fb19cc1674cfb8b92152c2a9821c99df0d141bf4ce19852087266cc42d0a25184e30982ce99af070405f810e995f0af41bd4c9b985a099a64cc01d01920c3410e4c978e2a18aa648c0a3007d2fbe05483ff00c91d9601b8c89191d1d8615e837c8ebf1d6c3aec7290a411d3e1a185890e9d1d66059844e86570fc4380875a86470c8c318832a83a302740e847578052335a3a8c0291921099602382648e9f0a6c167474d809233623a4c2a519c11d160158cae8827104c64c474394122fba08dc1a102351d060198cee8e7f068464b4557853e326a01bc025006d099e31e855682af01140ab4221805208820acc04704cd015e02281588087010c02b43d780920f5a1d0c02b0741089e0148226844700a4111422580520892082c0270209040e013810281ff009c07f43d980920f62184c641061111c631f847088eb18fc23a44738c7e11ca237c63f08dd09a6023826887b701241ed446d8c7e11b2397c74f0e911c4e3a787128e571d3c39746fd8eb2) (ReplayFast.packedGroup 6 0x34e474e80511baa3a7c51c8333064626d23dbce9f146e0ccc19189b28f630f4412f87b112bd1ed602887b51d1e36623dac7b504de05b4336805107a2007c320825f0fae266c3ed47b584de05b433680510f6a3a3c00f47b584de05b412f805107a2007c3d987b70f6a18ec4cd494d8c823ad23f9c073003d1fc631d863f12ed1ec64a9863f129904961ee8051024a1ec469c8e9d1d3e37544ac8a2506660c8c4d647b180a21f2c6cc432d865a0d361b38884865b287c3208e92824b1fcc75f8d391d3a3a6c1a6832d07f23a0c2ad82110a9200fc25e8147024a1ff4420858d107d0cb61a68ebf1d3601441ee8e9d1baa3a7c3f987b11a720fe4741855b0956084431a862d0a9200fc1968db7097a1ff40a387f101ba2d54414c829073e20c23d8c34d1d7e3a6c74e8d390f621fca4a6c9610b9a3a223d8c3f91d06156c25582110a9200fc25e87fd029620642c68816869b3afc74d805107ba3a746ea87f307f2054412f83d108a6185c1a6894d16321ec21a6c3d10c7e3a847488b4f1d263a8c06e89d305d60d346158308969f18fc7518b4f071a28a25a7c0dd169e2d4c3318b509d7f01446cc8e9b00e600bc0168e83097a051c71e877a9d3300bc0168e3d0eeb05143ba4d9984de05b400f4a6b9d323ab4749874b1b3229aa75ec5cd15393aee19e88589d73233419e8a2c9d6f28dc19e88d09d6b3a4c4cd8a2a9d670d9c44547ed895a125c3f64eb1871a372a3f9c7f30cde3ac46e8861c9d630adc357499b8b9a266a757c1cd105d3a5e15b861c8fe701440b6826f1d2e09bc0b680511d36007c0398e83005e00b425587718fe61dc2756c95306ce21fa4b8c97112ea2d6e31e8e928ee300bc01681470ee22d6a755c0dd16b53a3e3d283670f211ec632089fd14021ec44e74d439d523a3c6a14ea9945a3a9e19989ae9d1f173c7474ea5807e0512751ce91110e21ec3d8888a9d43256c2cc89629a87350c4eb8333133d3a7e0fc82b305053a7603b8075050600740b74e9b818203e23fcc3230ca504960928841094220ea3f9c14509811fc63fc8333100d1ec62e78d428f2b1fc43f987b10f2a1fa42e78e029bab0ad46ea81bd002a023274cc5cd0b9e29aa4a6c97110d625344ba863d0b9e15041b18d7a9d2f1f1400f4e938b9e3a4a5adcb4516b6147c5af4e9586be350a749c5411af53a461af836710f5380e31f836701ba380a747ca371d1b0ccc4d94e8b9546175454d4e8990ce252c4b0836313353a1e4af85cf12b53a16256849712fd266e6a68d6a9323266c4c885cd1325266e2ea85cf13353a0e0d981e6808710540214159852e0562002c29b0009389e27e8e268d5306a43544c99817e3262645c2471915184e0508612823706bc08d4c35848a30d2558c5cf156139261dd8e488d8306ac3604ddb8372376a69bc1ad1a6d35662758d588e9b10443a6474585461d12209c02b08253a0612b8ccc8c0306fc3004e51837e3942163c1b5058d372e2e78dca9b5b13cc6d6452f837214ba132c1bf04c92fde0df8bf698030acc6004e799cf2019273fc16509c939f60b28e7b89c618dc1ad4e7980f20f9a73bc42f056e023273ac1651cbd39ce38b84d89ce30bdc1924dfb81b637ea737c6490cc939b600e821a847707c411d4c798c6e0ca25c7c2f106ad2c8612a8c78858707bc1614b19939e0d8c43f4ab1871e372a556c36706d223d241ecb1916422e3a3fec129157a0474558412b907a13c43fe4125825204940958aac9cd702d4058853a953316542c5859f153130de32885490ae92e365c68c369cd3096c05682e29ccf0d6c1468c3e971b0eec5c6409181ba3692010c02101210996067826482071a5c0814e658146018a731c0bf026a03d2730c1f30431397e23084e29cbb06fc6cf4e5b8c7239662a8801e988f0d6c1bf467983f2311a301c2a506221d42048c0910cf200da300c42709be1452254c6010116180a251c49d094612a45344e57831a018a72ac4ed08b611b26e2cdc50a49394e29384c90a21394626f81709c9f068404e8100963306040bd8b189c9b021403983ff089e19b42284ac78ab618cc2414ac595862b1c1d48ac4963b00cc0168b1d15c60efc5744abb87522aea58ec3b31639392e18b873e9c930f1c1e78bd89c8f07bc3ab4c9f853e327a6fec4ed1bf92e361e683cf17b92c761d68ae48afb1bd435845798afa18b42bc4b17962e2e340bf8b1c962f06040bd8b169c8b18a4311848e9c8719143324e4187c2170a71fc05f080d375e0d38dd69c7b0204039811903d22cbe017802d165d38ee2758ca48fd7116423647878f0e129c25b87ea8f0f1e1c24f87809c73020428b4ab3824a2aca597c129165e049c71bc12115592cbe0178129005a2abe559811d155d04a6096812902462cba71ac2270d2e04126d7c5cf18051e3e6d787228ee31e3c3b8478b8f160e7c3c04e338ef61e5c19d87a49c6300cc0188e2f8a9215ea64bc64d192e31ba716c45918de148438787229a7f068c69f4e0585321d5a645c1231915323606680c303291bde17b83568d7f04ec0884683811201e409c81e88d0301e403b860a89bb068c646426589ba05da021c3d70be21c8437b4005868e0a1c00281570006003434140058d421a7c35f868104ca001402146c1899e015a341c2970d05155e0d380bd02090b2601381af0d190b1e09981108587))) (q (q (ReplayFast.packedGroup 6 0x3bd41aa8c931b760a4c15e83fb0c393bd617e87a5003d1e4e2a085cf0f2536ee6498dbb01191ede1fc841d08fe11841f647b18f6e1ec4779c7b70b6a3a24137805f1de23bac0288bf5090603b429984c49de30144777cbf509023bb6073801e9dd7014423e801f02c206622dac26f00a21edc7448bf50b6a0e44775828f0a652f8e2f38be29dd71edc2da8eaf84de01447448bf50722120c23f84c5129b038c00f45b584be0f446cc894d0cda16d2748c50709a5253613780510f6e3a245fa894c9b4b19242838ca497e70fb420e8406929b1edc135826f129a097c6cc8bf31d12369417f83ed06ae02241be84c51bab038c6784da584de33ce028801e97e73a2402883d108fe12041c3801f01c62fcc5b187390e56372a5f9c95b143e2fcc5a7ceaf110d28d6044837c929b09bc3db8e8900a22fd43db826f1d123754679894d0722120c060817101e601d404484bb08a636924a6cdd504be0f4451a85b58b6a25345a783670b3e22324a6c9610b3e258a2dac94d0b6933ce0288cf3090128d66ea8a290b2a28d26eac7b704de3a2412f8dd51d223a841b3888f1dd316644434eb39d66257a773c1b303ce3a7603c83ec9d2319b474480511b3233cc1e88b5b02a2120424a8a1f145a282c50a86451ab2140c22e871b0e321c4c392848f076614826eac26f00a20e4467984829b3328a42cc8a3693233b640b847b780a211842718d990f6e26422dac5b516b618ec4ca4d438c7618f44ca499188c2138c6cc8d3900a20f7474e8dd51d3e054412f89910182120c1c88ea11d2219041918d429323118427189911b3301441a98d99006200bc1918ee18f4a3b7e3ef83330f713b6604483ec9dab0ad4768c1bd06f53b3e38c8d5c86070d7c4eb4125824a0c0c3d84ecb867a23226b5cecb12ad20ae51b8ed514310c0e18181251d1209bc7688ed91dc220ac3378edf067e209a419c333134d20ae77088331da209bc744825f07a219bc76f882b1d9e35ac19f883490570cfc4154ee5866626aa771cb6314293b86502883304be0f4450e8ecf1ad628e2419ca011da228dc137805f1d120f4450c8a1b14460cfc4198edf80a207746d880df003d3b7623a846908d93b660928ed906053b6e3368a1e96c7173c5b14ed388b6140c751871b0e321c1c39284ab1da53b661378a709daf11645034ed59436288a769c52308de07240698db09da309bc12f8a7112be255c4a983d11d9e35ac4b04ecf88b6017c1e887390e7a1c1c38f86f102a206640698473070e360a766c1d701193b2e50d89589d8f08bc2bc4a7180be19b45388e89810a0fb26c1ce3f1a9310741f64a7180a20fb400f8079011205840cc819701be07a2535c66d1315286e22d8ea30e361c6438387251a91264e38f876d0cc922a621483ec8607049418187b183e60a0c2dcc08b07d90c0e092825f07a2360c18187b11d5a264c4cd85b906ce3acc4418d6b08b61ce42588ec48cb3116c2568ea31d8a1c6a2dcc99b0cb2257c6b587390e0e255c22d85b912ba152425888a8933725c44b149939d1225823d8cd8304be0f4453586410f62264c4cd8a009327190412f83d1132629c23d8ca6b04d6360c092830304be1ec42cf8ec718760f4451a8a1b066630dc4da4a1b8c82286c2dc8a309d930efc2904eb588de18a418447b18c82097c1e88a39133628da2dcc6470bce16e475a873b06d61ec275ac45b0a86191c2dc87390e7a1cbc38f82e71aca1bc2535c3d104be360c3f8895f13362582454c46d070e156a3dac1bb018e05c2181cd83024a097c1e888a91d961ed43208b4f14d61904764899b11060c0c4434b4f8c822d3c4b8c367111d1ed62e687f112e235ac2f187390e761dac4b186450cce0dac4ad89570f6a150422d81511d693b2e4b0888d1d930d9c4a648a9946a257c5008eb31152164c51448a98c823a2c54d8a8b1152116c06e87470e0e0e342394ec78852181a181cd6b0c8a150422d873906061cba762c707060e11ba761cebf15153556751845b095a3552760c36b1acb05441ab41899aca06226abc4ab1aae3a8a75fcc051d453ad639782e706ad2f8e2838be29d570dcc1934e8986ce22325f1c39f17c52d765a38b610a3e2d7252dc5030a0a296a6c1ce891b053a8e22d8e1a9d1f11b424783a90a413a262148443051a18726d5ce1b18aa11b26d2c28f080d360e09283ec97e719046c18e9306ce220c4478bf31101360e50a8a2d17e6282a416c145098a1d0c3fe88270ff63aac4164d798e2e1c8a4b8cead12e11ed64ab895b0de215046bc871c824b1ed40924c2b917e0cdc4cf4b51895a11d2501c01701060a0a3dac3dd00a20b1c3db82c700be066427180c50f691fce04381e88f6f058c3da42c780be09ac0b2826f1b06065c27180c5058e18bc31b87f306ae38ac0db80310f6d264e4cd8a02824b04944c984e308ca26422dcc5430bce16e24c8c0510f6b07cc5a845a98b5219922dac9911d261ed42da4b55870e10cc2034b53874615fa5a8c2830106007a4c9c4e308ca18dc317899306ad2d3e749899b1539264e137826b13252cbe4478b19866621d24c9c3dd00a21fcc696801f006202043dbc32906f91ed62f189928f631dac333477581f2007c0168b2f0ee9060e4ac886712aa36940c18daa824b0f7412f805107a2049433687b51a723a746ea87b10c823a443db899b07ba) (ReplayFast.packedGroup 6 0xcb46aa8ee2926724cc6aa89389a33060c1f54a6b867a23324c1c9630b32260a4c2c1711a31260e27d81790c7e060c61d83d107d607ac7738a6b0eaa1c5c39a898307da110c2148f110cda3c1c4c28ea3131929ae2e988f09307260c7518a6a9a3334641ac4e878bc218726b9c5050cc9220627c8e8690ef13cc43b41839102060c0288efb140a254c3e2833d1ae62312440c18311013cbe19989c2910328143f6c59913f9060e3368f2f03063ca43f6863f110a222c43184f30ba60d94255875b11023a3e39487150e16192422c85051d1d3cbe3f6818310ce3ca60b284e31d6b18dc61f47ed8cda1fb2507c2f7121b194419447ed8fda28940c187ed155a243406e84fb141e18fc51b85d309563ad2507c183123124364b187ed830613ec3f6836701ba24345078a231e4f174c2588f28941f12b479485d3097a309c7938a0e9e5318fc75a490d922212b425e8c27121a3c9e2828dad17c21c141d98d5c8fdb3bec3f680510f4a16946b988b49e3f18d42ad47ed8cda1fb259ac63f166937ee31f8dfb0eb51fb67938f1f030628dc516863f07a21fb473e825f144a24644b184f306ca3a4a3f6ca2d0b9e18fc439886506ca2214279874b0e621fb46e54f279e3e060c7508f290cda28a4445816509c618dc48b8a0f14460d5c1b285dd1e4d3ca63368ea11e3e060c2cc8f289e5b0d944314f2b89e62212794c88702ca138c31b8913143e282c1ab83650ba63c9e279850506d6328a792c0a70c393c7e0c18ea11e3e28dc51480dd06ce13ec31f866d1446245c25685dd1d6b1d1c62687071d6937ee3858dfa9e3f3a8478f8a2d06ce18fc27d85cf1e471d1c758c72b1d613c860a8836b06b93c7e0c18ea10cda03741b384fb0c7e3c7c786c5cf0e8e31343838f0c9e3f03741b384fb0c7e244c50f85d30e8e1c1c6d68a0a9e3b0dac1aa4f1b85b60b540464e718cf239c24dcc333137123f619988fc9e333c1c4444e878ba23a1a78bc92514aa3c562e98f138e961cec7834f118af2187461b8b209e1f0ccc47d4a79893612b453c4f0d861218a432b846e9e1712b44884e119c221872783c5430bce16c2479c5d30ba223ca773c36911e13a1e31f8e869d5b0d9448549ef85d20c22449c6511ce11fa65ff8288858f01543ad870107e9060e0c182c71cf6059433687e910ff21fc4fd47e989e613ec4f742c79d5a0f740c18051058e224c3f4887f89ee21fa3f4c8930cda09bc77d80510fd2007a449c18309f613cc756805107ba0b1c4f7489191263b9c44884f511353b9e27b84fd1479224e27c84f309f6224a756cee703063ab44f384fd10fd3ab627c84fb10f92d1e783837c90672814416c83312a5060e0c18a01105a3b9c0c18b471d5a254c502864113ce17443aa8bf90cda27ec19989a705ee0d541b58cb913ed27be3368884830719b40c148958ba2173c4f74183830622544ac8a2504223c2619e88ca8307146c44a818304223ade75b895e830720b4773851b112a08440c1888f1d76219a783c07705a63c16031829283072d1c44a863f105a3b9c0c189f512c6174406e83670eb61c2c781cdad1421060e108863f030603741b38eff0ba21d6c19e870b1b5a231a0c1c211116a060c5a8c3371291060e4a885d10305292e2f3895c912b20b4773889514462214525863f12b2287c78189ec949717442e78a4a912b20b47738895146e3acc445863f12be28a44f980dd0bb60e3c3ad870b16a122564168ee7112a223c4f4863f145a27d44b18f0386ce3a1e3a58e258e622ac24f4c5d10b9e294a44acb47105a3b9c1e88e8713d22254443887d071e166c7128858912b17442e7889493d318fc06e836713d23c0c2e8875b1d4e1c2c1c78b5093d30d9c06e84ad0c7e0bdc1aa836b0122282c4f485cf071e364a743c3d112b63a1c4a8838f0306252419b88b51c4b0b5c1498053156238941fa418385ee0d541b58955030614146514f0386662692780c33711692d1e4168f00967b2cf45a3817d16213c061378efb1db13bfe19e88c29dfb15246ba4efb88ca05b42714ef9883a0f9a77bc5051c1d3bd621283e69dcf05942718e7b08ca09bc76ccc2f07cd20b60928e7d03d51fb61c6888683d707ac76c8ef71dea1fb409281eb0cda1dc441682f705fe0df408b80f900ee0b4c0f38ef9052520b6336877106b605c47738e9b018e3bec1498c1910593bee3368ef9842232444164ef792a63bd409287711dee0d6c17b876106fa0b4c30e4ef79dea0dac33681eb07a205444ab895512b21bc465f8cb89deb04940f58e8900a23ae61aa8e0385fa0bfc00f4d1982e234623f6c7ed03d63b62597c2f706e60d523f6c12503d61fb41ac835b05ee16e41be47ed83d605c41f68443085200743f6861c8f2b0d541fdc1bd02e107ae09280511cf605b41fd866d0eea1f2c3e2877100a239ec0b687751d3619b40f547758416007a1fdc1251cf605ac0b683dd07f61f140288ef487f7049473d866d02a21dd474d8b2f00a60fec0f58794965f005c14987ed85ae086a0f5c7ed03d51dc61fd861b052507ae0f5802f005a1dc23bac051024a0f7473d816b0cda1dd40b68151192636ec00f8293040607d4029835506e23adc5978e030b9e3ae277acc931b76007c14981f507f60d5415e861c8eeb049473d816d00a23bd400b802f03d61dd277ac12500a20f7473d816d02d6)) (q (ReplayFast.packedGroup 6 0x1184271816b1cea01441e887b10ee2258c3208a2d111e1f7c1b388b696a3049477d8e7500a22d445ac8b6109ee2d725b0c66d0f96007c1018f0896b319b443384f712b12d461a683dd024a1184271816b1df639d402887b116a22d645aec791003e080c75d4b598ee20d9c5ac863b00a20f443c985e10bce187416c8c9319c600cc2bc87d096b301443e6801f040629aa5a8c3dd00a21e9400f8dbb05fa080c1aa88b506e22d4245bcc931d0e1e4a1a6c1250cda118477d8e7507a23a84320834d13d2225c516888f06ce1d1c3c98c4d0e56179c5198dcb16320e1c4db848305d222da44bcb59112e13d44534b5989fa13dc5274b479e0e2a4258cc2f708c2194431c83e70aa230ba1a6cea1024a19b473a834d112a049473a8ea708c2138c0b58b1907a2190477a83670f262d6c2f085e704be2d1c1aa86310c6a15d41964b3d883a286e214861c869b19b473a834d112b166c4f684fd1109166e27a84f710f90d361e88e7505ee19043368efb08c2014450d859b0f960d343c985e7113628822cdce751df6286c17b846100a2166c3c88583113622222cdce751df6286c44a82f70c823bd41e883670eaa1e4c5ad8bf90bc2179c12f835506d632e42cd8a0d0af208bc4634a1b912a0bdc320846100a20f443e6888706ce1d5439a8f071136289a4b4c59912b521a6434896909fa21ba434c4f509ee21a244dc6511cb5060e281871b0ed235647608c74824b04940c18a009133179c7838c851ba507ae0f584eb09e2226a0f5ca6309ee22620c1c12503060f4450d866d13f227ec2758503167a35240f58b33121627fc2e98a18967b30ec1e883e913ce107421485d11e2228644ff4b33987622a47884a1b8cda286a53bc37d06a9286e0928a1b03060f4453b85cf0a8227e450289fb0a0628644ff8b3d0bc22cca59ec5b1190a390a599c125030630ec199833d134e3b1c4624a8380a2022c044801f06fa0bfc1aa4a77824a27f250dc12512a528667838c85125d26662ee86fc932f116c22c8a7691473b9c433482b86ce3cb232cc4fb11450cb619989b0824b19b4092832d030620ac61d865907d60fb422184291332222c50c8997146e288c322845b0c7e0f447518d5514361c6c18283fd0e5e14f42ad49979e22265a32cc3d1133228a450c895f14461964525c5dd122d196631f8659128a0d94761482b830604944cc882b07d5266627684f3150520ae0c183d1024a0cb4445805f105522de0698308914713b427988a2824b19b40c18125116e30ec1f6842907d6110c7888999133b13b42798a1293330f444cc8a1d133a28924ccc3d1133218fc525891106ca174c558c74b0e763c1c5104a7182a2097c1ad4a4b8c7e16a44c1c90f06ca174c3a5873b130529161b58db29333255c4ac8ea30a06291438f89990eda24ba522cea30a061c7c3b68a4b1c8522de45b8124933b3a8c281871f0eda28cc497c5e70c8e199245bc32d0306267449784ed131622dc451492f830624ba4cec18309e624ba4c1cf07142d24be0f583ea91ff116c59a41eb83d6060c45bc20b14e1224e19989008f470ccc47f45a988b613b4322863f1d46140c6aa86590e3e0c143b685a90c551426117889284c30dac4ce872e824b0494196863f03060f44130850909da1e8c48c8a2506ca24ba3d1c45b09da18fc32287a30b9e150432c891106ca3b8c1828c028cb313b431f8ea30cb230123d1c4ed0c7e287c4898ea30cb2174c60245098c7e243c50e8a13142a0d942e9864509e6150477187470e560c142348c0284c329144ab88f112b6258c3d387a312b219147518503095a355438e871f0e321cec3b6872516c6142463a85230a420984093809f09b904960c188b713060494512818307a228b450e8ea313133ac438d41258306262409284ed142504964c481eb024a386416b8f08933b0b9c1aa498983060f4427981eb024a017c70c8a1b05ae3b2a4c1c3d107d210742148983144a28b450e8ea30e361cac55889f49307262c4c18a1308b6287c4ce89ec930718fc4c186591d461c7c44a875a930728542cd861d05ae232245bc18307a222dc52281eb13062624769898e948b13b427989809307060c1e881eb00be35aa45bc3e9083a10a44c588b7132a25ac4c4898f08b63a144c1498b89da13e42798a44916f22dc4c589691302116c4cec4b1130522de256895b116e116c4c18950916f166c30e82d7116d260e1c7846d1c4a1c22196c183065a260a4cbc99d0b1a265a4c1c4fb07a219b44af80dd13062a2c6ab8a929307288c06e84fb1aaa2862196c4fb02f234640f5898306ce18fc0c18c3b07a20cb459983ed088610a4788866d1232174c3aa87170e6a3c1c5488ea315112cce19684fb02f234640f58983030619b41e8836701ba13ec31f8b330b9e3a4c3a3875504be313438b830905ce0d6c0a886f114392cce31f8a8f12822a1c497c5d31d7d0cb60c188a9030630ec27d898301ba0d9c68c817903d63b8c19683ed011601e404484431e2219b4793817903ce037461d89150bce2cf413e898505fe0d6c06080c716b22d845998b5d091a24ba59ec179003a03e464e817116793b8e31f8f0c865b0f44196493985ee0d6c59781709267174c489432d86ce037427d863f0cda3a9c17b89330ba61d5438b832d04be0d6c0a886f114290cb627d863f06ce1d5439a80dd02f2) (ReplayFast.packedGroup 6 0x38fc708826f1b6631da2dcc1251b06017c74483d1150e2a3c43e85031de61dc471f8e1105fa30a462183550c8605441b58669197e356226dc261024a19040c181871d1201441e88eaf1022115c31b83ed011602245fa85b914e20df4627835502a2097c5b1873d0e3e28744c684da94e3173c1f684290c6e18bc22b8c3b07a215fc599836b1d4238945388b5a966739c41aa45b9830e0fb421484430c6e115c0c185b9166628b22dcc18703063ac461d83d10b720d541ad836b02a238942e9893712862f8c4984e258eaa39cc7124eb187a2196c43e8b330b7231de78e8ea090233abc32083d118ee28b42e785411d621d1c3aa8717143a20445124eb1943a13ac5124c779a922a0c17e8c769d5f0d9448c4ea19c4a13ac44c8a909c4b22645444db38ca2154431c4c77872216e42418407031e0d6a43eca8709d62a3a130c1250306061c1e8896904c2173c43e8ef312e225a432087550e2e287451285031c363564310815116c2329243ec96907a220ac5ad825f07f625a441586410b9e1d1c39586fd0e4a30144b4847f143a289443e8495086631da4c2c0a7193909860c3818312d204941308ef307f628b44c2848312723a24535c20b14d52636283850314f526161c88db292d3229454284f1114d229627584f7114921b6757812484c304940c18187116e28b20c1c18707d6049413081870cda30ec1e8886d003a0bf41f6808b0112110c214896904de26146c18e3f070e07c42bc895712b6160c6e5898d0e56060a4b4c18710da0fb4214808901160bf409282611d1230ec0288e250b0625a44ae4e2592b60e446b049699c4a19e42bc457f8c6618bc2bf486d824a061c3368e8900a225a45fa886d00be3bc47088ca290db04940c3896904c219b44368ef30b32256c0288e8917ea0e442418a6b12730bdc49c80c106b525a609281871d1201444b48bf51d123a841fe8e109d433a240288e939dda120a72dc18f090535ee1ad8357056a09f2651c48301da1312541ce890b72328c1f682f71505328e2dc83ed06b605846174a6b95060fb24b4c12504c2061c45b896890db21b443784f1130121b627584f710d92916199833f103509860c3826107d5264621b8520930722144f684ef1425221627584f513d509862cc826087f718dc231899107f60d6a408ce1b0b6b18a41a642618cda04942da818704c222144088ef31b06386416b8a6a902318ec1e88811142a287c48989330a060d943aa8ca30e2e0dac6ac8e1b02a218946bd8358902318ec1e88d49166616e44c18333067e396c281881106ca174c522481187222044742c0ed158d291650c8ca3148a26c272dc911144226b41b28a451bbd22160928887116e084475d4261824a09844418d83142a13ac50f4883910613ac4424d838722360a130c26109d628546a48b330997163450b42618cb618ec1e88a1f1426352459985b90c8a28842a18f071432226439c84cb04c116e62dc8b649c4b15446dd83550c5e0df42bfc2330afd38467758ef09b77007417e8e5b06aa19441be4d7b84be35ea2dac5990b692d861b5835896a30e1c13349918c6e118c4c8835c8b6b061c1f58179024a2d443368b590b6a2d846d9833f1d4e20bc49c846301c6120a6d9c3fd07da0a4c045808905ae39b44c24d558c6a0d525b0c1791d1201441c8821104162fd42418333067a0cfc45c880901c624e25acc4f109ee284a5a8c12502f219b45a88c3b07a222dc499863b06ce1d2c39d8f070dfa1d9c5ac8e43143e140c50a4b598bc2289c19e8ea71d8e23325a8c12502f213c450a88b78722352443ec40707da01e464e47b18e8e0d36626872b06122d441334187824a3bec73a834d030e21f43d889631aaa190477a83d110560f9c20e84291e223c5c2e88f13146521f60c38963024a061c1a68efb00a221f43ef877490fb21f41e883911cea20ac32086a512323c54519487d9cea2d623c8c8b71449061e1a681251df639d4028818710fa0e443368b6109ee1e446b14b6187221f2c6b1487d824a39d43368894830f0d34092818710fa36cc5b08e751b6620ac1c886a508c23bec31d87550e6a01441e88f070fa2156c3168c669b670e44352858d12b921f61a68125030e0e4435285d310fa2d846b5c58d12292d8677d805104221dd419e879690fb3bec02887a50eea23c2352c5490ab5061e31d834d024a39d41e88ef5030e1a94433887d10560f9c3aa841d08521cd47888f1890fb3bec6aa46a58ba221f20c3cefb1dea0d341e881870d4a35541f3841d08523c441b3863b0e961b0c3aa87351e0e27c448a80551c211a9677d85d10ba635544844187824a118473a8efb09c618ec1a6815116c2061c6aa88a2830f0f443ad86a50e02061c6aac20b1db12d862e88950869b049473a8b61069a223a3d8c66d112d0d365b0834d09ee1ec21a6c125069a2d844b18d551cea173c336882b0c8228943a3875b0e561ca46e583c3077e14846abc505142135565168b61824a39d47748b6109ee166476d4d19867e20ba5b0c34d024a25a473a882b126616645b04c05870e372a5b0cedb0c761d545fc858d144e3a9c2d282f70ca22334117832506d632e450549338b9e24ca5aec3391291061e4a888f100aa0fd40c38b51870e034c241434d824a39d45a8834d16b31ec445bc4f7111d1ec63368a24869b2d441a683dd024a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0413a850f046219bc0928017097a1e943c18d4884eb049417b8deb04ea0d6c0b0818b01ee0f54016802f02991e0600b8231097a1ebc3c0802d005e01cc0408e99029607a23c0c231097a1e046a447af8f5e37a413a850f046219bc0928017097a0bdc597835b12f238846bf83d492f308c46f4827505ee0d6c0b0846706aa0dc4597850f024a3a640cd83d5166636ec1ff8cf7074e2e323c3c787095612d44bc44a38f0e12ac25a8841094629823c3c78709622f923c3ca5d094a29a200bc0170f0e28ba6a4cb470462380c599801d0a9a119c07b86391852194c0f9815d03e20d546dd876101161e2e1d185788f0f005c28782310cde049425e8edf0f071e043c3878316651e1e026807b00fa0df45f1478385fa07cc6c1835b1b3236e40a647819bd2380c5998c3f040e36e46a44017846212f400b8e11002a03dc3c38033006200bc2878e3d141e1e043c1878b0a0e2f82708c01705ee37ac28782310cde04943d78b33003a03dc33782f718520574710819b19ee0074233889b074e3842710c18d03d211242014e11897a066c1ff8b8c9c0f100c02d808c802f0bdc28782310cde049425e83d5002e00b40178d7b1afe062c0a64d7f805e00b40a543d59afe308417b8deb16660f546c181f31b320d5418f814c9bd7013400d8d7a9b3330fc026818f1666100c1038c149b07075c63e81db0316100c5f1835b0886370a6bfc2f71bd22ccc00e854d08ce18e417b81f3040e0d5418f8d498296051c01f4be5893229ea4bcc49f14c11ebe28787af0cdd09d65b2808304ea2cca3d7c231024a1014200804b0c36156c2a68217166600b4018825c846335245f287af04611ece1e989568f5f118473a816509ce109c3e147ab8a06261a118cbe507220fac118850f12b235fc48b8d8312f2054462e8b47098a380c5f387af0f660f4c3d54c5d81da317403281989aff08c45f2839112b225e44bec151187d25e66c1891712ce254421b8d7f12f225f41e98d789aff35fc4ab4d83896a127c4bf4d7f999614047674d7989d614846bc84d69947328c23f4d63884e145a6a4c2f118ef03c418649178a0a140c4bc48f391e6245a3fcc7f90c71313e1e985b6985329c41ab8bf3836e06525f2ce85098a366c23f496789ea13ac4b34be386ae0d640278e0296c301340278358968f01c403d81e91bd52cce701801f02c235ea58cc4b9094a21120a3c1db0336028c0a34a87946e287460489f4945f291451789b694e306540cc80a503d128be1988836940f2fcc202488b855609f2118c231110b11840b284e71cea109c6fa886d0a2d1f0e1c883e687ab0bf42a68638846308c41c88a4704620e4444583d50f8619047578a1d0b6e0f4c4fa47c387aa28da3aec75b0a0a127c3ae43d584620e441c383d5111517ae1e98a8687ab28bc1ea8b330c8222143ad872913d6281c28284a113210f56275850307aa0d9448483d3086e12d41f88d7f0a410f5628184eb0c8a19040bc85b70eaa1d6c652804907a60f545fc87291c8617ac25a8e0f0a420cfc3e1843f09b928be3eb8e8d14e2163451747758eea174c2e68946951f2a3c2e885d312492a3e4a285df14ad2a1e21b8be48fb3194411785490aed08c6118888b150e1f64523c9170ba2174c4844935926a177c5234917922e177c4f947d9950e1a943ec8a8f110a2c64599c365121d2c66320875517f2285c4978ab18a0a281a547c503151e0d94484891507a62862547c50309d619042db875507a62fe449789f0950f10142ad86330c6a396c61f47d98fb21f5c2ad86330a9a3a4a511c5071cdd22de21184529117284c118888b1446244445b83d313d922de45b8a83944a0ccc4d648b78ba60d9432087cb116e29c617b85490ca230fc31c804d17ea29ae119857b8af615dc49cc42d074522de4c18ab091170e44202804b0f960e4478f83910ab618cc3168c3f02c2319a118c0510462109c300851510db021c0e28c4e84630c0411845b789d61d5438b874b0e76140c6ac8e1b02a2189431085b7194a097c5b048118a0e199226cc15109b11ec622e8e90887719043a3874b189a1b0c184828900a6381a1f9c43b00aa0fca3bacaa30bb225122cdc4371c4d0fee0e68e0e846319bc0c1c66d04620fac1fd81831b31160e1b2891687f708c46a4812507223a242c18e3f07f621b4241893914d50fee744805107f609bc5fa4583872222dc6b08a82846319b40c1895f0306049473a82311df6166c51b8efb14520ccc2c189b3163228ba2cdc0510fae007c1058775070e19047598a23111627cc48b859b086e38823bac05107ce02146b142318462060c0928e7507ba3bec0288d990fae0e443ba86a5080e327403b80a70ee3182c30e423183060fe411886a51b3108c6092846107f2120c0c184e30fae01441ee816b089202343db8efb098a04dc00f82310ca6319a118c23106e20c8a2dcc3651221061e1b287b0830719b40c3818307d5136e26d84ef09d6293a26dca8509ea2922130c36510c9060e0c18963024a061c7448c3b00a2098426d85b917ea0fb413780790886386471f82d708ee00fc5c645b984c2136c02f8125030e060c744805107a216e42e788111c7e0e1c70883ed05fa09bc045808906b60d546dd837d02a21dc450e8dcb0e5a1c5c39a84d70a062d1a408c125181e328c3db477180be3a241e882f71a92) (ReplayFast.packedGroup 6 0x251617b82f10f573a9c4ad443b869a0044516434d8f560d3421d82f715051eae1a6843b05e225621a6c43b0c6e0d343d58945092a120407684b5096e214a4a2c43b069a27044a282f71d1925164e087ab069a10ec17b82e70c6e18f44c489cd128a0d9432589c3151613ac2818ca5030e1d1c18986250e26124453f47ab938210ec17b87ab069a3a324e0c43b069a0bc44af41878c7a061a1a6c5990699135e2d8877f09ad0d364e08eaf0f5615042e7843b05ce18dc31e834d0e8e13ac50e89c3887618dc47f49c188760bc44b1443b8b3210ea4dec6330af510ee21d8a24937311743ad8da50e3e0dac6b284d4931705941ab462196ba205221dc599087516d65178962887726e427587ab1312262c31e89631d5e1d1c3aa87170a06188412f843b02a22fec22b86250b6910ee31e86fd0ece0d5c1b58da50cd224c4311843a93731eac4428a1c931731dc2cc87aa9277372c1e9872d0e2e135a3fac37d057a0ae42bc47ab802228b43d58a248f8b0ba4325872e8f5728dc50289890f5637c431e84f31e451eae5128a0512761f1450e8c710a061eac0a8838d0fe926262ee85cf128924ee50289b7146e1f144c58b8f02a213cc50e89891275262e3e282f106d630fc0a88a1d09e6140c49d8cbf18c925f677289568feb28743fa883692eb0e6c2ba46cf996e0fc2338c63d0e961cc46e5446b8a8218f422c86710e5a1b3c6e5846b061125b6324845d0a0e371c33445b98b7225624b3c2e90c9e1cba4b2cda90cd124b617f8d7a925324a41b28916921324241b289508c43140c275835506b60dac0a88ca50c422fea3c7c78f0a4524a6281892c9087140c2828842923f140c558491b8a8216ca481c365122523fe0b28d5b09ce1ebc6b148fd89e613ac53248fb89560e3472a48938e9615046f947f5895e1fd2445c165187d1bc6378877f0b611fd62d48a008f971c5c66544cd8c9e1242008c01102ca3ca43d784cd0a8a18dc3e4cd6309cd1f160b287aa8ccb02242274379866e206a118c3d106f1055e2758156802308c400887cb0cc908c63e4801104621f1433247c980221fd43e4866585e230fc0b08deb181512b6281845b09e60bc425686650e361da449d8c750fef05441b58b8e8ccb1c1c33247f58956140c27982f11bd630fc0a8893b0e361c6438387251caa14841c383c10866156c58e8b328ccb199423747ab85e230fa3d1c71709a91e0628185b68e0312ac6af8c448ccb034c18645b7871210dc25585ad98be39522d4c71b0e0e39522a3c16519fd15161ad8d9706ad13360b282f7187d132e2f1846d8dfa1d9c33243f5884e0f9a011c1f31115005e4c585a88023004400b823112b231041fa895712ce23cc4a8845b071210dc0118e5507a61c143d58d5c87eb0044118895282af3b3c70d40118996005c0084023871210dc23683f10dfe1c22008c2310f02262c008802306ca055c49b8945124a116c1e984ab071236aa0abc3650f46055c22d84ad0a063b14393899082af0d9478740238c82008c547875b0e16055c52484ab071210dc23a8dc51c3e034c0e480530335055e320875517f21d6c38f893b02ae12ac1c488fe82af190452b89bf0b6e192c28182e9099a16b433240238046035619980d50bbe174448140d5937a174c47d4023866626ac320875b0e5212b447f85031d910046118878102f2247c0088365112624f2008c98b0c820d143ad87010e161c7c47e89cb149e1fdc3fa8d83150a2a4c4f582e90712192c6048c0307a60fd46bf81ab0a8e151401180d502ae1a7c00848fd9386262c320875b0e160ccc4dd89c9071239523c0c78111fa27041998a6691fb246c494836511fa24aa494c641125229cc6278a40925319044dc8333189e271248dc91b0bbe1744494491b947e174c48d47819e5e29a2265c2310996310417b80170f0225644ab89650e36257c4a883d31d4525963838e55071225423c0c23112ca25b44ba896f07a6140c21b897d1af1132e00b84cb0f01280622d8bfa93d7293c6c18a8517fa2a4a3c0c23113d6136c547864105ee3abc5008a1314761e0251ec195033202940324a3b8eb61c7c0a8893b1439284e54786410eb61c7c17b835b06aa05441b5893b149236641c484ab126a115c59a4a0189b62a3c320875b0e3e08c45278d83150a2a4c4be8bfc93d72a3c3208a6714d229cc4958a4106ca313a48ec38913d516a62d484f509d628ea2d4ca3d09de298a265c2f7002e08c470883871402262c2d486571aee30fc49a81511426132c48e8e5518aa24ea265c8ff0995284e4c5891f11fe284a500c641002e08c475689fb140227e448589e707a6174c2db49358a9236f22d4c3650b72160c484890f07a616a248ec9350ba2174c48e493b88b62e4248fc93b0ba2174c48f493b949a177c49d4b338a9a2cca708c2f71bd6156c316854d166600bc01883289be33abc4b14ddf9e0225226ddc2fd06a936663208a8b126e2a241b28dde93870ccc25689c29b072a1422d8a689aff2a1453484ed08e531066208d49931e12ac4bb4c41896a12c44b749c38962270a5f2c979165f26dc19788d492f30cf419988b890db0cf44044017802e3ca40b287af0a2e0f742738465010a01fc00f863718811ebe03d886c8f0710841ee84008f0307cc6bd43d5867a231213ac04b00a201c403f8df0802f143c11884bd0cde)) (q (ReplayFast.packedGroup 6 0x1d403c80a70c3a17cc3e18a3d1abe085c179830c9abf00740bb8d5f1a8d11de25e84771076152402582151b47284c5228d998ca235e66ae8638950b1874227808b083e15e461b82369163368c23a483b8cda20ec1428a85041a36646bc8df30096029c16e808305e622c400f4df3850a2fbc648861d1bd733645c64d9997de012c1c880f100ca28f40398079014e007c30e81630d020f946cc4d79950a012c41d8285098e03ac6bc80a705ba020c1798da09af3012c41d828517de2a146c78559041a35e4640861d061a0bd41798dc7985e020c3054c779b8e2812542c83b050a2a141c8821703e20a1403280a7070e3244029824918aa0a146f8896318ee28926efc5a51169374e2ef828a950b20ec1428bef1922374c05382dd0116144c54240438b5e010a6e9c83b050a2fbc648861d19b22a1263bc9f50c8231da68ccd19117131de2ef8c769b8f26dc51289d71c1628da6bcc2811af235a258cc4b5163131de27a8c769b8b25546dec33d118d0f561ea89529b570ca46c1c0cb0c7135fe03b807506f520ee41d8bef1afe029c03282dd0722022c3368d829b530bcc60588b181ca0c322c8c5910b4a22c26c1c51319222a12458c58d116135fe41d8bef0c3a32446c1820d19fe35fa6ccc54b1b2f17240f98d789b07324410b81f11aff09244574591928616444594d798b9217dc13d4d6581ca007a667c54b199e1722179c2f305ea007a6aec2f91ab929160188083148928fe49e84ab125520ee14782910ab220ec6c781df167a1f0a0efc1df0b8920ee148828f0416085402f8c91009632043368a13072635940768a3f0c3a393400f883b02120bec5fa80d0947f33fc51f4d65898a38cc7774a3f9aca182c0448c2f021228fa6b2c083057a2ade55b801e9abf143c2308cbe9abb0bec00f4d1986da22fa67fc2bb047132fe28784e702be145c21784210c3932ee3238a32991b1184273818f1b15296e4eb836d136d211652d88448863007c65b8c8d086132de00f808d03ae056c0ca4c8d8a1e058c27349e59366179c4d849e393ca179c4f147818f02256263bc4371c3d2ade0848322907706340638144896720ec2594a6582b6037c0eb819284e32adc2f981df04e209b4500854b18ea185c2ad8211042a0a3c66c8239009e2994777802d1719299623e819b033206cc7688177018e299263ac54b1ae9297600b8a5d1449317e19e8c558b1a233a627c19b0332075c0bb466b8cd6374c544850315212ade1088ab6988b017c2014a638c6e0c9252fc1dd0a7529765668a5e9093212c2838846908b29742838a629087210c424850710892376282850311b930264b188d5067620da5c8c9b711aa0cd619a8836959b263450e4ab783be09c41368a01042a0a3c5c88ab68493094c127824915992e465098c090c1208e40448d51064602fc5c84c418186031431c4c098ca22cba5c8c199018e0c8a3bfc6450efd2e0e03c808903d12e060dc851696bb076c7664b2f85f624d406780cb018a0c9c6988192956f077c10a8271009e2adc00f8b2f1c612cce0cc80f7027f065c09f8198965f19445094b1d864a32ec1bd4ab783be09c41368c2f0c112ac609c8194950b12f45c64a79934a269c2db89aa8ff307a40c941df9402152c2e480510852084410a820b03be17cc2fb823914f20f9430c8293150a016400f808d02c611942718c23038606e464687f8950b2914509458f8fbe1e5c2c787d094ff1f7c3cb83370f7129e630c8e1883bf077c3374a658646284a52fc9f5143a16dc502486d867e21b2517c51709c5285619e88d28f033c2451246a983de1aa2286c95912ae25443c0895283bf152c2e4842900a2280433682110416077c51783e5142a19442ff8e310a192856336842907ca285402886090106007c0b184e30a523bc46ba4a4d89de3692522c02f010228fe1bd83228a1b076400f850d02c628ee02c81968a1b02340af850d003e1eb623284e283bf017c70c83e105620b8c03a81df0f5928be10882151425285621480510c5e119400f80831c621822509c979142528062a582730b8a28040b28e7b06b20af40e28d1a9403152c13985c50b9210a450083e494272cbc4b14a018a9609cc2e480510b8a017c70c82b10c32084410582e300e602c44fec01f02c2065a4fbc35b06aa05743b0497992f2377a41dc4a5096212e441d49eb894a27da4e6c45b09da1e8a259c9eb096627324f5ca61094e21024e6c499108d272e5b28b9293932e0c55b83b51701270e2cc89c28c43291431049c582ca139a2c1c58312bd270e008866d1371270603b807506f926e62ca8a38928b15042d84903807a097247fc585154123f6157837c911719b4008488588b63b5a3d7c15d0f5d1e8e3d187548eff192432589c68ed301e428c44a188b61174530443b888e1104046434d8efe2ff2008c011069a287c21d834d002228a221dc43b069a00444a284a0895b34644ad44a188760d3400889c1095a13ac250888514291286279834d0022128447e8a5f02ca23fc322850506ae0d6c22b862f06d619e433487690e26124407e8328895b004449984ad110a10ec31d834d0022240c63b84ad88760d34008888b126618ec256890392b6240c5058a15123e26e24e0c43b069a00443d58c7700220d3421d87ab00220d3421d888b0959128653c84a114bd12b64fe84ad1429) (ReplayFast.packedGroup 6 0x27d450887430c82177c27a8477886e08ee282875e82af029c0ab823b0cda19fc2a1801108ee16445c8467f814e055c11d866d0a86004423b867e8b2312f42c845438be634b44f580311b2d08ee2a4818b9426085c3288a6a82af062c3368a051232289431f84f302ae004451b89d70ba6150c1b08d4c82af062c3ef8bb902ad062e336878702ae19b40c588c506820cdc4138c71134d062e0ab80a7031608ec41d801108ef29141068c7108ee39bc038807b03d120ee0ab823b18da039410680a710760bbc721858f1c9908ee0ab80a7110a08ec48e837986f222e419c8808910b004433fc4bd0b220de446888ae86f30d041bc459181d631cc6d08de9007e0bd40a5802f181508ee2638e2505ea0bc45e083e11c41062e0ab80a7097a247463a8011047631b4522820d01a6039402085910cfe2e0c0c58cf31702139233fc20d002229147374591923a164211dc0a702ae31d4008823b0cfe35dc4428cbf09c122161068da28cff349c4f2423b802212f448e823b0336034c07280410b2319fc2c8483b978229146794591802e143c442883b0b222f1c5798703049a1c3c4678c6f118d24760758c7118e6066401f8db902951646237847508b6247211dc0110b2223446b0823b1b9a27941244b55971e06dc2a2415782ae19b43c345a9893228420abc66d02ad0cae77f895082af029c3c08c5f140a13cc1958157002228dc6ab89190ba6371a0abcccf07a20f8450e845b0a06151c5aa81568a8f16a4751432b8f02317c50284f31be21fc41958011146e2a3c3a5873b0a8728cc48c89d70bce150c700432b98be28143c08df10fe2297448c89f51d12151c2ef832b07a22f026efcecb12ad317e62f8dde9d23098c74a4e6f8336065c0728e6e93d7344c7268e5a896312c44f54d7d946e258c51989d713ea287413186410bce0f4c2778d7c9d1b03b470b4e89940a0e244fa4e7b81e237a46d44e738be617123d9c58312120d943d949f38bbe174c4f94c09978222d41f281f3181139c62738e6f809a007a6e3ca37140a28cc4eb892f0c7e0d843b1467f8cfe05dc6e34e5b8a9617cc5e085c5180330046cb4bb99cb6152c5dc80511b51396e1788e43014e39366f98c0a9c870134027835a865710dc279832a9c7b1a0430e4e3382ee065a6d1c3eb07ce368c6174e259b42131a639c0eb18e538860758c4e9c3714543008e11838a0d5a6f9c16101ca06626f5ca1b07ea2cf66bb84e1167a0f9a50dc3eb07da254e2218a1a91a3234446588c5117e382c45c491192a639544ab490b921613cc4884dc99a1613924f3c4f309ea279a6e3c197033202c407581e89b4703940b181989b2f309c2bc47ad82c61eb2693c2ab04fd0b7604582dc9a3f0aac15885c48ccb01d433241bb837604424f2cd1f1a4e279233fc0870cfd347e05a8d1e9a4f1a0469342dd80f20b726b0c1f30501341e0dd80c7021d31de00e82169813022c13d48b58a9617142e485f507c9063e1af8d06814f029c45a818f156303c424182918c6e0c320c7c0a7052219b40c74a8586520c940e0811093ef120c0768814831f22d4053881501da120c31b8a13148a22d4053804b09061214317846108c62fd426281f106522ac4648818d031e05dc24281bb028a131245ac0a7116a0a46336855b0522152c00842919402016402f866d0d4a012c2ad86350a9a0a3c148835b02c22a123b4c0750ed11fc632087f0916b27dc0258477014e012c78f820d061a039453f801e88ef31b4522847690db0ae411c4815981221b440a8341116927de4fb80a71ac2085a615c2bd0c1527562c689d49783152c5dccd971ad12796615863b13ca0cdc1b682ed115e231446888cb09e62c6a4f2c9b3134a26b447c89e504c610dc5dc4bbd98ee246241dc83b0682210a56cc9ab0a0626b2517cad9177a0ebc5e049f78cda0854517854b0a9a017c02589f6950b30bc00f844f01061dc21d6c3ad15d528be02f804b042a082c14781df13ef284c522801f0b6e230e2328163118623761fa84e69187138427183e702c630ba2dbc781002e143452e83d5067a2324461883b0b6d029e02580a70cda23741c88a2f191a27dc0088bef00ca17cc79249f78cda0164105828f05222a142fd85f906b60d544fb815d1b9219447184c8d8c6238c47014a2f91ba0e44053866d0096368c00880650a9601cc03a80791c0628bc1f285c9199e09e40788c0b17ea32347774a2f82ca11845174da3814e280402c88dd072219b4025820b051e0a446e3861d1c9a113c7018bf51b45371e6e3835b06aa27dc0b08371185e182a6e3c2ff1b8e380a6d1c085185e357e77780e7191b05840688195027230a246ec0a70cda363c46e8c8d051e0044696c5f31ad132366c7866d1902357c00848dd9b1e029c3368c911abe00445f78d6911ba0bc46d084c71bd52376053866d1abe00446c78cce9077237446540a78cda029a23bc0e51815029e41d8549009611dc6f98bef1a5a0e44032807300ea01e40538eef0c3a007410685f30f8632340bb8a3d08f6368a696c4771be62fbc648804b1a5a2e340198da89a5b11dc6f98bef1076012c10b81f503e20e4c02d8e1105ba18742fc8a130ca20c9469683289c23022c2fd83a31e2137ce41d8549009608541058d5f1dde38c43178da29abf017c1c944779076012c25e839108fa11dc5f7806500e6))) (q (q (ReplayFast.packedGroup 6 0x6540e484bd0f0e051c6ae8109057e052c12b8328828f2ef4416870109e60fc429187250e0a244472a8ee48087008400b8207003e037c1c3805b016e0a041f7860d018e12f43c3850f04da051c0a5814904ae063420184330886303465b829503b60ddc15e8255008610c62188acc80872eec5f08beb17622f9c2b18385008510c62da858d142e13ac51043f18a062b64199895687d711940b184e71b1e066215fc62f0c6203420edc14b0292095c12d818d03b509b606f8d8f1436066412d80c70295076e201819b0886185c15f8b5c816f005c2a580b701ab0e442ad40b78042005c02d82070a96156c5e08d8f07f20f7c06a817700a233cc532808d16ba0b6c05b40d585aa17dc30e405b802e0084008854b0ab602541c8805b098e143406a802d006200cc535825c81ab0bdc2a5855b0722081c33f801f06e20dcc0b08c2904aa0e9c06a8d690bea185c70340d59b1e0fe44f28c331719016e00880170042152c2ad80950722081c02d802d006200cc53f825c80b719fc701801f01be05841ad8199032a016c1fe8e2b0bea35a204ac04d009e01ec03e8d1b16c1005e01082110cda005a042c54904a9005e0108017040e02140088177012a37d446840958042005c042820701aa1a942a48387002205dc136801f1dde039c24a8a3d018e13140ed81c9012a0956328822f0af502562a18701123e025432e865f0b06148c39286e9121210dc1f883d30f66243a04ac63b012a260c70741db833605140c5c0a300c905de5228ee081ab008400b80850022076c522820707d609b45fa801f1dde039c24a8483070e0e9c12a801102ee16dc0cd81c9031637c406a418b8316197432f85b91252148c4848725086e1ba41f8858d0f6624520c5c983031627cc6b5418b8c761bf4392818b0b1a288212ac77105b61e720edc0170a1a03b45638017004214343298ee1040e1564357417785b60b5421840858042005c103854b0ab602146fa846102ee076c5e08a451de233cc1f18d5d08fa1eb40b18517021a03420edc4611bea271473a812507c638e20bbc017004202146fa82071dc214347778125003e03b45e087ad02c60f8c6ed8517032601d40324085840e302445a804f024a00b4018808504ba0f9430c8d68802f3bf400b41578b52281200bc66d002d03566be8918812b0354479401798ea095400b8deb1aee1fca00bc017004231d412a85b70022055c1038d770726156c31a862d0ade037c617809502ee182c4134177989e021c115817704ba04f40cb409580ea076c719400596562eec5e38b9717aa025400247f3997e2cf2380ca8312b109560108c7500220b5400b839304a916d62c689ff14421c045064017804231d46bb82071dc2005c1f588c31ce1143631085b487d70f9c1f588c3185d005e52e80170a1a2a0c1998ad914f11dc62db819b0ee201dc3ce42558ab6095458e47d784aa0c8a3eac6350c5a0c9a218c61b0c3210c23dbc58d0fa91e760328a3d033606cc0f446af84da317400f8bf518ad150e2a18a2482af055c4f280770ee116de0328d911c7915be5228a3d1bd2319c084815b06520c9c115837a88e7191465d43f58ade18e211ac45b08e5077e0a0825c82af27943f98770827f07141bd41259c06049205bc039016d029e01c825c8043055c10a8157014e00840ef813f0722082c2028051080e156c30d86330a960a4c2418a031dd904fe1c88407088a101450081830ab61edc3008635032e04fc653835683bf00840ab80a703be15241058a13102a19440768e310af637a40cd83f51dde357411a81d702720dec193458f93ee0a4a138c65117ea35e20efc1df142629143368157004209b4053820b03be007c07381990336058c063858f01160b4c3ac83e50526187413884d08b1f3b4411c832284db37a40768b4683bf00840ab80a71426205417b80ed1c8606640b0820b0b1e007a092cbf51abe007a010c157014e284c01085490ca2082c718812507ea077c2db826d052516de74f89f70aed09b610586511c620fd416989eb165e33ca0efc6510a92077c1368d13165e007a1fac2f71c8624d400f80cf018a0662092cefd004319b40538157102a0fd40108a13148a22140928293009e37940f986af056a2ada092c3f5014e306457a89ea80430fd440a81191426055c14280a702f219b450082f70f0e390c09284030886305430d8617052637940f9826b049212f401085b716ba27f22dbc7d70bce1e72092c125084e18040cb81d70a2d0fd60ab80a707ea0a4c0f985b70cda31d441d45b782ae029c1fa8293009e20543368a0104d624746bb85b6923b04942138e3912390fd6509815705a60fd46f183930ab62c7631a862d16392bd66db8a7f897a29ae30d8b8c87eb055c3368a011aee0fd42dbc9c50b6d27de2f985fb050527ae30d840293cb066c0cb80c101ed1dc65c187590ee10fd61fa8124910b082c2a581df04da013c6e8801f110a29944a9c44319b52476213860116ba065a468c8c3003d2216622861d12a616fc268483b9ba20a0c03b808b056e209e227861c80432f2457a8bb3165a090c010467f803e05845f1459181be33c2138c2711ad1062e48f852282af055c2c88549031603c46f4830d1b5218c4718459182ae16440788c6d14fe39ea2c8c1570b220e444fb83911b3516463368c5f0f02150e6f889631232) (ReplayFast.packedGroup 6 0x370a10fc245054e159420c85e1043e0e6c05785790fa60edc01e8b0d183e04ec57d8af7013a068418a87508dcf0fe477c42cd882210345848b0b00a21fe213fc6110ac2091414c82cd008e01140048aff15f230d41118353056a0a1435c827f0dce169c2f842cd853200a43ab868d059a07b40f78721050a2bfc2f88db51892169c1a78d7a96d3070408a8b69155604ec1db8b0c96d307041dc83b5161a2c2c21087418a4e145a307c79b0c1e18445858b01055e1d021c0c565070210641d04ac98cc62c3a4a8c95115ce0ed45ed495187520ebc5774825904a254419f89f48cd7199c322866a84030d841768200956726bc1b689d291a323e41b68906826304c4564812316d104c60988ab29197281444780dd12c502ee05d8430820f041c068489d8be62342438c35b037a0d52401c803113a036c438480991962022578c6350b7a311a42dc4f309ee216a465c8cb039a2162557c51503b60232094c5db0df9049e0948127155d1f3e6ba83988f6f2bc41dd8bde8f371edc3cd85a50fc51ede3e782130f6e37b43f147b78f9e02143db87e28f9f1f8c2cc87ce992b03c46f44a6581d637a241ec3d316b51fbe41e8a648fcf0e4402147e58fde1f9c27587e48fdf13bc27a87ee8f53006c64a821a81ef1df419f87a8802737d4009804b0032006c07a8e6f01ed325616b821c83b701fc0ed47938c7a1e4a63fc6310c6a15d2639c22f04b930be617876687ef01541fb4c679a2a171a58bc45d09a9297658b8a5c98bf012c027829298bb0bdc7214c5780a2013c2e44b51809e01346c346eb88261bac360462588ae18945a8848293fb139c4fe84e096b3227c27988a691072d644414c53989e09bc75c4c4f803e05b45f14c33809e01446404c2f86d213dc37e4c29862a2792439cdbd142116de44f80db10e50b5616a822b04b9028605085b689af17441e984ef09ad305e2a785c49827310400f4c0988c212045e4c4e71cba13825dec26f06b52ee61c8847e97670f8473f4b83885e109c69e4b81837e38425a0c1a7033e06ac5b54b3d88c20bdc0b68dd4967712ec2424b338fd611646294b2f86da0bb41a44b2d88ba37fa58ec5e30b652bd62a78e72957b030406284e2888b11142004ab78be634f253fc31114f30a941124a638c5e298a538c2b7050529ae31f84fb0df9297652e8b0694cb2c3459d817d168929765a0817d166d295e15e8606825f0484096812f157924ee277893a83ff07fc13d4a1b837a0d4c69a4a178d5a0752501c07501121142500c3d109c127f60df816e824f049c0e481291c6d27de2ac821c8b6f0a7463f85b693cb06844f249f3834204844f2ccc301fd275614b82ce934b156c10d49998386304a4acc1f9056608da0ddc0c70375255e05581e892a701d401e49458016003c3ab4929934a0ccc4a8491d8466085a48dc4f71c1d2446179801f01c20c32487c0f118d924266c6866891a3153c2bb48938c7a224a451ca9b110b176c52b483b84ee09ac008482d836601340598c94905706cc0b7482783e208da3fcc0af005a071467547f3809e0acc04647d7835e340a3e3c54f1a891ee63ef87a506661ee432887b38b1a1f423cec3d10b851e0e0a98cca8ee30bac1af834a8dd31b6c1a446cd89f611d2357c14501de12f232cc7050fd5184e6a282731aa916e62b88cfe8b6f0a7430945b580be10122d4c5cf1289160e2e7891a83d719640f5456f9056228a2a1c6411a8510c601386cc83a30a640e843f1808a375a1f5c63d13310eb62908da70cd10a061cf803515d505de0598cb2828f12ec240405b80b62a8c2eb8a5680b717342e88a588043140c6324017810e022430340058042084c01082110cda008400b820700b600141c8855b0c66120c073804302ee007a021c04b00a21012002c05b02ee010c010801700b6081c002855b0c6618d4316814702b6007c3d687830a2e070c2868c6b064d056e026805109cd051e00b80050d4a156c0a3854b0086131c5038cf70f0e39241d68ae6828f36dc60b8400800b156400240b79da20c9a002c021040e005c02180b7098e001423287ad02c6139c1fc83dd0a1a095428b83a700ea00f45c640058042010c28682550f0e016c0108207002e010c263814702b602dc2868179000a02fc0868a70800b131c1d3850f040e0a041c380051afe00f45c68433086206c65f083bb15e50016287850d06461f5c0d88e81171a0ffc0028843159a1634136c33f12b9056e72d8bc11b1e0fe46db8b8d007a02ac0cb414780b600841038017008602dc063815b0032131c2868255074e051c1918d7f1da20b5448141479d0208ac4a98b8c816f007c07b804d009601c403d87f88087005c02183911d09010e02d81770042005c10380430ab618cc31a80b7028e007c61781db80f6145c70a40b78042010c2ad86350c661a9402d8207016e0a0400b8a070096007c06f878703b60344084850f097a0ddc5de8701123e2eec5cb8bd5068e27520edc0df140e031c0c684bd0291051e06f87ad02c60344273810707ba145a021c559008504ce08483288087005c02d8021040e02dc140804300960144201807f00f601340288dc90a2a01f41bd804b003205e45998c4f032e186c09981b10f0e01fc03d851500fa0dec025804d000a384c3e340438042081c00f80df07d60084103801f01be0e1c05b805b0086)) (q (ReplayFast.packedGroup 6 0xa5400a8001052e0964588801d00d607ec11e85fd011a0fd458383b305472c2c0578d8c83f7096458883f5160e0a5c03580b90032000418782fb03f615742fe82a50196119457b8519161e046c58485bf15fe0ecc3558b0a83f70fd4583806b052a007411c83bb03f509661fa8b07052e01ac14a801d0bc20a7458082a31a7a08e412c8d8c85470aa4581829500020df414b82a315fe170414e8b0105522c0c2f083f500d60c742ba8de287eb12c403583f50a3e2c44151829d0dad0fd60358c6107a20fd4588851f8ae233621fac297003a17841518d6915fe09cc10e429780d60a5c58882a3053a2bfc580828d0cf10b6e58786c116110a5e14b8423085a2c2c153c3b3160d0a7e17d80c706360d5a14bc06b052a005400c801d0002023414f828315fe0a5c5808d1515560a9c2b8874e854f181416d8238853f006414a801500d6380c14f860b054b15a41fa429f868a01ac14a80b90002032c23280cf15ee0fb457c8b090c1615742b88b070dd601b628c8b0e80d70a5400a8019003a000457e82a705320a7c5888b0115fe01ac036827d1926181a036cafd053e2bfc1528b030a3e0d4c03582a7162200040368b0f1a5a119428c406d95fa0a7c57f82a7162216fc58485a7054a2c0c28f835315f20d1403680b9099e1b0435186f907b60e1449c8b068a3f2bf400082a516060a7c6a88afe80d7005457e86d516160a7c57f82a516060a9c588806b052a02e400e8001085e2c3c3a0837f1a620a0c18782fb15f616f428f8dab063e27cc57b4741854e2c442148b09085a2c1c1c2842f161e005414f8aff05322c041528b0300da02e400c83451c060d4c57c84cf0d821a8c37c83db0b4e399a36ac2a7162200042118ce48d57361c14f8afc8aff0be42bf8db28aaf0a9c24685650aad19de013802919962bda29ac42d00020ac43cd8d148a3b0ac46594453827214d21f8c2590af10ede2108001076e1d0458643b79a120edc5834343843e2bf20dcc001052a0a7468a8b0082070c5c0818a78836b09146ba419d990e0b0a000c0011b7a2c1a04dc09b013e19da000c1b5161600041da8aaa8003000457b819d0276254a0cec1b516160ec45864001836a2c2c206800115fa06740dc8afb013e0d0c2468b0f038a06fc5818af91b820a9418b80450862046408f895315550d0e0da8b0b03722bec04f840d06862c0c0de8af908a604841f8445380022bf414c8b01036a2c2c1da81c2868706d458581b915f6103404f800115fa0a942b1800c837306d4585840d00022bf460f81b3037206dc5558af9161e2c0c04d848d0e91070e60c8aaa836b06d45558d75036a2aac60f8afb013a000457e8245033a022403a851d08a6146c3b281190386285c5908b0303aa1aac36a831114fe16241a14b218232146c60f8afb013a000457e81c1037a2bdc6e08c28942f046460f8afb013a067450b86b48ecb01d40da8d4c8a3b18340e1c00115fa06d45558245183e2bec04e800115fa0a640ce8075007a046416786c90d961a5465686ad03aa070c587851d161a04ec57b8315197603fa0e1c1c503862c0a36bcb011ba22bfa33dc08900ea114a04cc09d013219de57d8c1f1555070e0e181bf15ee370469b45b99af22c3a000c001036a07ee12b8aaa83f30a746e341b581120eec68140038b1a20c2000c001010e020403d81f1046e043400f4001999e2bdc0008002806f048c555400782422bea001cafb036e2c0c0dc8b0f000616e46bc400395f606dc58181b315f233f40fd81f915fe0d741a388be8003000458881f10b710006555811f012e067441386d7000e00040018431053a0a8c33d8b0116422bfa003c11f19fa1b5c04b819d036a00dc0038c88836b06d40128cfd033a025c36b87650cee2be415481bd1605368e01d8aaa99fb368c67e4da7849e2c026d1c23f199d33f61298aaa8b7316e45838d8d199f01d401f41b5825a2bec0da812315ed209e20c8415199d0b2620d825916020a74308809d19fa0b2236bc30f010e209a33dc6d716222aac33d874f87762c1a36bcaab012e368c57c81bf15922c0a33dcdb5061e2aac04b81c903e203f4581819d0ae216e46f1823f1602051433d88310ce61b5c3a74da39606368c6de8b070832369a6e3c611059d36f604483a29b6b072407e8b03028a0c4c40d4da7817a01140ce83130861368e15182a9053a2bfc5818b0116432c841b98dd0981b0f346068b0a9b1f2c845804d8d87762aaa6c3c29705462c0458880b50846338a6c1c031063218e40658bf508cd35f61898af6815702ac01f4d798cc62c4260fcc1f161a0f241db8b0b181a2c1a6bbc25b160135d660c8b009ad736dc5844227868e015a006c1ad004e0c5c0048689195632b400682268013001c0048e349abf08fc121803f1555355e14a82ad055e2bf458181ef062e155e11386970aad353601e8aaa9a8706840d18af706362c0a69ac0c91b0534b60e28d278b7e139c28c4d1b8b4e0a0a68ac02d015a0232689c1a305361a12150c04705421a22681c3a3160d33ae1dc8b0c99cb0a6414f8b0119ca2bfa66dc2cd057a2c42667cb070963309c58441578962055a665c31b15f9330e09d8b0c997f07c412b8238859b105c1668b0e997700341104cb7876a0ec45558c1f1619329e014868f0eae1be400783da986b011c7234bdf808e012457f8b09083a) (ReplayFast.packedGroup 6 0x2be402280cb019201ac12c85a7013a2c240d5825b063618e42de8af115fe0c3c0f78ce70d6232b465086f50d1209a40aa81e084b7000408a8b03063e0df20d5c001018e032406581151606096404e8b090aba159c0d58b06813b16ec2df809d0c71096600c80150002025c04681151606032c0648c2b0c0e15742b38b0703562c241f3844903f506ae0ea8019002a000404b808d011e0454581817715fa031c57c806b017210440d58b0f044e067c57d824b996e331a113c0450ea20c3c5b441ab805201140d5875100de0c3c34f837f068a1b020f0c5a70a9e112a0eac019012e05dc1258afc813b0c7c6234097812e08fc0bb8afd00f200fc1238aaa812f05dc57e809704b22bfc2048029018e2be402280cb00d60274583842b084a10b458784e916122c440d584cf0b5e1a343478227190e1be44718ce703aa084c4c383331515027614b809704b22bfc2048079022a2c0c0bb8afd018e2be40358019083e33542108b0716222c3c2b281ab1869025e0bb8afd018e032c000809b04a62c2c20f8421083a2c1c27481e1013a2aac04b8afb08a633aa04ecaf901362c2c20e8b0908422c3c267841f162215e460f8afb013a2c0457e809b1616107c583856504b6238212cc0c715f209640d5819f161e2bec2158421160e0a7e65b8b0a84b30964212841d160e0a5e5858079076a0ec45558cc3007909660638af9008a01ac204817715fa00a4037869f0d1e1be40d48079022a2c0c05c801d1612089c14183450d822c3c2158421160e2c2c1da8aab16d2042401e422796122c44204804500d600a434786f90d1a1c842d38d6903aa133c587842b08422c1c5858565070a17c421c83d683ab10241ed83d907060fbc1ca8b048353102405c801d085a10bc2148b07161e2c2426786c1070a0a5a08ac17715fa00a40638af9008a032403580b9003a0dac0d4811504a60a7c34f8227081210b421784290d1e2c1c5878b090df2133c3608385068e07541ed4227853e1a7c08a8253018e2be40d4836b02ee2bf402280cb019201ac00c801d0002089c2ae8567160e092c20a8aff04b20fc42d385bf161e2c2420b84cf194d10560d4806b017207bc1a38c35193e015c20886b109922c2465083ed0b4e09a2125c001048a092c5808d1515550fc66938258844f006400a8001011a0a7c34f811504a6031c57c81a906d605dc57e80c90172007418d84150a3e2c241f88259184a2bfc26482268a3f045420a8cd9160e094c0638af9008a01ac0d4817715fa00a400c80150002023418d868f0df20e1430580010b4e0f6c2648518882b045412980c715f2011403581a902ee2bf401480c90196006400a8001011a0c6c34786f9053e1a7c1b580b9003a2c3c20a8b09099e1b041a38aff04b2169c225c3db070a0dba20acaf907e20fd627183ec87e300a42d385bf0d522bfa18dc31b161e105c1b7ccd9160d0c6e0008cd9160e103458586090896145a14fc11504a6031c57c81a902ee2bf4014804501960324035806f053e10342058b071612159c6db429f8192032c08a80c715f206a4022806b02ee2bf4014825300de006400a80010812023418d8b0f0d961ad41b5801d161633b40578b011556090c167860d053e2c1c2088b090c12157464f8aff0b7e096218dc417160e0a7e2b38cd884a7005400c8001011e026c04684231615045600a801900022c4408a808f01360fd404641d58b4e096457f411596220454564817715fa031c57c8045035207546868b070aca180c0f0c245048e070c58041d5883210546b58b06822b2c440bb8afd0052031c000855d053e194408a8253104e2c4457c81a9008a01ac03786ad0cc62c3c5c181190352005400c8001011a145c28d81e103aa2bea129c0c715f20dac0bb8afd019201ac00e825915fe0c44129429f9622031c57c81a906d605dc57e8029008a032c064806b0172007431c854f04b22bfc0f78347053e09a42d78b09104e01bc34f805709923094564429f808a01ac05c86bd19421a7c3438057083210542648b0718762c2212cc3570505094e0d4836b0052011412f834705860d744d08cad0bd21a220bbc0c715f2011406580c900d60964187832102120c6c31c8b0303520fc4583802b02ee08bc152854f16220a7c74f841915fe0d1c12982cb8d1a1b9467c42539d3e2bfc00a80190002023c04d808d00762c2c20e8aab1612094c2d788c082ef096418d8b03002a00640008177011e026c0468b0b084610842dc4177803a08e41f88b070056031c57c825906362c0c0d480c901960c8431c830f008a01ac1658b1102ee2c2c206868d0dca06a4035801d19f20dbc57f83450b7a29c20bbc0c715f20964187831b16060fc4583801d04720b2c5888109002a0064000817708462bec04680af155604b441442cb847e00ac0d4804500d6005400c801d0002106434686e50ce60ecc58583f5011a331c05a8afb16020b2c69f828519f20d1413d8afe87eb2c2c2108ac887e3096418d8b030192032c19086390ad633642898b1108562b2212cc0cb0192007411e8259160e0eee2b585730c71096606580c9003a08f411b80c715f201ac12c429787b60d1468d4259854a3634588841900560e6c11f8045183e0fc457d8b01033e0274346867303f107ee1d98b0a81ff00043eb80ff020a2c3c2458517161a14ac003406b8032))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac0368119061e0c5c57d8b0301620dd40b081e280af009457c801d008e012457f8057161101b60228b010562094c0078af7035e00dc583848d00d602e40654045801e2bdc0d78037160e123403580b9013201145558c1f15f601bc588806d01970484080406d803a011c0248aff161201b42df8a7080df02640078af7035e00dc583848d00d61594122803480db009457c8037160e003c57b80b9068a0d4c58183170fae1b8469f40458132011202bc4290b7e0a0c0b683ec808b003c57b806b035e322a01ac6ed128a0e82012c025006a2c440378afd001e2bdc0d3806b003200041588253008a34546458aaa808b00d45888037160e108c0fd4025801e2bdc0378afd062a2c04012806f15fa00dc583800f15ee005400c800100ae2c0c0228409081a0b340468cc715561cfc57d40459602026401a8b11001e2bdc0d38045006e2c1c03580b9000232ac246848b161e2c3421785290a2d015e0128099006a2c440378afd001e2bdc0d38045006e2c1c013806b002a006400e800100ae1a1c3a4811502ee1a7437a848d15fe0d1458781a9050602342d385bf16120e141ed84c90ed1015e01b8b07001e2bdc00a801900021024206808d161602bc6638aab1c962bea012c099006a2c440378afd001e2bdc0d38037160e02e4000808b057a0adc5818aff062e0d1c012811500ae105c264806c806b01bc57e800f15ee069c01b8b0700d6159420c80cb02362c0404c8155006a2aac18b82271605046e065808b006e2c1c0378afd0aca003c57b81a70172000415582af15fe2c0c0f78d57068e0c5c2ab848b0e8a00d45878b0d0d62026c34e8b0b1ca6015a065c037160e01bc57e8565001e2bdc06583150139032e0078af700de2bf418a8035806e2c1c20c800f15ee069c035804500de2bf42b280b908621d441228b01006a070a04ec037160e003c57b80b9002a0064000808f013602345858421083a2c3c08d8b0880df00dc583800f15ee02e400a8019003a000404e806f011e026c04c8b0b16020ab4671851d19da08f420e8b11161e0c3c584855f023501be0a8809d0196003c57b806f05660ae457f8b0306260452037c045001e2bdc0d3806b004e054404e80cb00de30c401b8b0701720074000823d061e0bec1d98cab0fae0344585848b161e119458684210a4e1442065c037160e003c00a8019003a00042048419082e2c4458782bb047a023417d80d108ca1da204ec151001e00dc04e81d51616032c15c8037160e005400c8001084603fa0eac037054d05de0078af7008a069c03580271a7504560078af7008a069c03580270595032e5818151006e2c1c00780150032000404e82bb0196102420680ff85460232065c00f006e054404e82bb04a62bdc0d38045160e009c03580b900de30c406387d7161e10bc07f409d857e31fc2ba863301a100de01b809d018e2c0a04ec00f15ee009c0bb811503aa2bf41258af9034e01ac022824d0d1a1c84343869d0ae22c44065822d0aba00dc18780b9002a0064000860f06fe0d1470183bb08ca015c2f8809d0b4e30ec28c82da849b032c08a81d515fa08b400a80190002023c04d808d083e2c2a125c0cd019e0eea0d5c00f062a2bda065c037001e2bdc0d580ca844f0abc15a8b0115fe02641218c34835706ac5558177022a00dc187800f15ee009c00e85711982256411b8b1116022bfc15c86110132094458181ad1bba19cc4ea41ab835607540f0c25715f907560078af7062a00da0d5c037061e003c57b801d007e01dc11b80ca82ef10241d140b5801e2bdc00a8019000202d208ac1150a2502d668b80b51606338c18b8afc822b00dc187800f15ee0074045823d01970c5457e4037874610ac587800f15ee10240d7841f1616026c05c806b084a2c240248431023201e401e803681931a5c16140c7801e35f204ec42b084a2c3c2678b08804b1a843728d32801f009458880c906de003c0128b1105622c0415d8afd04820af458182b715fe348c007802516220aec57e8029018e2be415e8b03056e2bfc1a381ef05622c0404c809d0116011403580b90d6232b4650869d0d1209a402b84110b4e0452064c00f004a2c4415d8afd056e2bfc0f782b11602026415e8b030116031c57c80cb019201ac2ae8567160e091420a86b704450096007802516020abc15582ad16062bfc57e81770d6206ac2ae8311058506ae0bb86b1001e009458082ad15fa0abc58182ab15fe06ac58383110e8906ae007808b074905de0638af9001e009458082af16060aac57f8347055a2bf40f7809d011601ac05c8ca10d3a09a402b85a70b5e045626483ed16110096007808b0196032408a8afd004a2c1c1dd8512804b05dc555824d004a031c57c8099013a011403584190d1a19cc04c81f882ef031c57c800f022a2bf415c8b0305662bfc1a380c906ba01dc6928257117d045600780771abe04520aac3b3043e2c2a08ac8270132027408a8b03013a031c57c8045001e022c1d18b070aca180a08ac09904fd02760638af9033e2bec60f8097955630343a7400f812e340c04e8b1103aa006400a8001012e02340478115160605dc57e8029018e2be4022806b0172159420c824b15f6067c03782270ea21bb43ab869f161e0c3c00783a10a0e33bc02b409d83aa006400a8001012e02340478115160605dc57e8029018e) (q (ReplayFast.packedGroup 6 0x282006c79b037200345808611002a1e6c0168007001f1b24656822303da007a006c0ad001700fc004cd77047e1e6c01680010132003c58580af0016107c046829500122c4412b8afd005215840068d0903f22c3c3648673083632b4348868c8013307c57d879b005a003c58580af0002002c20f808d057a2c0c0d182bb15fa0adc57f81ef052a08fc003803d02320c44359822103a22be435a81790dc600240b7400b801e2c2c0578099047e1e6c60f8afb005a001c0008b07004a002c0138b110846023415d82b7057a2bf457f8b03008e07bc64f81a31c0a1ad420884170d5a2c2458781d302f239443598af8804f2c1c0078b0b04ae0d0a005c00f16162c1c012851b001604646084025815e1e6c01680010ac6157c57e8b11057632ca005cb07004a2bdc0078b0b015e08fc3cd802d0002002c013804700921f4c57f8b09083a02343f982b70af1002e20b800a804f307c57d802716060a6c01580af0132344c362801503f2183445b8b10804f00ac05780990f36307c57d802d00022f7c66a8b110c220a7420c80150d8e1b1437a8685034a067c5878af91332108430084c91b862c243a68afe804b0264012825716060c4c60f8afb034203f411f8afd0646158c3dd8603073a040a012cc1f15f606840078b0b015e026411f802d00022f7c0128afd0daa158c18a821f19b61d42012c001005a02bc5ef823f0f36307c57d82b90ff20234587842305922c42007c1e1000e00040078af70d7e0f24586401581320b3a007c2a7183e2bec0d082990052185404c823f001e32a420584b0801f0124258400d983e2bec0d2800b876e2c3a004c3451a7d001e01b8b07000e105c2068b0f076e2c2a003c02515f2003c57b806b0172005400c800100122c3c003800d004e2c4402b842f011a002c5858cc719ea02bc57d8b011556047c727400b801a002458780271622015c0058007001e2bdc03580b9008a2bec0d080ca804f0024587800d0016001c0128af9006e2c1c0078af700d602e400a80190002009c5808cf5161600d411f806915f606841da8aab1a2a02b4213803b16120464024810080d300340048b0f002a009457c8027160233d45858045806e32dc5834035801a00245878015004a2be40138b0119ea2c2c01b8b07008a2bf42b2800b000e003c57b806b006a068465b8afa804f00dc583804515fa15940048b0f001a002c003800f15ee01ac00a8019048a00d40d0806d15f50036003804515fa00dc583800f15ee01ac013806900de2c442b2800d16060abc15a8b0115fe09141d98c9f16161ae43798dd907022c246078b0480d3022c003804515fa00245878037160e003c57b80b900d2026c04c8b0b160202d415882ab020a2c4457f86990aca0672037c007008a2bf40078af700d602e415e82b716062bfc0d6831719d1009e003804515fa0024587802515f2003c57b806b0172137c5848049004e01bc58882bd160606b466f406f804e009457c8009161e137c58484c9000e011457e8037160e003c57b806b0aca00343a98b030b5e0ad457f40278116001c0048b0f001e2bdc05c8069013602645858b01016a0ac4155810516222bfc34986f500dd001e0228afd00122c3c01b8b07001e2bdc000848b161a001c04d809900162c2c580808b0a4e02d415882ab0a222c4457f8565058615f40374007806e2c1c0078af709162c340048b0f002a006400381a115f6009c036c67d053d009e0458dda800f003c57b804515fa0c5401b8b07001e2bdc2458b0d00122c3c03580b9004e0274588805700da001c218409d804e011457e8009161e009457c8037160e003c57b806b017200542b2809d08621d4408c8245160233d458583b5187a2aaa04ec009161e009457c8015003200040248b09084e137c3b4808c804f0024587802515f20004045802700922c2426f8518804f02745808077008a2bf40078af7004e01ac05c8689086232b408c80c716220adc57f8ce7047e090c6d140c7806e2c1c0358565048a089204ec04515fa00dc583800f15ee009c03582b105562c4457f8565008e320c161404580122c3c02282b315fe0aec588804700d60ab45808099001e2bdc01382b9160606b434786f900de022c000851880df009457c8037160e132426f874d161101160ea804480db10bc6ed404580122c3c01b8b07002a00640008b0b084203fa005c01500320004047809b011a1084585400980122bf4005830f008a02646c74045804a2be4022800b061e00740048afd057208f43778aff008e15740078af7035e00dc583848d004e01ac05c801502021a3c1d986f31616104c5848121105a2bea005c00915fa011415c800f15ee06bc01b8b07091a009457c80cf019a01ac05c801d0fae1a6c379806d1956011c024800b15fe2c241d083530aba3a7c11e85c1063a18e2036c037160e094c036404580122bf401b8b07002a00640008b03018e0114047809b01322c2c580851d055a01b6588855f013901165818037160e02e40078af7018e1f5c34a800915fa06bc246802700d632ac1508aff0566015c6bc4009835601145808037160e01b4588856500de003c57b81af091a01ac05c809d001232aa037c037160e003c57b80b905560abc57f8b03062e03243eb406d808a2c040078af7035e00dc583848d004a2be403580b900020ac412980570202) (ReplayFast.packedGroup 6 0xd344c0408f84ae00fc03c83a303e2095c1a1803f00ee32fc3288071005a0e842b4808f05de0b6a049c1d301ba0a5a047c02d03e2095c1a1803f00e201dc65f83a10ad23064057821b04e2194410b8c91011e0bdc1ba83bb072622a4201408f83e2095c6488c19007e02bc03b8cbf0742085c2c7802d068601c4328856906320fc4055808f01260a1418780bd049e0e7205ec24f1735024e10b828500820c3c60c80ab19220ecc1d5809316e1023e0f882571922306401f8077197e0e8410b858f005a0d0c02080710ca215a418c83f1061e02ac0678151011e02f40a08192817b00b40f882570686010401f80710779023e01f80af011e30640558041017a05045e2824f874a093c2cf88d4817b04640a48b31168612f405e851b13c9064e0c983b314ba0ac2067c1f104ae00fc0578077197e0e841a180710ca215a4204802d003e18e418e80cf07e5102601f8071005a35721fdcbe107662fa21f9cb3707662ce21f8c02d03e2095c1a1803f00e2125402083bd80ee32fc32883a10ad202ac1de831986320eec6c143ef8ed214ea1d0c1f104ae0d0c01f8077197e0104038802d0741024e5e18b991646050404943ed82a625b21edc07b16a20dea1ecc63d0c7e29b21ebcbf509050ac6158888e87970f2c246848917a10f2e5e9848b17a90f164d48a11066e231a1dec31d02910eee31c83b988ca007a1dbc9af145a0cdc46643b190b221d419b888e8437086c2a489a48127024c5a543ab8c2a0e9612788d2874307c461b891104350e765b9809316490e1606280f8870711ec6104381807610a46a2437f80f201d428b437584e60a4a1b7c46501a10d760278e76869b141c4bd434b8aa625321a3c1831a8d0d0e01f8077046d0c760168c12863700045a4828716990c5e1bb8e030a890b6e31c830d018a007a167c48709122de2166cc9d08050b2e1658a530bbe2502165c5dd0bb62492164c9891282174c54d42c7893e11742808c9685870bec67842c18db61c641a5862917f50afe12f8c168577166446642b38b4a2162158c8590b42223206cc203003d035e15885b701b2035c4bb42b19082201c06e8818830329ac392863f071210dc25581550a4a060470f42ad89e621ba153c87f09f63caa151c7ef0543219c3fd833f111d0a7e548892f15250a7649489f4853711d46fb81a8852f37dc18442959cba20ac29d428b88ba141c24740978a0210dc04b41fb893207ea144c6491ae509fe2e68b1c8497007446141f786ca092a09ac135187106460fb89f680c7064403141878bba061a134c65f08d5096e31f8e0c84b3109c70d425389ee0fca128c6410f89093632089668497177414441598832056207bc0f70fc5091617c8db2848725f450e423d814a395a118c3fd072908b626f8c24844f18bc63c409b813625441dc83b107562b9204dc09b044e0f141de8ae8844f2f5c1e58ae28137026c5ec422589ea04a2111c5210462134a110c4611945087e28283ac843314141b68ca483fb140c1d641fb89e63a3a0fcc63f1aa507be076814e83db12ec62d41e189e2054c3d140a98c7e02a20eac1bd02e5026e04d8bdc83a7037436641d192c2070e4da8333147106e60dc8aa10bce2a8a0dcc5e30bca2a7a0dac5cf149506be1b4805509fa2ffc14541ad87c22f2423280f4835731dc07c41a985d60d7c18441a789ee0fea003c32706520ae400341a5837a0df20d0c3d3069a16c20cfc4f309560e3476e419d806a18cc6b740db8c8213cc25780db033a190427980db0da106763148d52831313d44c84179857a07140cb842f06f6059428c417789d6127c280875e82df218c1b0887a82ab18fc6c9413182de05d40df84e0825f200c09780d901ba205a097c83f01ae25ca08fc5b30dba0d2208dc4d118560d5208ac2ef1135018e0528062820b140c3c741039492177c49b4101953203fc2cc858d152d03fe54c8a9d0aaa2a6447f40cd8aa600d2065c01d043103262e78892818f042c17b8eaa817317cc3e340b58bee3442056c4fb1aa502a627d80d91aa502860508b6b02462b2a050c12d02422afa04ec6411d21026e4a883c115d502665528188812f13bc2e883d30d9e2cb2004c031001101be097813080db0f4444c406b86d2177c163406986d2177c02a84fd0fd1011e17b804680af05841ad828f0325012613182ed06da0d841a440479ab627145c08d62808b071428b403b84e6172201bc01f0aa609e401ac3e10b9100ae5ac84fb09ee29a2014c401080a009e0548c9c804b18fc4e640158c6a18b4192400f90360db4410400d8952182421485c880170f7c69e400983e2007a000c001012d001e0fe823880030034153800700023364588400780022c4429a8b010f3600b4003855d0ae22bf414c8245001e00045888535160215c457e82450532002c0578b0b0c2a0052000c009000215742b08afd197e01dc01f400d9616002460a4001800201e40054001801a369c006879b000202b467181b515f900363cd8001001a2bf40128b01015a338a012c00d15fa07c460f8afb004e2c3c0128b0303460edc585840f0c220b042f08009161618743d0879f0141009630882c10bc200243cd8c1f15f60ae43fc8237161618746a18677081e0092013c61105821e6c2f08009183e2bec0168001083606943318b030572023411b80af0cee2c2c30e80258f42))) (q (q (ReplayFast.packedGroup 6 0x28844f88367030204be2ef82111229043628b83e71a8d028e1c980aa80070e4c15d81eb040e0a6c1d380050146053c0f28b19000606ec08680bf042604bc67b82a2825f1e6c16a85c080070aec0f5800501460e4c0a7815903ca2c6410980fb0006049c01e8c1904ae11241bf861d044e1a046b3812e85371e6c00f412f867e163409741eb81460e4c0f5834118a907ae2d2858d101905661c88d9b1771053e26280a3857600143cd85bb097a106c0518207003e04240a7814b029200e412b8e83044e03420a7c2bb0b7612f405185bf0f36081c00f810904260e4c1d383870f0e001406983851d360acc01c8c1904ae0c8c1b581590c3a178420684e3029d056615d85bf0f36028c103801f02120acc12b8323183204f401c80050b76084c74d838501a6084425e8393074e0e1c3c383f90886139c02284b903d631245e08c2b02b21e1c14d4159972e2f845f38bb1178e2eec5f58b4102b10a6e05e8845123e0a6c4e842b3857616ec25e8393074e2e3405182bb0b7612f42df879b040e007c084814d07260e9c00282131d360e143c383f90a5e139c2c681b1123e28820a7c1eb07f619ac45888448157169462a40a38f360aec2df8393074e16ec3c384bd000a156405181090216102c00f80f903e6082c0a78c15007e02ac6588c190c3a1a0401a87b50fde0aca0a7c4bd0f36053c27485c18b122e32051c79b0836170405182d981c2102a051c5c10b7606ac74d820b05b205342d8803f01463064047861d00ee01d419182930d0209cc1bd42d98f3613a411c8323036e34c40f385891ada0b6471e45c1829602ac0a445bf857616ec25e879b0ab618d431685bf0422121c09981090456023c0a68327029631f40db8589080d16fe1c982bb0ab618b431a86330f36121c08480068b771e6c2dcc391019e156c2a684ae8b131124221808c87270aec3cd86510a9216e415d86a507260aec35285490ca200143cd8391097a1e1c2bd841b04aa08cc04783bb0a1e24d46c185bb03ca16245d185a5101116f603c808903cd16ee15d86a50f3619442a4857b0466007c20d8391097a023c62083bb1b06052a2dcc57b04661682136c26d1061117e2c68a268863117c21845b786fe0b3215dc58d0b320aec513416f82de0d8c1b48906867f0cfc5af45b1982a053219fc843067e02f22d7c4610c711686204848a8b1f19643b3458998421ff442144b986e20dcc046432986520bbc08880bf0619129625284b9101515ce204856c8aa315442b9457d8a2e06fc27345738c6615b62578480895b0ee427042bb895a169415d452b8b3220ba256c22f0ca215b429584ac8ae3166450544ad8b3212b22b6c22f0ca204cc3cd856b899e091400f456988c233822b3ca1f141628a44438913197224cc617452b85de14ac19283291afe07046648902855b13ec15641ef83ba07ba2b2c0c102e9158e2cc85268ac3177477b41af8bbe06ba2afc0e9003d02a622c80a887db13c41f645578ca208bc08a813385f604ca29ac45903f61db431582890a7a32f2073c0e7003d14ae10782f70f361944117832919320b82293c59f145514961788c3f18c2148606080f485830bc46b6816107e5054e0b282f1005e0b6c0e2854480430d8c1b680210a06054c160876688d31cc4234429181e20a4228fc05f032d14762818e3a8a3303bc70b429185221202289c9591b2d026602a8098889f01dc227424f849e0c8a288c48308c61342274c077183513661ca848489a7017c0cc81611bd21346104801e822f053c0a581d7022d0a460788290899f18cc12a44b18c662d4a1ebc1bd17e500b601683d686bb00b41ae43bb805a0eea1dcc02d07710d2e016834a81b300b406c44af805a253218bc02d062d126e0168f1a891f00b472c4115805a045205ac02d016912360168c52891700b46cc4489805a313a243c02d1a9d11ae0168aae88ab00b475c4453805a2442225c02d0cfd11160168b5c824b00b4092443b805a33ca213c02d1b51108e0168eee85e700b4179441d805a10ea20dc02d1ab910660168e02882f00b45f14415805a38aa209c02d1b85076601681d8882300b433e440d805a308a205c02d18150236016808c881300b45fa43f3863a35121f8c49716690f2e2a08dae877b017c2da819907a213621d5c05f03310e96336804482f700b46b7816b1ace0f842228455089205ec05a82770b8d0e861398d5500750e7631b89c4869b10bc28b43439ace2ecc31983e1006a286c272401f805a007a01bc02d072a35bc0b68036863b00b42b6431981c20b860168d0085b700b473e8d5b04de0ee2158c35302e50a5e0168d6484b702fc088424f9a6a0442041c3af1751020622c81f880e7116412d403387962dfa018c4fb049d00be178898a805b1f7c01687a51dbe00bc01880330fb629142c48a0f0fa100b60408033010601cc018802d041e0b8412e41e982422b0a040c033010601cc018802d0f2e0b8c12440338fbe1ecc04087df006600c471785990f990206318808100e600bc016866d0f720a5c3bd81e9098a01ba14bc08100e600bc0168da103ce1abc0a642719c8218cc6b3424f89361faa10dc3cb16f9086613c835a842f09cc6b683590c6a0bdc0e287611a89064e327821882f7110c2248aae819f0e44563409386ce024a000c00102fe05f45a14001800205ec58f40bd922e) (ReplayFast.packedGroup 6 0x126e25b849f108d123642684a714f51226131892a88bf10dc52c43ef983a0c32032c0651b220fba1edc0ed07b507ae32d81ea88ab13cc4d642379bfa39540698236889f013c02587a9052510b6002866e877b112c1de801e885737d43f2441f8fce082c2048bb8882b1f9c206c01517710f6e0ee8db1097613621ecc2f306190f5e23088dd1cbd0ef60b083d7062d0ec663d895917250e4e21d8c44870b2d3c50f42c196a20b021b9c0f109a507be25d81ee85b7385416d428b8c920a2a158c1bd05610cfe31d83d8844713ac111406b89fa01aa0d0c5d10341015e17f805686732d842444319863228fa129c5df04a50cb65b0848c86333c2c25a892685bb01f41ed42bb861a0a96102855e852f17844ba4237870e0ef20f0c5e3051106d6229801d05c1069622e850703c1061618c8c6082d706f43b04167971e2e4c0ae883b0119053e0b5814f09ca18dc5c0414f82d6139a08bc9b106662572086c16d1af5041e0b6892c820b081406ac2f3052e0c3205ec9cb034a30fa049c1b5126628a2024c09310b62362000c049017a084c2c685a50002233a05ec5990002117a056c161089606641ad819501a2016429b8683082902761c4815480931634000895d00021634001832c806326d419c8834800300c400083930b3e000400181d08063166429380018002000c0c2833f000319b432b804900621e6c15d800100061882000c0490062152406a879b00060004646809d0426083408683a3020a053c2fd8b64813b000c024854900620354002863b0ade02b404e8333070a21a405e86fd0e4a1c040c48928813b1e6c0248549006200043528c8d070e035400285a5000618ec04e820704ae12bc2048107022e022c5b28a76822f1e6c0188c8d04ae081c2578409020e152406a8003020a17ec15280a70119041e0b38106820b0e8c3cd878b1e2219e433287f508a900063cd804900621a942a480d5000a1694001816f0002084c10684090c8a04341d18105046e1784001863b022e291c4c18762846f1e2c788844f046d043604585f905ba08dc30e841f0af104163e1857d09c1027645e88ad10ae166c45d40018092001435283870062152406a80030c7600041998701125223c42cd886680031e6c024800306ee001435280310a92035403383870b4a18ec45c8207015a12bc43a8001011216f40b98b1511a21c042cd89288003000c02480050062152406a8875015a191403383a3021a178430b870109ee027400081c9020a26aa000c15100020ecc52e409d89ee252447c8a47133e02744d9410d80620e8c352854901aa00140b783871e2210cc001863b021a291c4c18ad90ebd02b63528461015a17e41b984e1084210ac78843739dea3be478840ad8f8602b215dc20d05670bcc2af830c821b240471389ba815b118427084e7037e0432024c66d015a00442cc800315660dcc4898a29143e282c4e98cb9198a0122156c6e90ecd02b633682ad015a166415d40ad800600c42cc863b18b22acc2b34031856600c405683938b4a167c10988d2856700c4001859f03a100c6056800300620616108821512f100c60568031000620cc109814d8b4a2312018c6570061024e27d84f310b900c605680930426001400183b10b4a05343368030829f2e4c61f81bd0fe905361b488ae8063000c05680050126084c1d884fb041a1a941c3803105e2318461f80d302a203046dc8475097a03d438686a7030a07242d8814d029e00fc4e08b928063000c05680050126084c1d884fb0b4a1954352838706ee358425e83c508b200c459a870317f2346408b8bb5197216ac47241179a32199a049c66d012602b4002800312f2188410384bd022e30fc17f829a822f36e474d812e8127195c056866d000a1a941c3800301260ccc4af870111e2382c4a5409381260acc2b78b3508b226a2049c1170ba6024a1c2c33311e50ace27d8876812726844af809310f1045e47b88ef10c2024e1758092815b158c32b80ac81d70ce441740ad867e166415d8599055a03ac63187ed18c2034c31d8571122628a444384590ba60da405640eb8b320ab41b980030c8a18ec3f682b31b4203ac33682e70c620bd425e8117011e15c429a8a1e85671fb40018ab30c76244c51489d30566221a1b9c003135d0cfe15685990006083c1db42bb800626bc19c852a856713ec10042ad8b320aae00187aa8547123c2bb427d8316066a053c49b014d09b6222819a849f15242bd4017855a21ac27b896e802b118c12b40038b3e005c00182bb002a152c12a4017802e000a0f5c92f03d63c1a001c00304d9005e00a8003057619442a4822f0fb238bc00b842d14ae093c328822f0f3604cc12b426d8b1a28c212bc207003d06ee20481ba83d713fc50040158b4a000c2cf88d2800f156c067862d0c6a18cc00380bf0222021c0e08014800719b400141bb895e051a0becb2b172e05f45d141599bca33fc2e2414f84fa0aac74b40158a9a08e400a414b847233fc711414982160dcc19140a39a620c8a001c2bb0146084c00183930b1a09b2001c2bb0146081c002879b029e1024257841b003e0424068812f092a000a097c149029600e474140038726028c15d8003000a084c31d858d141a22244ae8a2113e2141427b8367086e04bc3af414f8576028c1c98003000a0aec10982bb0b1a224444489ff12ba)) (q (ReplayFast.packedGroup 6 0x2edc0f1828d02261ccc385847108ea116415d409980f6003c63880e518d901ee03d8b51030a090403d866d04260e2410782cb18c2034c0338098830318b431783b5027d01ee1c4807b0426083c547816f088e060433680fe888f28b41c5858514a9060644b8a2d0c7a0f6203dc07b041e084c0b7838905960404336818084f718f464d407b841e084c1c483bf01a6019c077807b059619b404c407b877e003c07780e900f60c741078205088e09ec03b8d1f1205111e114822b04f5060644b888f13ea28940c08a04851b0a3454d43f594fa29bc24b8a9087cb161454843d9985a044a04cc1e5112e028448c888f13ea026c04c43cf87ca171a1e6c5df0bb229621e1c651045e22720eac1d50645039607283c180f60b820adc0b50b8904fe768813f09c504460ad8c5680f701ec16e8c5702221f521dfcc6d001d0ed615e82b50b890e26001800e82b718cc0ad436993a213cc4e743618c7a204c42585dd0a390d0e12f815103390c6e4f488848143028448c43159b6e34346a3409b906e026c4474311906e28b44478919144a284404d83690ac10bd65b282f386aa21c41be42bb948613e453042a58782251c2ea89408403120431789bc82d3080448c40d182d20342146c9e104c6250203acd0b0b6d00f66588c11007a0a34201807500f20dfc23d8d9f07e90a366588c11080d0906109810084030d844eb400f801e1e6c08241ff96a204120f4c08b1469078e539848913b5073608281b594ca2d1a0aac74b02aa11a459a412b8f6e0f341d98aec821f1d9c33440eb81d6043c536400f801e1e6c0da4123877227f208ec2870032114a089c5851b962a7a087c389071a294a075c38b071a2902050c369111d026e0e68a248063315c05a831480272a442828a7c801f004c007803d0d1601d44e080af0062083c109866d072e044c087809b014203aa089c2f118c214842a2410f9932043a075c1ff077e2ddc0908b9c8137048c1204031801e00f403882bb001e00f403882f2801f003c1788c61079e084c10780130226026c07a80c1187e15141ab8b810d7606dc29d806f0cda12cc0db8a03068613640be80eb1092164c01841138136130a04ec0e916a2007a04dc00f18c22d44152400f801e01ec03881e3167e026c037877c8137003c03f801906ee01ec03881e3023a03d41d1847d167e0144025809b03d21014228400f841e0f6410984d3072e004c0958539002619b41bb811309a60ed4037800f0256004c04e844701ea327406084d909662c9a04ec12b0786134c1da816f002603d429680d3157a12cc04e412b8622044e26984c2813b0ddc05081130256048c420809d1071048e2cf8599109d0286559859914b5026e336801383ca026c0388b5105ba00f408e8013167e01fc03d81e50a2a048c08980a10f7a1efc3e041238eee1e243bc877300421e1208ecb3f00960134093800f162a1dca04dc20f0136134c29284d3013600040f28377089a0804186821305ce0bd4091803d19ee01d408784a30056047418d41238002128c25f812284030ddc00082011cc6023c251828d136d12fe1bb81e514b62b840968ba084030ddc00081e5076a01bc00784a30056204c411881f10a62aa4100444d89a612fa1dac30b07dd0ea6037883686370004007881310462144429863d163507fe5bd8121173d048e00088368137083c04d4113822604b40908ab482272d9c0918ac08137134c04d84c702260bcc18680f5018a03046b783ef04260794251850f03fe151403a86bb007a01bc421817d0ff507fe25184c701ea03040f2831b19ee0ed204dc21309a60e5c179830d097e03d406081ff0a8a01d4044867b013507fe269811305e60c341f780f5018a03046b781e503fe0c6a0f4c377075207a40074113842608142698397089a044c179801f061a030425184c700ce07941da854500ea0224332809b807a026a1dac377096e0ed4608806f001e2c9c3fd44b795ea2adc2f98c00876b0ed4047828d135e16144d8444d8426134c2268113098e0ed40ffc213007a023c4e084b6823b0c34318863718c2049c01e8c19011e01dc14681ff023a23e2089cc990225134e10282b281d72144075881c896f1234262828d136e26d42c989ae86370ddc24684c500de003c18d43cf9a0e335c1ab431b8a1e210c5ea41f9932e07e2143c1db003d09ee13d800c825704ac27d84ed0ffd047618d811d16262dd41438b6e87931f2427143c3878617642eb85d512410f0e1e1893f0bbe29421e1c5db0bba248a1e0c5d90bba2a7206ac20901a90ed61cb831083d312dc0f443af86d201546e9431186220f3c1e183c915c90ea61da83a9075e0f045e743b5979a2b6c1da8bca896b36dc66c8d68878f325425a8ab086230c441df83c715dd129e2f98ab70a262bd21d4cadd07522b7a120c8550b2a21420f4cac503d2048455d8ab88107020c12084d315ae28bc1d48ad4894b1294253448d96321232006c00d0b89136640288010b26201a18ac5c50b8e014418e431197b60f34573428f851e0d6a146c28d062a0c445be428d96da2e92041c08309b106961b181a480470a34011409b8746026a194c2ef0ca20ca226ccad3159e0ea456844d3848e020e04183c1076a2e9a041c083175912de09184b7139107a60f489c8896f0f041d78b86894f203c25388de896b11f41ec448d891a) (ReplayFast.packedGroup 6 0x25a4287855508fa07cc1c485c507fa178430c825d027a04d4191836b03aa1774432893d1262127c0be40c7800602dc0af8125159a25a4007856f0c7a155406382c90eaa2fe414f856f0c7a25a42aa82c90eb61ca43a58731159a28dc6e58387090a125476440c7816e049409d81410c5e118c20480c702e2310a0a0c66f027602dc092800f0906120424a819105ee000c5668969001e155431c8643043a07cc11485c50292178405a835500720dac18f814503aa07242ee8965127904860ad80b504ee04842e1413b824a19bc00180b7027618cc204822903e6298c11383b10b8904ee007841b0aaa1204024862d0c8604ec114821c8277003c4b4850f027e007c0ba81f30b8a178430c825d0072050c09d8031038e0dac0a081d58ade18f45c541418bba246209fc10903aa0b0a092c0130cde000c05b815f03ae1e4413681250aaa0b2431e800f0ade1d2c39880e308c20a1c11481131b2a04dc0a0832305aa04fa089c387022509b6230834b037d075e2308013000602dc0af800f0ade18f42aa8d85070e075c31681bf059209563c883d8824b003c59e8347003e0dfc1148149024a342c11682cc837f359c72080351ade0dfc0df835c83af003c2b4415f801e133c0eb848303220952009c0b700061554165800f02be075c13688970ade18f42aa875b0e520f941ca8d95092a161400941d781c615aa0afc55500060b2c05b800f0ade057c0eb826d8ade05de31e858502ee2a420ebc8970c7a362c6c28495070e1d2c3ad87310e520f94690801282bf15541ca84cf0905049623083c8816f057c05b80ed1b62075c02f866f05ae3864101812508460dec168826d0506162470e40b7816e057a0f5c5550729057e0f580ed0aaa000c16585dd1262003c31e8989054a23d449e827d0a0a0e9c4a1853f073e057c287893716ae0c14163415f9b0a11840c8815e82ef2a2452a8a7d086e05da0f5c003064207ac2c283c683d711340078df101da07ac56684470799113613e83e4888f03b431e84eb0e960fac3aa87310e4a1c5c3128c0707a20e14242849504450e160078555070e064410e825503e6172408941eb801e37c431e85551b0a11842b48385070e0644328803502261cb43988bf90e6a07ac3a543cd8b0a09f454443218006003c6f880ed0c7a155419084db0e961d5439886250aaa1c5c001832109b62b340768a3d02a2135450e401394aa004c0c443c784fa250a024c0490c7107ae51b81eb1465057e7208d6f1ace17d42fb815f06fe11aa024c55300910c860768320878308bc48642a38ca208bc1514379933a0de213ec651045e0954099848e83df0774076827d03dd02be648803f015e101a119c651097615442bd82330ae50efe1378dba876b0e5c2da42d184560b4412e40b781da02da190c3951b0902de2aa82030641012605b801f045604ca00bc049067a005a1d8c10b195d0c861ca802c836708bc328813301b105ce204856d016e0c8400f84af058605142de8ddb0366359c0b940b78812007c17d810901c602dc161439989f227ea17cc01d05f208a45424389843a07cc67d438583e608721bdc141028636c21bcc9f909d627ea1a6cd710c660d321b1c16101be06521b0c5c504f2007a1a6c3e11c822ecc0a7834c86830f84604429b84e6350414d8358865709cc179417b8a7e0b1a01bc03702f50ca605a85c6864b09cc3e385ff05e50c6e4668341105d0c462a7848a85c3255419989a885bb155418d42bb801e0ec2003c391000d09b66f4826c82a72d440a9407180e212b2054c49d015106b60d68ce085670cac4fa421f8c92087a14ac0c105290a6e026841883ef097c0fb4291858a06ba146c5e10f390906467833d12b9084e1cf8b28841f36546c284af0989081650a8960815b10642118409003e11f405641ff84f204920fcc1bf0119078e668819a839b231419b89a6804322844ee8021138d03d607a88d4835b003c6824185946e174c48c405590be235c02a88b2825b0de45c840f581ea28e2090c3df011904764fa8a3707a62872082c9e9114503fe1e3829081eb0b1448c40eb84be0f4464040e98c66170a062c209056502762048146807b0f3449285d7128d003e01e809d16a20bc4007822f121a31b405f82e0813b00f400782ef0ca208bc486832503820b741bd808b057a02742588556813b0bbc4868651064a0704194407b911e0d8c4eb403d807a2d44082800f007a083c63682f116a203a401e8b51030a003c120807b007a19b4107820518da02743c383890142084c17880f507de07942608521018a0d5c6b7836b0a1e2b345c48ba3070a04842398361109903a661f80c105c1039674585cf1d7900f601e8389042603fc33681cc8133342c201403d807a0904107816f071203a41df80d3040a084c19f82c90cda00ac3c387470eaa04b43838717023a026407581f901c904b619f802b062103a601e824100f60e241df82050cda1e1c07480e1053503a60d681e50982143c566809b174500f61208205077e03a401e866d050d00f61df820503c6090403d866d01de083c1c481e5091a131401e850f159a2e8c2af8af3025a1e320f1c00f077e03bc07483c081d7227c4508dad114d03965308a670f0629a204cc9db13ba36b44ef407b80f607fc04c800f041e01ec6b08c6d01a6084c4878c7107120e6407584b30986)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7440a839f01ba020c502818508c20e4413684828107141437e891b08da329438881cf03960aa42f68c6f0862124a02ec96301ae052401e805d000a08fc566850f097a1e1c46581ab16bd017606b8149000a048401e86410026050c079823f159a143c48c887300920acc1c886a5015e28cc1d3839f00ba2bb42a5813b048e2eba02ec23f072202bc5038ccd130a009c041403d807a050c009805d11da23a4002812480bb004c0a180f309e602dc0a48005112e017401540b7953a02dc02e8a7481e703cc452800510f900f601e8962811b31446d6403d807a2352024c49f0bbe11da01ec049011a0524042803c813708bc127403d8292050c01e8005123212f43c3809b0242190408180fb05ee081c086801e82070e9c103800501f6284408181090876048a081c4bd0f0e1414081843307f62e34635815e8207141411d8a050ba638b454f40fb827e31d201ec7870c82251c540803d14ea0d940fd876d0eb60a240a0877481af050c51c408d809211840a4808d092a123462d8102811b01240a4805d0c82050c01e8005040e0484107838701ae023428289311486166c450408d811a2a3c4fa80d1886e1d7a046c461040e007c084841b095e03441b78b3d126a0c5409b8bc103020f8c26f83230456023c046812b0166051206bc919104a166c150403d8c82251c5408365007901761c88207041d00f602e803d0475012602489628137079406b80fb01362d12067c3870445012646a81431be201240a480cf092a127c54080050f0e040e103801f081212bc084812f0585033e337820702b2056c49b81030ba6033c545801f07860424566815482b7140c0ad82070836007c08483c102ab143c25e83a708e605540d88433075a0dac0afc08f0645056e1038005081212bc067801f05862a3c08483c3096a22d428782b10646023c0a285bd0eb204aa0acca1d0c821bf439282070a061d7c0c4843313ea106c00f81090782033c0aac50f097a0e9c1fd40cf895e033a0a4c013145901260a18a390936004c51680050542287428189190092177c4128149098e035c07d850f16bd01263208049106d0526262840c8287183433741418bc2152c72040dd895614140fd80311c5a1db43888713087e10d41448cb90e0a1c9c2f78dad0a46037426e413f8a9606fc2328256827b0dac0fe400998ee002209dc1f102b104de2a5841b0b5d02a6407885f11be02a446d40138026000c2ce88d4826b18f411241338ede32e2092c8e709ee217a090caad04c103de71f8c45070e0f442a340db86ca036a02bc5e31c5101261b381a6807319d43814013801e004c07b80390cda000c0078013009200e44cd8df10226275c0858a3705ee0b5c5128057146604840924057801e044c4eb82f71be20b5c4cd8651045e283c2848c730382255c12d8057150904962a085e7125e1d9c39b858304be0d6c70c815102ca209426b8a1c824313fc28182db1439042e17b810b1ad9044e1af89628217058406c407980f20f7c22082cc81e72a542758a8c816f2a5427a8a588093012400180b70b0a28ca05bc039016e0f0c001800f002628dc2e780c70c7a1d1c395870712c603cc426819f108103ce5028dfb1421031e0638a04816f003c00984c50ca20be42048481016e108c07940b785f602fc1e040138026000c3f14013802601263368039800626e2009c003001e004c024866f022637c416b865d0aaa12f43c380b700721c2451987311a4104062c78288818f13cc512404980920e3409040498006004c33780490aaa12f43c382d700720f9400180130cde01245028555097a1e1c16b80391466031c0808a10818f13cc1f24039823208fc2ae8651045e31cc0998039054617e42fd808d072e042c0a48bab177e2e141918299191e3b445ca40a785ee3502024c0130cde04840078003018e0f0c1f2878709e6029c27980490bba0404498404989e60122053c9430bba029a063c7870aaa0b24024802b09e600444c78a7b1526031c4ef41218026000c5024113871a2812080c4ab0c8e0e7c2828b32818f0bac3248268816f2894502865f016e35243f5897e816f0c1c78140a78c7a0fd40aa40498c7a0552018c4ab08b214146374013802619b4009855504660402009c013009200c202ecbed08be2a52024c0e301b100c600980490062004c0d98387016e003c001805d0b9e28da02ec99b0c7a0952018c0a7002619bc16b80b70aaa012420d805d0062080c00f8409027e08ac047817280bb0a6c1398d6d06ea06f402e8231065100c62308031037d029e00981b3016e003c001899b014e0b740638d8502ed031e44b863d05ba1d2c3988112814f004c33781b3016e003c001899b05ae18f40f58d85018e029c0bb40c785ee09cc1ad83750f6a08f47328144814f176c5218a4f12d6276452a8a4905d605ea024c48308c60362018c62d0091004e00980b7001e15bc001863d0aaa057c33781250a1e25a406380d300620b243a58731014e060c1c28028814f25a42b7863d0aaa0b243a38c4d159a258c18481a90c46278c2364031818e038c3378013069600c41b085f5095e08a40a480a7024100c6063834b01c60494009866f000602dc00f8229026a298c11381f31afe042c018413581c6007c114841b06960124321813508fe04dc1918d7f193a101c30d81de826b08a40078565159a) (ReplayFast.packedGroup 6 0x90a05ac5df07ed026638287190259022e2e88df880eb000c380407185a60422022c64106ca17643ad403f83ba019a01bc003053900a601480d90cda04bc1f08071029e01d2014c029006e03643368044805300dc06c866d025e000c01483e1007e0bc464e8077017900fe00082f1002e003c20384490c3600fc007824911a9011609780b5005100de06c866d03b602642308391083200dc08181070222011408a80171cc20bd45c9808b019b0af43c540458222041c33681db013203642308391006e10640228d4707ba1b9c08d861d0006398400940458cda076c06c8419025e01140664111811a041e06c866d03b602642308391006e1064097800f068e02d4066cb8100e9026606c866d025e02641f08071019a2fbc2db40998cda076c04c80d90206095c1cb40cd8cda076c1f080cd029e100c13b85888207007408340b58cda060c022c1db0089026633680d9016a04bc0ed837f193a0264022c3e107ba08b4022841906ad02660a78098816b040c038c66d03b60f840668271029e09e403880b48207040c19f866d018e0e1c06c812f00020284164874b0e6203cc6e58a3682073bec33681db08160232066c111033a033408140d98cda05040ed813f01b2052c02f814917ee04aa0a5c1410116053c001837d065905262738637177a0ee20a0c14101b2137c0288c43003d050606c83dd003a0e9419c40d99c2a3bec06c84d1011904fe0a7840313d604242c4411f873a0d6a08cc003136d02ee08c8066813f19242828459092e18fc77b808104761d6c2368ca50346027c38a840f055202ec248408584c6047c58d4067810a019a09eca07193a3a74014413b8006074209cc63d0bba301a096c45b046d04ae2be850e81f30bfc6b68c9c81ab0c2c07c40c781aa000406340d58256035414282a7025a04bc1bc412d86f204b4095836901bf0f8432f836d01be178413885c709fe097c6328cc5165d04b6001812c823f178c32d865f0692047c36f861f0ede3672091c16504e6048a06ac0c701aa13cc0018833001e073206ac90b054e000c38081b501a904de62e805f1be604dc1048392826f110c22484b902cd04be1a68010825b11544d3412b93ce0e644f6412583d2011206fc64b0cbe0db433387670db62cbc1a18cb481bb037c6d8851f0182013406e40df824a0774002827500be037406f81e2824b08540334123842e39f2078c0f10a210486736861907e5044e1788161051e37ca086c00303d104261358292820705b400f410188ba093207ec63d052103ee2818ea3051a11b207ac32b1a820af4160405580aa2bd2079c003076d038632485e310210216007808481af0bc4179401385e2004a05bc003106500ae015821a8163000c1708a108153132428740a3838a104a04dc00306ed023e0018978811b000c5094085800604b2033c0030a190156002804983e608740078e60807735b431a803a808319041b3874a807303b40ee819a806703b459d403186a236fa015c2cf0065005e007895905e60ae45c9401385e60abc5c9400981620b8a003c0771a39000e3cd80030ca202142a4800905de1a9410683bb126a0e0c18640038012000c63884270025000e0018009010a0854003800f0062005c33682df01ea235469584a903722a9c2d1809a802f02140048017001e0854003802b0072038424387ce8063005c01580d3006100e603384b3098601041d38055009100ae0048085002e08342af4007800600240428017041a001c10a82d9005500c65028a2514662844046803080570bbc00783ef0986010401c866d05be00ac46a80f30491001e00780ef000d015641b8a3305022842024c8eb11be01542528212807307941d4402b82de246451c85d90b4602a200bcc6d0011004e0078013063628b2004c0b70146005c04781210932004c01580b700921524004855b070e082c3248651083603741dd810902260c9c2838e5506d600e200bc0d70cda005a06bc0b70206162c07d408f8026005c01580b70092002410581ba802f035c21680b701ae028c3c0810d011e005c09080fd0ca21a942a483870a0a19240808297166503f605b80a3021a023c081812108b2005c3c080310e221c142c688cb08dd023e06b8009011e152410585a0811f035c004820b016e035c3c080a30a0a040c326839f021a0024047841f056613d421b8189075a1c9c391836b0e262fe4249892f01fa3adc0a5832281473714508408f81ae02dc08688150f0211cc2dc84af056613d421b801f0836042404780f30245023e051808e824720540848b3d064604f4089412187aa2812089cddf143904363c08a09093e2842081c241146503ee1028a3881e737944368354814713a409c82390145023e0a28ea5011e35fc191402b816e205200bc01700550376105801e8093012451640d7816e004c0248148816f00241088084815f044c181894e810b000c0a44083807a07ba004c003001100f6076839116750026004803d0291002604180090cda28e42d180848137251c45581af14b10216475858b11d9020e004866d02920214519858b1471017615686668013000c0044049919a0cf44ad403d8ca2026c01e4009944a00244b1403d8ca224741274009807a035c0a480050f2208fc447812106760174187804914661944004824e8093190448c887300920acc32487430fc2)) (q (ReplayFast.packedGroup 6 0x52c04d80230062059408d8e7d06b63bd40e282f70fe900c603f803100c501fe011807f06b5026e04e803703a2220405b407f8352014c0a5809d0a8219b43f8836b05ce0bdc01a81db03be1dfc4844063806a06a4029814b013a001c33680c700460dac1ad815100c5014e003866d018e008c1b58b5105e20d6c10a8151013a014c0178035000603d40d4806392da00d40ed81b902fa073a029c023000e000c009c0130281001e003804f82aa05da003c029004619b4003804f02be147c70c844f0062186c03f404f809e052c04e404f8046013c0d48af50b0a07e2027c66d0b4e026a011c273004609cc0d4835304be19b406580a5029602740298035009e22540e880c916b617841e8861d029e3722027c053006a032c02740538cda097c13981a9019602940a5809d00c60d4c003805280c713244c1803703a220f2029c4c91306052c04e81a9032e014c0318036814b032c336827306a60ad4007800306fa07a40e2866502b200d40a480a482b30f9c27241498352132428183e90bd604360aa817a819719b41398353000e147c04d80b3801e04f40af8158814b05540d1409b805200d444181a9029604cc0e8809d0a86173c3a3870700ea027447d80b6809f09cc1a9804f04960522031c5410b9e0f4c045838b0df5001e0db80cb0136001c33681b700c6079c052829306ea097c1a9834f0166000c5aa40b38352052c04e85410b9e150c0e881f11d0e379a031cc5f01660ad41b880711c32018c0c68c43077902ce0338c5f016501fe03f8145188902ce0868444800f19b40db80b303ce07ec15a8e19000d07ee001837c833313fc1a381da82c7023c01a845d03f504ce0a58543035202742e7809703a200a4441874b0e62113c0ed850f0306301420084330266102423f84950ebe01d204bc14b089e025c02f81630052143c0c185b513d6334c0564163812e017c0a5844f035202742e78543015e000c3bf81eb00ce023403a80ed040614740cc801f02c600d2102c2210069025e0d4814b013a173c2a18003012e02bc01b81a7038e072404784f50325025e0a5809d036a071c04781a90716025c01a816507ad03562838da50fee2c5a000c00101a905de00081768043000401041278002049a0fec001106d07ee0008a8680b7000402d4119800204620fcc001146502be00080ae83eb000418141058002041208ec001023901ee000807a8143000405041f380020b720f8c0010f2105a6000816883d7000452d41e58002232a0efc0010941076e0008acc83b300046f841d7800226320eac00112e10746000899a81cb000407241cf800229820e6c001138d072e0008a7a839300044eb41c7800228920dfc001147106f600089be8373000452141b5800227d20d9c00114b106c60008a4e835f000445541ab8002258a0d4c001146d069e00089b683470004473419f800224aa0cec001127906460008918831300044d14185800224120c0c001111d05ee00088d682a70004498413d80022352090c3531da9047e3d680348087118401a400180060002016c043005904461d38c27156d019627080348073397c01a403381da15540ee8e8d097600e4019811f00c904262ed803681bf13b427c803501be00da083c66d027503ce1c6810681ab0c04516866d0157165409d4047980e3374236402f82ca3624017815305b609ac023850b03b228ec25c409d81e6003c06a408f821202c2000c0ab0b3e04ec04e8001015616340478111040e084455b85f3096e10ec61381210279023e04780ab8002003c2d2859f0156234a04ec59902f500ce25d81ed007207740198def07b618cc1188bef032a172404e853b04f209920bdc2ab001e03ca090cc3308323bec0b6833917020c5a07ac27306aa0bcc0f482bd079d02f6178817a80ff048407a807e806b02f40078155119100762a9801d04f20bf40b580350f2905f61c7893a82f736840334177801e23520bac58b0b3e28ca0b9c31309990266281809881b7177406d416f8e72029e22d825080b3016405382f7097235b41c08161063904861398120819f116c28180cf1ca902ae001800f094e02aa0b5c2fd0431059e0db88fc82bf08540a54145805209640c14117822e02da09bc00f016d027e09b809e824f049c0a2883682b7105433685bb098905560aa815982b20cdc2ce8a2c82ab056419b815512c608340ac83370fc6114c0ac8337066905662d2811882ab08fc08140c5818a063a0a6c42103f104f63528c0f1e21048606e8e1905ae048207bc63f1a1d026604c80f70e4a352a09bc7e1000604dc3dd87a7066e003c3cc41378fc2000c19987ba8267007409e40479b1209bc1dc80468197000c47e40c58dbe04ca00cc00f0032031406540f58cda04da01dc43b04e60e8401d816b0b8d01fe17880f480fb013c028807d00fe319a06ac2ab01aa26520a5c2110119052600f8419177905064e08f04827f0efc008405b81ca016c06e8774827b07d40f98795188504be16283ae825b107c01e812c8213003c084412d8722365409e411f8aaa00cc0ee803903da03b41ed83ff032a270c1328a5e8237059408f40f1992a03c208bc00f029a281208ac2fb0b2102d627e80b48223000c08b410980060f1206ac0031d51030e06180d4820f13b411a410380062f92018c1bd0061002e2fe800a81b310ac06340bd8006) (ReplayFast.packedGroup 6 0x1d5438b80fb038e015409e800f03560cc40fe81dd06c6095a02ac035007a045c31f84ed009600fc0df85d90eaa1c5c00181a7065e06ac06a808e80a700d401e811709da18fc03780510eaa2fe40d4803f037e03840474051801202f40ec403f800a004201ec01100120014337805100220014337803d00cd0046025809d0bba002405e81d90c7a01c401f8053006a1d6c38f80110062075c3378ab707a22fc4047403f80aa00fc0fc405580e219bc0048055002100fe038808b007e02742c3813c811701c43378009012a004401881ff15e9014e06380090022043406c805280e302f403840338066019a044c5e503f101be00481130125016e001818480a7027c0b580e71479012e0048190807f003c03a8009009600fc00787f1018e02dc0c88009002219bc0ec8095000a027401a80db03fa17743ad871f0e160fac392874708b6042406786330a7a0c7424b8251022a0732025c00f02a201d405b80090cde001404e800f03b200d40c885dd0a06009201ac09f006900fe00781aa806b025401f804b02d600d402c801e806b05ac004803501de14a429880cb032e06540c5801f017e0d8c03781fc809700240258eb501dd012e01f804b0012014c01a87af0a62065c02d841906b5016e73c8c4b0826105a029c0091d69012e3368009011202ac01a80f10c6e0f44064842508520d5c2a281a900b635ec1b5857f113207e201fc009002200fc06480f101de10bc074403f801200440b5844b0832007c1ad811f06fe028a01dc10d036a0f4c22e81a7038e0ba432785011a5d00362a085cf0c7a1d1c5ad83d3037a04040dc400980a619b404a803f02ba027c0b0803b0242022c0d480a706e2012c04b837500120b8c0cd831d07e600340bc83111cd611e407a40a7812a1d841f9408b807e00ec090836b013e05740af809d000623f470c808b0efe06d41e985e31b3a32142d4408b80a6018e33681be8077014c053803b08ae018a01dc053014e00fc0b0809f02a202540af809d01160d546dd863705ce0bdc3bf80ad027e00ec0d4413f8c7a1504397871b028102b602f80ad0a65022e029803f013e05740a880950cda057c04e825f04e606a40728541027e022c39e873b0e3e1dac5fe81b901c206ca09fc26f04d6017c20e80ad080d029e01f809f00a619b40af80a71a820d540d480e504d6077c09f414197fa06d209fc15f013a150401f809f02ba054402980950cda045c09f81a10de206d41e8841d1889029e029815f014d048e12881a681731dfc397845d011d00fe029803f0171022e2d9808b024502e60cb805302be0a3c053c2f100e300040d540538282057c04e80710352014c04f81f30cde001c1ac86f706ae097c31b86310c6a03bc01a83d11dea13fc50c8b6303f21cec0d385750ed6192c6c0407180a6027c1398359000e19ba029c0710286014c1398359000e06fa029c14100e2057c04e81a9014e001c5c7805301720f4c0da40b9971e06ac1ac825f0dee15045b181a702de045a053c143037d01c6038866e813313ac255809880e3054403881b500e20434003815f013a071c05c81a90a82051438d871d0e76022c12f8b9306aa06ac02982f7022e029c0d340b98a06001c05c83a10c2607e41e885e10c8e264c6ac414587a635643d881ca828301c4337413f8bc606fa096c2110205044e02d815f111503c604f80f080e3017c0038071012a0a6c09f812d02262e3c1c9815d0b1104b6003829b027e0254096805f00e205040a2818305fe18041c984110a3d050606e83b4825b001c14d8373026504961c6809c8247178c0d940218042072a08ec12b00c9046e0218480806300c40fc410d89d613bc0d8410b8bea03246b441098eaa1c5c07d8ea30c8e04161e88ab703f103e6021806481eb1324233403589c600d2078c4e5006903be273803481970f8401a40c987c600d2055c50b006902960b68034813f059401a405988ca00d2025c04b00b1026e25d812c812f3174085404d809a0532036c4f3013d018e0f6806680af001404e40538cda025a028c1ef00cd00a613f82e51b39008e3208367002e1984369800306ce27bc0d34017802e060427e8037002e060427e809a802f019c01181a9002e00a402881f10cb612ec096809d0a82014c01a8df508c2146470b8d95181206ec12283f907a21dfc14a8e5f09fe19b402b813a8047005c01481f100ce12ec1a08062802f07c4336802900a207c401182f10006019c00b84bb01de0802011c0290156008c04e405180da07c4336817500a1026e007810c80ff003c0bd406d83f200c4011802880c700d4029c4f1030101460d784fd036500be69e81f88053045c27d8180804716ec033401982aa04f2009c2eb05d20622003c051000e057c011866d002600a409982f106e621c41ad801902e1004e0018051000e057c04e863d0cda04940098199012e07441a381628027001c028815f013a06a4011866d16a20bc400980f1005e0d6c1c3803503b605446e5893b0e5a06c43e581b880a3008c57a81f902be00c62c2809c805b007402883fd003e00b406080f8800f014c00380230cda0dac0188c75013a042457a81f9013a14fc0638647036a045c1c7827b04ce0744396812317f2076c334403180a6001c011836b0352052c082809b006207e40d48063023a2262031c06d023500c600380530352))) (q (q (ReplayFast.packedGroup 6 0xec01180430012000400b800b013a064404787430a0a3784722818680770154180800100f6002400b809d000607243bf81eb0075006e33780098002003400d8007007a015402380f9184e0022023c66d0002006c003809d00a21754019403d8002006c0038d09001300240e44033813a18f40478181034a072200dc04f0066006c10e4033813a064400680670002028400b81bb000602c43bf81ab006601e42a983a30012072413c85c907a2032c22e8507027100ce2ee800d0142005c31e80390352003405880a1002e010c283803c8003000400680ff035500c60068033013900ae69487130515000600080110392023c0fa81c7008e0644014809d05d61924062802b0061011e0e3801103920034047805f000607ac06280670206097c07681e305ae386201bc193034d00b621b875c80170154006800b00ce03b4008800303d61dfc04e830103ea004c00080b1039201d465c80c50ece1b6c09a8771006e05441cf81f900560eac0c8402b8c7a1774131851d005a06a2005c00d009e02741cd80090392008c0c885dd035600ac02180b103a2019c00b863d0e8e313401c80750a0a011c0c383090a7e150406981f90352046c005849501a200da023c09d0c7a013c0e88017001a0e6c00481c9004606442ee800303561d1c3138629024500e631e8747189a12ec0a3847f01a60e1c03f83088057003402780b10a0e11741cd80090392008c0c881d100061dfc00b809d0302069c17485dd0c7a1d2c3a3813908da1e8c0238c030d8631341e885e1035214f418485cb02fe07da004c04f0162000c1a281eb00120fb40c0400980060d141bb81eb001a013c05881d10efe019c00b809d007612ec00484ff007234e40154009800607ac3bf810f001a010c033814701c6002402781d100061dfc00b809d0c7a012c0948036809718f406581a90b9e00f62658106807702c403a8cb90ece1b6c09a81ab006e1dc40a8800d008618f401c80ef09fe032c65285cf035100be27582048017002c017401f87a2007c0d4402f8086032c0958027819603e2012c08718d1007e2f085e5005d003600f8017001a01540ea81170602009a00fc003006a015418080b7001a007c02a83010096004c0e481eb0076190418081bf034e064404281a901be192c0128089171500ee0f5801f03920154180804b0c8200340df81a70c9600ec0da84f901ee2e2c36f85e10bc617940c781a9057e07e201dc0dd0002007c33740258c961d545c586d90bc2178c0128b2e805b032c2a78d3d0b92178412f805c804b0afc0d4401f8cda003402787f1022e007c05781c9018e071c05d8025011d007e0278117003e003400381d9011e116433680c707e2071a00fc04f022e007c0c8814b024900a600181ea803f013c0d58365022e003400f8017004f079404781570101007e00f8116804b064c036401f871a015a00cc58700d60414029400d801a055400c815f013a176c01e401982aa06442ef803c801b00a40d5800d004a0d1400181eb003e006404e85cf035201d405b80270302024405840298166003600f8025001a006404e85cf0352177432d819f063206741c68029156e07e429f8647005a01cc0a9402d85da016a014c3d10a8e032a012c00d0cda006404e85dd0cb600940cf8319033a0e340a984590fd61414381800317f21c3c0c281731971009e04c805f01963822012c0070391006600c81a90ba600940a58190804b08540c8400d801a06fa00fc00d00c500660068019037d00760658d690a96172415b8071080a373c01a80268033152c619866d0f0e12f400c800f0ab6095c09b8387022201d4012801f0039009633680cb0216016408e401f8cb6075c1d985ac803b075c0548be0801b17640c885d5013a022c2ea812d0139002609880ee800f00740068009000e2e3c0528b9304de2d8400f400982be00a400e866d004601d40048181001202740d485cf0356009431e801703a21d1c3838117071a074a012c4ab016d008e00e800d0cda057c04e80290352173c31e8009002e010c01281ab03a204cc0e380370302023c01180d30902125423b4025803a001c5b08b9304de00345c780a5003d0036001804f001a05440af809d005206a42e7801d001206ac0e8802d0cda2a0c2818025016d00b60d5815f013a00a40d48541003a18f433681330076023a006c02903520074003815f013a002400b8b8f0dee0d640d581d104be00b43368133001900b600e8009002e057c04e80290352173c0038b8f03a218f43a3870703ca03cc05b4029803a001c14d401d800601944e0800902be00a4139807d013a00b4782801d0832007c6b68325018207e463081ab0b02070a016c02d00120182016c065001200a4016827306ea059c47e82af10e2070473480c3024d019614d8028805b01f420c827306563504438807711fa0af47828375005a171a014c003035206fc2f1815f013a1504072863d0012005c3bf8095001e06ac0e8818100821d543a3879308da1cec5fc83d109fe00a403786370172019204ac15f013a165c09e408b842a06aa03fc62704f501c6065840080df189c17386230051015602781aa80a719c40d44051860204ea025c0af0012076201fc74b0dfe094c0758068807b01fc01b403580a20044029854b007e000c01a803d022e13b431f8095009606fc0d385d90c96) (ReplayFast.packedGroup 4 0xdc003400b837e177c0d58641001a023c3cd800109fa010436186ff025e04f400581c70872019c05a84bb070e005423f400b8bbe13f43aa8bf90002078401f81a880130004006815b0119001e000800d00ce020c03a4001813a00042ca81be8003002404e863d011e00040da85db0016005c003807b005a19b40e3400b801a002400583db00cd002e0048007000206d404781c709ea1d0c21b8029043d002604e8001036a176c047863d001200440e481690016071c27a81930231002e01880098322027400081b50bb618f400b818101420024007813d01fa06fc1c580188013027400081b50012064405081ab013a00340c08017000206d42ed863d00d2097c005803900cd002e04e8001036a176c31e80170eaa1c5c006808f0c6e010c526850700663c8458b40098142005c2ed808f0c7a00b40e340018016027431e80010012008c02781d10026023c0e387430322177401540138006001c000804f03a206ac004802303ae02a400b800b013a18f43bf802103d60ddc009845d17a6006c1d38c27156e0f2c0d44023801a010c01d8023004a00f400182bb035a194c0248b9301ae07a40664025801a00ec01180430012000404980cb004e03bc1bf8025009a0b3201ec001001a00ec01180a1002e027431e86fd0e2200240d58075001a)) (q (ReplayFast.packedGroup 2 0x7c3d8400783b206ac320800d000606d40008391000a06fc0c885d90012146c0034009801a023c0e3843d0eba00bc00b4005800600240da4003835619040c8808f03b200042ef80030cda00140e380170059000e0c881d90016060400184f5000d000e0ec8191001606042ef81ab0c82023c01a81c90006) (ReplayFast.packedGroup 1 0xc0af80008007013c00181b5000a06fc0c885d9000200341c881ab0c82023c0ec8009000e005c02287550e3e2fe4005801d0136019a005c0e11446))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27180 : (runProg 6 (evenMask 217) (s27180,get4 s27180 0) p27180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h52 h63 h64 h66 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27180 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5613 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1971 u110 110) u118 118),(R Z2872 u127 127)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,(R (R Z5814 u107 107) u124 124),Z1074,Z1074⟩,(R (R Z2185 u110 110) u122 122),Z3376⟩,⟨⟨Z515,Z5215,Z515,Z515⟩,⟨Z1288,Z6890,Z1288,Z1288⟩,Z2402,Z3677⟩,⟨⟨Z663,Z5390,Z663,Z663⟩,⟨(R u1 Z1663 1),Z7265,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2667 52),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4813 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z5633 u32 32) u96 96),Z938,Z938⟩,(R u71 Z2012 71),(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z5027 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5866 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2248,Z3447⟩,⟨⟨(R u28 Z552 28),Z5262,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1387,Z6942,Z1387,Z1387⟩,(R Z2475 u64 64),Z3756⟩,⟨⟨(R u7 Z710 7),Z5427,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z7457,Z1791,Z1791⟩,(R u52 Z2684 52),Z4179⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4866 u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u28 Z975 28),(R Z5715 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2058,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z418 65),Z5111,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z6784,Z1182,Z1182⟩,(R (R Z2291 u107 107) u124 124),Z3525⟩,⟨⟨Z587,(R Z5301 u124 124),Z587,Z587⟩,⟨(R u28 Z1414 28),Z7075,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u57 Z2512 57),Z3824⟩,⟨⟨(R u71 Z748 71),Z5465,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1831 36),Z7713,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2764,Z4396⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4922,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1027,(R (R Z5759 u107 107) u124 124),Z1027,Z1027⟩,(R u121 Z2115 121),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z469,Z5167,Z469,Z469⟩,⟨(R Z1232 u96 96),Z6852,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2342 u110 110) u125 125),Z3609⟩,⟨⟨Z631,(R (R Z5349 u32 32) u96 96),Z631,Z631⟩,⟨(R u62 Z1509 62),Z7171,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u52 Z2620 52),Z3879⟩,⟨⟨Z802,(R Z5575 u124 124),Z802,Z802⟩,⟨Z1905,Z7827,Z1905,Z1905⟩,Z2825,(R (R (R Z4463 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4755 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z895 82),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u82 Z895 82),(R u82 Z895 82)⟩,Z1977,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z4986 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1101 u18 18),(R Z5830 u124 124),(R Z1101 u18 18),(R Z1101 u18 18)⟩,Z2196,Z3385⟩,⟨⟨Z522,(R (R Z5236 u32 32) u96 96),Z522,Z522⟩,⟨(R Z1313 u18 18),Z6895,(R Z1313 u18 18),(R Z1313 u18 18)⟩,(R u63 Z2415 63),Z3712⟩,⟨⟨Z678,(R Z5395 u124 124),Z678,Z678⟩,⟨(R u36 Z1723 36),Z7287,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u52 Z2671 52),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4829 u32 32) u96 96) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R (R Z5639 u32 32) u96 96),Z945,Z945⟩,(R u71 Z2019 71),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),(R Z5052 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z6585,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2252,Z3469⟩,⟨⟨(R u28 Z560 28),Z5273,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1391 u92 92),Z7018,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u128 Z2486 128),Z3762⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),Z7607,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2720,(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5730 u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z2072,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z427 65),(R (R Z5119 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1201,Z6789,Z1201,Z1201⟩,Z2295,Z3547⟩,⟨⟨(R Z595 u92 92),(R (R Z5314 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1469 u61 61),Z7114,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u121 Z2535 121),Z3837⟩,⟨⟨Z758,Z5481,Z758,Z758⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7729,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4941,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R Z5772 u124 124),Z1049,Z1049⟩,Z2145,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z476,(R Z5181 u124 124),Z476,Z476⟩,⟨(R u57 Z1239 57),Z6864,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2347 u125 125),Z3620⟩,⟨⟨Z638,Z5366,Z638,Z638⟩,⟨(R u62 Z1520 62),Z7198,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2652,Z3883⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5599 u32 32) u96 96) u107 107),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1921,Z7843,Z1921,Z1921⟩,(R u63 Z2839 63),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4771 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z903 82),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,(R u7 Z1990 7),(R u52 Z2885 52)⟩,⟨⟨(R u7 Z335 7),Z5002,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1114 82),(R Z5845 u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2212,Z3422⟩,⟨⟨(R Z541 u107 107),(R (R Z5240 u32 32) u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u28 Z1346 28),Z6900,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2449 u107 107),Z3718⟩,⟨⟨Z689,Z5404,Z689,Z689⟩,⟨Z1755,Z7366,Z1755,Z1755⟩,(R u52 (R u36 Z2676 36) 52),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4833 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R (R Z5644 u32 32) u96 96),Z954,Z954⟩,Z2024,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z368 71),Z5068,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z6744,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u36 Z2256 36),Z3500⟩,⟨⟨(R u28 Z566 28),(R (R Z5283 u107 107) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1397 28),Z7048,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u128 Z2490 128),Z3780⟩,⟨⟨(R u7 Z725 7),(R (R Z5438 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),Z7627,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R Z2740 u61 61),Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4892 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z989 52),Z5740,(R u52 Z989 52),(R u52 Z989 52)⟩,(R Z2079 u100 100),(R u121 Z3059 121)⟩,⟨⟨Z436,(R (R Z5123 u32 32) u96 96),Z436,Z436⟩,⟨Z1209,Z6811,Z1209,Z1209⟩,Z2313,Z3566⟩,⟨⟨Z599,(R (R Z5341 u32 32) u96 96),Z599,Z599⟩,⟨Z1485,Z7149,Z1485,Z1485⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨(R Z779 u32 32),(R (R Z5514 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,Z7778,Z1871,Z1871⟩,(R u62 Z2780 62),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4947,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z5783,Z1056,Z1056⟩,Z2160,Z3323⟩,⟨⟨Z485,(R (R Z5195 u32 32) u96 96),Z485,Z485⟩,⟨(R u121 Z1268 121),Z6875,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 Z2358 62),Z3649⟩,⟨⟨Z647,Z5376,Z647,Z647⟩,⟨Z1590,Z7241,Z1590,Z1590⟩,Z2658,Z3974⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5603 u32 32) u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z1945,Z2848,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4797 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R Z913 u66 66) 82),(R (R Z5628 u32 32) u96 96),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,(R u7 Z1996 7),(R u128 Z2913 128)⟩,⟨⟨(R u7 Z340 7),Z5013,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5855 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2244 36),Z3428⟩,⟨⟨Z546,(R (R (R Z5245 u32 32) u96 96) u124 124),Z546,Z546⟩,⟨Z1381,Z6928,Z1381,Z1381⟩,(R (R Z2453 u107 107) u127 127),Z3735⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5410 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),Z7437,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u52 (R u36 Z2680 36) 52),(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,(R Z4857 u124 124),Z184,Z184⟩,⟨Z966,(R (R (R Z5650 u32 32) u96 96) u124 124),Z966,Z966⟩,(R u36 Z2042 36),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z387,(R (R Z5089 u32 32) u96 96),Z387,Z387⟩,⟨(R u71 Z1172 71),Z6757,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u36 Z2262 36),Z3506⟩,⟨⟨Z579,Z5292,Z579,Z579⟩,⟨(R u28 Z1404 28),Z7063,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u128 Z2500 128),Z3805⟩,⟨⟨(R u71 Z740 71),Z5454,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1827 36),Z7681,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2745 u61 61),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,(R (R Z4908 u32 32) u96 96),Z287,Z287⟩,⟨Z1002,(R Z5750 u124 124),Z1002,Z1002⟩,(R u57 Z2086 57),(R u62 Z3190 62)⟩,⟨⟨Z453,Z5150,Z453,Z453⟩,⟨Z1224,Z6834,Z1224,Z1224⟩,(R Z2320 u61 61),Z3589⟩,⟨⟨Z625,(R (R Z5345 u32 32) u96 96),Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z7157,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u82 Z2596 82),Z3875⟩,⟨⟨Z788,(R Z5540 u124 124),Z788,Z788⟩,⟨Z1895,Z7799,Z1895,Z1895⟩,(R u62 Z2787 62),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4962,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,(R Z5796 u107 107),Z1067,Z1067⟩,Z2166,Z3353⟩,⟨⟨(R Z491 u66 66),(R (R Z5209 u32 32) u96 96),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1276 121),Z6885,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2365 62),Z3670⟩,⟨⟨Z652,(R Z5382 u107 107),Z652,Z652⟩,⟨(R (R Z1602 u96 96) u127 127),Z7258,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2662 u116 116),Z3996⟩,⟨⟨(R u65 Z849 65),(R (R Z5609 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1951,Z2857,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z891 82),(R (R Z5614 u32 32) u96 96),(R u82 Z891 82),(R u82 Z891 82)⟩,(R (R Z1974 u110 110) u118 118),(R Z2873 u127 127)⟩,⟨⟨(R u71 Z328 71),(R (R Z4983 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,Z5819,Z1075,Z1075⟩,(R (R Z2187 u110 110) u122 122),Z3378⟩,⟨⟨Z518,Z5218,Z518,Z518⟩,⟨(R u28 Z1289 28),Z6892,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u63 Z2404 63),Z3707⟩,⟨⟨Z664,Z5391,Z664,Z664⟩,⟨(R u1 Z1666 1),Z7267,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2668 52),Z4018⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4824 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5634 u32 32) u96 96),Z940,Z940⟩,(R u71 Z2013 71),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),Z5029,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5869 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2249,Z3449⟩,⟨⟨(R u28 Z554 28),Z5265,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1388 u92 92),Z6985,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2477 u64 64),Z3758⟩,⟨⟨(R u7 Z713 7),(R Z5429 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z7483,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,(R u52 (R u36 Z2685 36) 52),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4868 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5723 u107 107) u124 124),Z976,Z976⟩,Z2059,Z3018⟩,⟨⟨(R u65 Z421 65),(R (R Z5116 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1194,Z6785,Z1194,Z1194⟩,(R (R (R Z2292 u100 100) u107 107) u124 124),Z3531⟩,⟨⟨Z590,(R Z5305 u124 124),Z590,Z590⟩,⟨(R (R u28 Z1419 28) u32 32),Z7077,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u57 Z2518 57),Z3825⟩,⟨⟨(R u71 Z749 71),Z5466,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z7714,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4924 u32 32) u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1032,Z5761,Z1032,Z1032⟩,(R u121 Z2119 121),(R u63 Z3231 63)⟩,⟨⟨Z470,Z5168,Z470,Z470⟩,⟨(R Z1233 u96 96),Z6856,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2344 u110 110) u125 125),Z3610⟩,⟨⟨Z632,(R (R (R Z5350 u32 32) u96 96) u124 124),Z632,Z632⟩,⟨(R u62 Z1510 62),Z7179,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u52 Z2623 52),Z3880⟩,⟨⟨(R Z805 u96 96),(R Z5579 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1911,Z7831,Z1911,Z1911⟩,(R u63 Z2827 63),(R (R (R Z4464 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4759 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z897 82),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u82 Z897 82),(R u82 Z897 82)⟩,(R u7 Z1981 7),(R Z2877 u127 127)⟩,⟨⟨(R u71 Z332 71),(R (R Z4987 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1102 u18 18),(R Z5833 u124 124),(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2198,Z3386⟩,⟨⟨Z525,(R (R Z5237 u32 32) u96 96),Z525,Z525⟩,⟨(R u82 Z1322 82),Z6896,(R u82 Z1322 82),(R u82 Z1322 82)⟩,Z2429,Z3713⟩,⟨⟨Z679,Z5397,Z679,Z679⟩,⟨(R u36 Z1724 36),Z7298,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u52 (R u36 Z2672 36) 52),Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4830 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,(R (R Z5640 u32 32) u96 96),Z948,Z948⟩,(R u71 Z2021 71),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z365 71),(R Z5054 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z6713,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u36 Z2253 36),Z3471⟩,⟨⟨(R u28 Z562 28),(R Z5275 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1392 u92 92),Z7031,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2487,Z3763⟩,⟨⟨(R u7 Z720 7),(R (R Z5435 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1820 36),Z7608,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2723,Z4270⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4881 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z980 52),Z5732,(R u52 Z980 52),(R u52 Z980 52)⟩,Z2076,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z428 65),(R (R Z5120 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u32 32),Z6790,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2296,Z3548⟩,⟨⟨(R Z596 u92 92),(R (R Z5327 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1470 u61 61),Z7121,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u121 Z2538 121),Z3840⟩,⟨⟨Z762,(R Z5492 u124 124),Z762,Z762⟩,⟨(R u36 Z1836 36),Z7769,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2771 u125 125),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4942,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,Z5776,Z1051,Z1051⟩,Z2154,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z478,(R Z5185 u124 124),Z478,Z478⟩,⟨(R u57 Z1242 57),Z6865,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 Z2351 62),Z3644⟩,⟨⟨Z641,(R Z5371 u124 124),Z641,Z641⟩,⟨Z1553,Z7199,Z1553,Z1553⟩,Z2655,Z3884⟩,⟨⟨(R Z810 u96 96),(R (R Z5600 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1922 u97 97),Z7850,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u63 Z2840 63),(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4782 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z905 82),(R (R Z5625 u32 32) u96 96),(R u82 Z905 82),(R u82 Z905 82)⟩,(R u7 Z1992 7),Z2888⟩,⟨⟨(R u7 Z336 7),Z5005,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5848 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2214,Z3424⟩,⟨⟨(R Z543 u107 107),(R (R Z5241 u32 32) u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u28 Z1347 28),Z6913,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2450 u107 107) u127 127),Z3719⟩,⟨⟨(R Z699 u94 94),Z5405,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z7367,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R u52 Z2677 52),Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4834 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R (R (R Z5645 u32 32) u96 96) u124 124),Z958,Z958⟩,Z2030,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z369 71),(R Z5071 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z6749,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u36 Z2257 36),Z3501⟩,⟨⟨Z573,Z5286,Z573,Z573⟩,⟨(R u28 Z1398 28),Z7052,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u128 Z2497 128),Z3782⟩,⟨⟨(R u71 Z733 71),(R (R Z5439 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7629,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R Z2741 u61 61),Z4298⟩⟩,⟨⟨⟨Z247,(R Z4899 u124 124),Z247,Z247⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5741 u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R Z2081 u100 100),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z440,(R (R Z5124 u32 32) u96 96),Z440,Z440⟩,⟨Z1212,Z6813,Z1212,Z1212⟩,(R Z2316 u61 61),Z3570⟩,⟨⟨Z609,(R (R Z5342 u32 32) u96 96),Z609,Z609⟩,⟨Z1487,Z7151,Z1487,Z1487⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨(R Z782 u32 32),(R (R Z5515 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1879,Z7779,Z1879,Z1879⟩,(R u62 Z2781 62),(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4950 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R Z5784 u124 124),Z1058,Z1058⟩,Z2161,Z3326⟩,⟨⟨(R Z487 u66 66),Z5197,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1270 121),Z6878,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 Z2360 62),Z3651⟩,⟨⟨Z649,Z5377,Z649,Z649⟩,⟨Z1591,Z7243,Z1591,Z1591⟩,Z2659,Z3976⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5604 u32 32) u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z1948,Z2852,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4800 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 (R Z914 u66 66) 82),(R (R Z5629 u32 32) u96 96),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,(R u7 Z1997 7),(R u128 Z2924 128)⟩,⟨⟨(R u7 Z341 7),Z5014,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5858 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2245,Z3430⟩,⟨⟨Z547,Z5258,Z547,Z547⟩,⟨Z1384,Z6937,Z1384,Z1384⟩,Z2454,Z3737⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5412,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,Z7439,Z1765,Z1765⟩,(R u52 Z2681 52),(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4859 u107 107),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z967,Z5709,Z967,Z967⟩,Z2044,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z389 1),Z5091,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z6759,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2281,Z3519⟩,⟨⟨Z581,Z5294,Z581,Z581⟩,⟨(R u28 Z1408 28),Z7064,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R Z2502 u110 110),Z3806⟩,⟨⟨(R u71 Z742 71),Z5457,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7682,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2757,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z4911,Z288,Z288⟩,⟨(R u82 Z1008 82),(R Z5753 u107 107),(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R u57 Z2089 57),(R u62 Z3191 62)⟩,⟨⟨Z456,(R Z5155 u124 124),Z456,Z456⟩,⟨Z1227,Z6848,Z1227,Z1227⟩,(R Z2321 u61 61),Z3591⟩,⟨⟨Z626,(R (R Z5346 u32 32) u96 96),Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),Z7163,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3876⟩,⟨⟨Z795,(R Z5549 u124 124),Z795,Z795⟩,⟨Z1897,Z7808,Z1897,Z1897⟩,(R u62 Z2789 62),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4966 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5800 u107 107) u124 124),Z1070,Z1070⟩,Z2171,Z3357⟩,⟨⟨(R Z492 u66 66),Z5211,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u121 Z1277 121),Z6886,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2367 62),Z3671⟩,⟨⟨Z653,(R Z5383 u107 107),Z653,Z653⟩,⟨(R (R Z1603 u96 96) u127 127),Z7260,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2663 u116 116),(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5610 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1954,Z2858,(R (R Z4738 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4748,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z892 82),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u82 Z892 82),(R u82 Z892 82)⟩,(R (R Z1975 u110 110) u118 118),Z2874⟩,⟨⟨(R u71 Z329 71),(R (R Z4984 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R Z5821 u124 124),Z1076,Z1076⟩,(R (R Z2188 u110 110) u122 122),Z3382⟩,⟨⟨Z519,(R Z5220 u124 124),Z519,Z519⟩,⟨(R u28 Z1291 28),Z6893,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u63 Z2407 63),Z3708⟩,⟨⟨Z675,Z5392,Z675,Z675⟩,⟨(R u1 Z1672 1),Z7268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 (R u36 Z2669 36) 52),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4827 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R (R (R Z5636 u32 32) u96 96) u124 124),Z942,Z942⟩,(R u71 Z2016 71),(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),(R Z5034 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z6041,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 Z2250 36),Z3456⟩,⟨⟨(R u28 Z556 28),(R Z5266 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1389 u92 92),Z6987,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2480 u64 64),Z3759⟩,⟨⟨(R u7 Z714 7),(R (R Z5432 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7601,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u52 (R u36 Z2686 36) 52),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4869 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z977 52),Z5725,(R u52 Z977 52),(R u52 Z977 52)⟩,Z2070,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z422 65),(R (R Z5117 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,Z6786,Z1195,Z1195⟩,(R (R (R Z2293 u100 100) u107 107) u124 124),Z3545⟩,⟨⟨(R Z593 u92 92),(R Z5308 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1447,Z7078,Z1447,Z1447⟩,(R u57 Z2524 57),Z3830⟩,⟨⟨(R u71 Z751 71),Z5469,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1833 36),Z7723,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4935 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1044,Z5762,Z1044,Z1044⟩,(R u121 Z2128 121),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z472,Z5174,Z472,Z472⟩,⟨(R Z1234 u96 96),Z6858,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2345 u110 110) u125 125),Z3611⟩,⟨⟨Z635,Z5363,Z635,Z635⟩,⟨(R u62 Z1518 62),Z7185,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2632,Z3881⟩,⟨⟨(R Z807 u96 96),(R Z5582 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1919 u97 97),Z7834,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u63 Z2830 63),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z899 82),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u82 Z899 82),(R u82 Z899 82)⟩,(R u7 Z1984 7),Z2878⟩,⟨⟨(R u71 Z333 71),(R (R Z4988 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u82 Z1103 82),(R Z5835 u124 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2207,Z3388⟩,⟨⟨Z531,(R (R (R Z5238 u32 32) u96 96) u107 107),Z531,Z531⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6897,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2431,Z3715⟩,⟨⟨Z680,Z5398,Z680,Z680⟩,⟨(R u36 Z1726 36),Z7300,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u52 (R u36 Z2674 36) 52),(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4831 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,(R (R (R Z5641 u32 32) u96 96) u124 124),Z950,Z950⟩,(R u71 Z2022 71),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z366 71),Z5058,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z6731,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2254,Z3472⟩,⟨⟨(R u28 Z563 28),(R Z5277 u107 107),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1393,Z7033,Z1393,Z1393⟩,(R u128 Z2488 128),Z3775⟩,⟨⟨(R u7 Z722 7),(R (R Z5436 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7613,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2731,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4887 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),Z5734,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2077 u100 100),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5121 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1205,Z6807,Z1205,Z1205⟩,Z2304,Z3550⟩,⟨⟨(R Z597 u92 92),Z5330,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1472 u61 61),Z7124,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨Z771,(R Z5504 u124 124),Z771,Z771⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7771,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u62 Z2774 62),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4944,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R Z5777 u124 124),Z1053,Z1053⟩,Z2157,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z479,(R Z5190 u124 124),Z479,Z479⟩,⟨(R u57 Z1248 57),Z6866,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2354 62),Z3645⟩,⟨⟨Z644,Z5374,Z644,Z644⟩,⟨(R u63 Z1566 63),Z7223,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2656,Z3885⟩,⟨⟨Z811,(R (R Z5601 u32 32) u96 96),Z811,Z811⟩,(R Z1923 u97 97),(R u63 Z2842 63),(R (R Z4614 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4786 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z908 82),(R (R Z5626 u32 32) u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,(R u7 Z1993 7),(R u52 Z2897 52)⟩,⟨⟨(R u7 Z337 7),Z5006,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5850 u124 124),Z1129,Z1129⟩,Z2242,Z3425⟩,⟨⟨(R Z544 u107 107),(R (R Z5242 u32 32) u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u28 Z1349 28),Z6923,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2451 u127 127),Z3722⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5406 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z7373,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R u52 (R u36 Z2678 36) 52),Z4094⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4835 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z961,(R (R Z5647 u32 32) u96 96),Z961,Z961⟩,(R u36 Z2035 36),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5075 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z6755,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u36 Z2259 36),Z3503⟩,⟨⟨Z574,Z5288,Z574,Z574⟩,⟨(R u28 Z1402 28),Z7059,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2498,Z3801⟩,⟨⟨(R u71 Z736 71),(R (R Z5440 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1825 36),Z7656,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2743 u61 61),Z4302⟩⟩,⟨⟨⟨Z267,(R Z4901 u124 124),Z267,Z267⟩,⟨(R u82 Z997 82),(R Z5745 u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,(R Z2082 u100 100),(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨Z450,(R (R (R Z5125 u32 32) u96 96) u124 124),Z450,Z450⟩,⟨Z1215,Z6831,Z1215,Z1215⟩,(R Z2318 u61 61),Z3583⟩,⟨⟨Z615,(R (R (R Z5343 u32 32) u96 96) u107 107),Z615,Z615⟩,⟨(R (R Z1495 u94 94) u125 125),Z7154,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2560,Z3873⟩,⟨⟨(R Z783 u32 32),(R (R Z5516 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1885,Z7791,Z1885,Z1885⟩,(R u62 Z2783 62),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4953 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R Z5786 u124 124),Z1060,Z1060⟩,Z2162,Z3341⟩,⟨⟨(R Z488 u66 66),(R Z5206 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1271 121),Z6880,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 Z2362 62),Z3663⟩,⟨⟨Z650,Z5378,Z650,Z650⟩,⟨(R Z1600 u96 96),Z7244,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2660 u116 116),Z3986⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1949,Z2854,(R Z4665 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 (R Z915 u66 66) 82),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,(R u71 Z2007 71),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u7 Z342 7),Z5016,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5860 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2246,Z3443⟩,⟨⟨(R u28 Z549 28),Z5260,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1385,Z6939,Z1385,Z1385⟩,Z2461,Z3738⟩,⟨⟨Z705,(R Z5413 u124 124),Z705,Z705⟩,⟨(R u36 Z1770 36),Z7453,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u52 (R u36 Z2682 36) 52),Z4170⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4860,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z969,Z5710,Z969,Z969⟩,(R u36 Z2047 36),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z398 1),Z5095,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z6760,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3522⟩,⟨⟨Z583,(R Z5296 u124 124),Z583,Z583⟩,⟨(R u28 Z1409 28),Z7067,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2507,Z3808⟩,⟨⟨(R u71 Z745 71),Z5460,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1829 36),Z7707,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2758,(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,Z4914,Z289,Z289⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5754 u107 107),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u57 Z2095 57),(R u62 Z3192 62)⟩,⟨⟨Z459,(R Z5157 u107 107),Z459,Z459⟩,⟨(R Z1229 u96 96),Z6849,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2334,Z3594⟩,⟨⟨Z628,(R (R Z5347 u32 32) u96 96),Z628,Z628⟩,⟨(R Z1499 u125 125),Z7166,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2613,Z3877⟩,⟨⟨Z797,(R (R Z5557 u107 107) u124 124),Z797,Z797⟩,⟨Z1899,Z7823,Z1899,Z1899⟩,(R u62 Z2790 62),(R (R (R Z4461 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4980 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R (R Z5809 u107 107) u124 124),Z1072,Z1072⟩,Z2177,Z3372⟩,⟨⟨Z493,Z5212,Z493,Z493⟩,⟨(R u121 Z1279 121),Z6888,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2368 62),Z3672⟩,⟨⟨Z654,(R Z5386 u107 107),Z654,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),Z7261,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2664 u116 116),(R (R Z4000 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z5611 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z2863,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4749 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z894 82),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u82 Z894 82),(R u82 Z894 82)⟩,(R (R Z1976 u110 110) u118 118),(R Z2875 u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z4985 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R Z5826 u124 124),Z1079,Z1079⟩,Z2194,Z3384⟩,⟨⟨Z520,(R (R Z5222 u32 32) u96 96),Z520,Z520⟩,⟨(R u28 Z1300 28),Z6894,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u63 Z2413 63),Z3710⟩,⟨⟨Z677,Z5393,Z677,Z677⟩,⟨Z1712,Z7273,Z1712,Z1712⟩,(R u52 Z2670 52),Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4828 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5638 u32 32) u96 96),Z943,Z943⟩,(R u71 Z2018 71),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),(R Z5040 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z6529,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u36 Z2251 36),Z3458⟩,⟨⟨(R u28 Z558 28),Z5270,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1390 u92 92),Z7005,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2485,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R Z5433 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),Z7605,(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,Z2719,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4874 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z5728,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2071,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z6788,Z1198,Z1198⟩,(R (R Z2294 u100 100) u124 124),Z3546⟩,⟨⟨Z594,(R Z5310 u124 124),Z594,Z594⟩,⟨Z1461,Z7081,Z1461,Z1461⟩,(R u57 Z2525 57),Z3833⟩,⟨⟨Z754,(R (R Z5479 u107 107) u124 124),Z754,Z754⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7727,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4939 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1046,(R Z5766 u124 124),Z1046,Z1046⟩,(R (R Z2131 u97 97) u107 107),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z473,(R Z5176 u124 124),Z473,Z473⟩,⟨Z1235,Z6859,Z1235,Z1235⟩,(R (R Z2346 u110 110) u125 125),Z3613⟩,⟨⟨Z637,Z5365,Z637,Z637⟩,⟨(R u62 Z1519 62),Z7193,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2651,Z3882⟩,⟨⟨(R Z808 u96 96),(R (R Z5598 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1920 u97 97),Z7837,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u63 Z2836 63),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4766 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z901 82),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u7 Z1987 7),(R u52 Z2884 52)⟩,⟨⟨Z334,(R (R (R Z4989 u32 32) u96 96) u124 124),Z334,Z334⟩,⟨(R u82 Z1108 82),(R Z5841 u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2210,Z3390⟩,⟨⟨Z540,(R (R Z5239 u32 32) u96 96),Z540,Z540⟩,⟨Z1341,Z6898,Z1341,Z1341⟩,(R (R Z2448 u107 107) u127 127),Z3716⟩,⟨⟨Z683,(R Z5401 u124 124),Z683,Z683⟩,⟨Z1729,Z7303,Z1729,Z1729⟩,(R u52 Z2675 52),Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4832 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,(R (R Z5643 u32 32) u96 96),Z952,Z952⟩,(R u71 Z2023 71),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5060 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z6733,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2255,Z3498⟩,⟨⟨(R u28 Z565 28),(R Z5278 u107 107),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1396 28),Z7038,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2489,Z3778⟩,⟨⟨(R u7 Z723 7),(R (R Z5437 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),Z7615,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2735,Z4282⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4891,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5736 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R Z2078 u100 100),(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5122 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u32 32),Z6810,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2310,Z3563⟩,⟨⟨(R Z598 u92 92),(R Z5338 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1484,Z7137,Z1484,Z1484⟩,(R u121 Z2544 121),Z3861⟩,⟨⟨Z773,(R (R Z5511 u32 32) u96 96),Z773,Z773⟩,⟨(R u52 (R u36 Z1838 36) 52),Z7777,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u62 Z2777 62),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4945,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5781 u124 124),Z1054,Z1054⟩,Z2159,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z482,Z5193,Z482,Z482⟩,⟨(R u121 Z1265 121),Z6874,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 Z2356 62),Z3647⟩,⟨⟨Z646,Z5375,Z646,Z646⟩,⟨(R Z1574 u32 32),Z7234,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2657,Z3886⟩,⟨⟨(R u1 Z823 1),(R (R Z5602 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1924,(R u63 Z2843 63),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R Z911 u66 66) 82),(R (R Z5627 u32 32) u96 96),(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,(R u7 Z1995 7),(R u128 Z2912 128)⟩,⟨⟨(R u7 Z339 7),(R Z5010 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5854,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2243,Z3427⟩,⟨⟨(R Z545 u107 107),(R (R Z5243 u32 32) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1358,Z6925,Z1358,Z1358⟩,(R (R Z2452 u107 107) u127 127),Z3733⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5408,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z7392,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R u52 Z2679 52),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4836 u32 32) u96 96) u124 124),Z162,Z162⟩,⟨Z964,(R (R (R Z5648 u32 32) u96 96) u124 124),Z964,Z964⟩,(R u36 Z2041 36),(R u121 Z2963 121)⟩,⟨⟨Z386,Z5080,Z386,Z386⟩,⟨(R u71 Z1171 71),Z6756,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u36 Z2260 36),Z3505⟩,⟨⟨Z576,(R Z5290 u124 124),Z576,Z576⟩,⟨(R u28 Z1403 28),Z7061,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u128 Z2499 128),Z3803⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7663,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R Z2744 u61 61),(R Z4306 u124 124)⟩⟩,⟨⟨⟨Z268,Z4906,Z268,Z268⟩,⟨(R u82 Z999 82),(R Z5748 u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,Z2083,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨Z452,(R Z5146 u124 124),Z452,Z452⟩,⟨Z1221,Z6832,Z1221,Z1221⟩,(R Z2319 u61 61),Z3586⟩,⟨⟨Z620,(R (R Z5344 u32 32) u96 96),Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z7155,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2585 u18 18),Z3874⟩,⟨⟨Z785,(R (R (R Z5519 u32 32) u96 96) u124 124),Z785,Z785⟩,⟨Z1894,Z7798,Z1894,Z1894⟩,(R u62 Z2786 62),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4959,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R (R Z5794 u107 107) u124 124),Z1064,Z1064⟩,Z2164,Z3351⟩,⟨⟨(R Z490 u66 66),Z5208,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 Z1274 121),Z6884,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2364 62),Z3668⟩,⟨⟨Z651,(R Z5380 u124 124),Z651,Z651⟩,⟨(R (R Z1601 u96 96) u127 127),Z7257,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2661 u116 116),Z3992⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z1950,Z2855,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4811 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z917,(R (R Z5632 u32 32) u96 96),Z917,Z917⟩,(R u71 Z2010 71),(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),(R Z5019 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5864 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2247 36),Z3446⟩,⟨⟨Z551,Z5261,Z551,Z551⟩,⟨Z1386,Z6941,Z1386,Z1386⟩,Z2463,Z3739⟩,⟨⟨(R u7 Z707 7),(R (R Z5418 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1773 36),Z7456,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u52 (R u36 Z2683 36) 52),Z4177⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4863,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z970,Z5713,Z970,Z970⟩,(R u36 Z2048 36),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z5102 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,Z6761,Z1177,Z1177⟩,(R (R Z2290 u100 100) u107 107),Z3524⟩,⟨⟨Z585,Z5300,Z585,Z585⟩,⟨(R u28 Z1410 28),Z7073,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u57 Z2509 57),Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5462 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7708,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2761,Z4392⟩⟩,⟨⟨⟨Z293,(R Z4919 u124 124),Z293,Z293⟩,⟨Z1023,(R Z5755 u107 107),Z1023,Z1023⟩,(R u57 Z2099 57),(R u62 Z3193 62)⟩,⟨⟨Z467,(R (R Z5163 u107 107) u124 124),Z467,Z467⟩,⟨(R Z1230 u96 96),Z6851,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2336,Z3596⟩,⟨⟨Z629,(R (R Z5348 u32 32) u96 96),Z629,Z629⟩,⟨(R u62 Z1507 62),Z7167,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u52 Z2619 52),Z3878⟩,⟨⟨Z799,(R Z5570 u124 124),Z799,Z799⟩,⟨Z1900,Z7824,Z1900,Z1900⟩,(R u62 Z2792 62),(R (R (R Z4462 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z4981 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,(R (R Z5812 u107 107) u124 124),Z1073,Z1073⟩,(R (R Z2183 u110 110) u122 122),Z3375⟩,⟨⟨Z514,Z5214,Z514,Z514⟩,⟨(R u121 Z1280 121),Z6889,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3675⟩,⟨⟨Z657,(R (R Z5388 u107 107) u124 124),Z657,Z657⟩,⟨(R Z1605 u127 127),Z7262,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2665,Z4010⟩,⟨⟨(R u65 Z854 65),(R (R Z5612 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1963,Z2864,Z4743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27180 ok27180)
