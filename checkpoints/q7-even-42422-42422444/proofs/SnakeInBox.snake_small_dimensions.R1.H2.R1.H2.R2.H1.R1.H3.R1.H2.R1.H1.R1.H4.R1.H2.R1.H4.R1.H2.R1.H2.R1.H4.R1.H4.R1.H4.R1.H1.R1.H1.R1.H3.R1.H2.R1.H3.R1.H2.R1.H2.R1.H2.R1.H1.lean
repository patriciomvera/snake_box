import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s32848 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954863185889493046) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1008900881376870444) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 1053954471447314508) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8523800663) (lf 828750302432985110) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268844169) (lf 117657073287254) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 98964503035956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989769868) (lf 1130488178797658132) (lf 990906280989769868) (lf 990906280989769868)) (lf 3244315)) (node (node (lf 3422773267) (lf 7822338305145354944536) (lf 3422773267) (lf 3422773267)) (node (lf 12953460909) (lf 13690830906) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 1130512369530224682) (lf 14430134423) (lf 14430134423)) (lf 3195211)) (node (node (lf 101715631349911) (lf 15033171996) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576050203) (lf 8634040102376557953088) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219110) (lf 7453151215494289850380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 10201653272))) (node (node (node (lf 1335429) (lf 117657073008698) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 819754096281436212) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 117655798071382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1720444884563640382) (lf 828759098794573850) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112711552835717) (lf 10200776728) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130507970141470742) (lf 16040714443) (lf 16040714443)) (lf 3227943)) (node (node (lf 46732801155093) (lf 1008889887468552216) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 112158239719482) (lf 1482805) (lf 1482805)) (node (lf 1549304248285167640) (lf 1130512370872401982) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3359067)) (node (node (lf 50031738724379) (lf 6845923356) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 119860458373196) (lf 34638576148527) (lf 34638576148527)) (node (lf 876621) (lf 828755799320117260) (lf 876621) (lf 876621)) (lf 105562444922908))) (node (node (node (lf 4630585349) (lf 954868683447631936) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 8633941016587685855284) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 8456700004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 1433739) (lf 98966247473176) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 7822338321638029361206) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 1130534358689366042) (lf 15101206673) (lf 15101206673)) (lf 3391797)) (node (node (lf 954862087049461892) (lf 98962757812252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 123153356161082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 5534689829625983565832) (lf 15101305037) (lf 15101305037)) (lf 3309935)) (node (node (lf 1279039888305586188) (lf 11543199788) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421857) (lf 14362280022) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248936145) (lf 7231817312605183361044) (lf 17248936145) (lf 17248936145)) (lf 11543863340))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 8265096207105371308084) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1130534357481406472) (lf 42336231399437) (lf 42336231399437)) (lf 3244303)) (node (node (lf 5436219409) (lf 83569595072536) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 100064014663734) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1130514568150859812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3506497)) (node (node (lf 963870385950048390) (lf 116553870163996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 12885884992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206689) (lf 828750301493461000) (lf 15101206689) (lf 15101206689)) (lf 3408255)) (node (node (lf 87045020344130017658339344) (lf 128654404042796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 15704457322) (lf 1597507) (lf 1597507)) (node (lf 2023635) (lf 8781397857995132813332) (lf 2023635) (lf 2023635)) (lf 864790093830291508)))) (node (node (node (node (lf 155655) (lf 100064618807350) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 1053936877919060012) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 981901275053113428) (lf 117111747289221) (lf 117111747289221)) (node (lf 25233924214) (lf 6493974574551758274586) (lf 25233924214) (lf 25233924214))) (node (node (lf 221195) (lf 119856096591962) (lf 221195) (lf 221195)) (node (lf 1053937981793255562) (lf 12214288438) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465227) (lf 1130500273425743892) (lf 5436465227) (lf 5436465227)) (lf 3391773)) (node (node (lf 12013707411) (lf 8043735262827291246616) (lf 12013707411) (lf 12013707411)) (node (lf 1450129) (lf 15033172026) (lf 1450129) (lf 1450129)) (node (lf 1108003719927611542) (lf 138001058758704) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178833)) (node (node (lf 101715094446217) (lf 1032220) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 981890280339488832) (lf 12953559221) (lf 12953559221)) (node (lf 7181459499) (lf 5903651734897633214476) (lf 7181459499) (lf 7181459499)) (lf 83572212662296))) (node (node (node (lf 1597575) (lf 9328951354) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 918833285130829876) (lf 11611185285) (lf 11611185285)) (node (lf 117661570228358) (lf 1053962166686498906) (lf 117661570228358) (lf 117661570228358)) (node (lf 2105537) (lf 909828290133966874) (lf 2105537) (lf 2105537))) (node (node (lf 918828891648401546) (lf 1008889885857382424) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460010125) (lf 8633941017687197483062) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (lf 3162411)) (node (node (lf 83418980840614172431630340) (lf 1053925882802782232) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387137825643986964) (lf 116554944118842) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 190221619118106) (lf 1130512371275055172) (lf 190221619118106) (lf 190221619118106)) (lf 3539291)) (node (node (lf 85232590957989897410068490) (lf 128649974824988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 13691191372) (lf 106115691372719) (lf 106115691372719)) (node (lf 630829) (lf 6272568606372032331796) (lf 630829) (lf 630829)) (lf 116557561364508))) (node (node (node (lf 2483200005) (lf 1053947875249963072) (lf 2483200005) (lf 2483200005)) (node (lf 12416589991) (lf 116560312827956) (lf 12416589991) (lf 12416589991)) (node (lf 120410416439491) (lf 1130488177992351752) (lf 120410416439491) (lf 120410416439491)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 810731503863889944) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8043735279319965663286) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1130500274231050272) (lf 6107619411) (lf 6107619411)) (lf 3359031)) (node (node (lf 47832447000599) (lf 864791188308672540) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 128649974825018) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602703) (lf 6272559592575707807752) (lf 14698602703) (lf 14698602703)) (lf 3252619)) (node (node (lf 2080595991) (lf 94564845568044) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 14630715482) (lf 141300197744801) (lf 141300197744801)) (node (lf 140753461969072) (lf 8781343814799604269076) (lf 140753461969072) (lf 140753461969072)) (lf 981879286095626284))) (node (node (node (lf 581639) (lf 15704580202) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 963869283015376948) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167947789) (lf 1130488178260787212) (lf 5167947789) (lf 5167947789)) (lf 3178773)) (node (node (lf 14026940557) (lf 8043645190834743672856) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842879504) (lf 1053942376416755766) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (lf 3195205)) (node (node (lf 1677910037) (lf 8456192028) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8043699256020504772672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214430625952) (lf 1071957875511640072) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9328361479)) (node (node (lf 106113677861009) (lf 8043699245025388494892) (lf 106113677861009) (lf 106113677861009)) (node (lf 6644392003) (lf 8634031101774372962380) (lf 6644392003) (lf 6644392003)) (node (lf 1859795) (lf 828759098391920660) (lf 1859795) (lf 1859795)) (lf 954862086377865268)))) (node (node (node (node (lf 548875) (lf 105557411708935) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 7084369478396991160372) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 1008922872817385556) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056413) (lf 6272640667264605274138) (lf 2056413) (lf 2056413))) (node (node (lf 1269899) (lf 9329115236) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 1008906378532044854) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 1130534358286712852) (lf 7449731147) (lf 7449731147)) (lf 3178785)) (node (node (lf 14161207443) (lf 954846692342661144) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 983098) (lf 3557187619) (lf 3557187619)) (node (lf 8120967255) (lf 1130517867491098672) (lf 8120967255) (lf 8120967255)) (lf 3293521)) (node (node (lf 828746454143238280) (lf 981901273039798300) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 105561170149440) (lf 1564735) (lf 1564735)) (node (lf 131407411962059) (lf 7010456379322219577356) (lf 131407411962059) (lf 131407411962059)) (lf 94567328481308))) (node (node (node (lf 1335443) (lf 128652189450298) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 98964100038708) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1053965465221365856) (lf 58829174317131) (lf 58829174317131)) (node (lf 3195139) (lf 7674593220167616217120) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 83571339657240) (lf 385055) (lf 385055)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791076880) (lf 1130496975293464602) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3309867)) (node (node (lf 99516071190661) (lf 918828887084204060) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1053959967663112250) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569931) (lf 1130517868967493702) (lf 14698569931) (lf 14698569931)) (lf 3514795)) (node (node (lf 119857170497674) (lf 7527082324569524437036) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 123159530176596) (lf 105565935550638) (lf 105565935550638)) (node (lf 69826438324303) (lf 7674521155976508391444) (lf 69826438324303) (lf 69826438324303)) (lf 128652189450268))) (node (node (node (lf 10000343173) (lf 105562445381696) (lf 10000343173) (lf 10000343173)) (node (lf 1515687) (lf 12080414772) (lf 1515687) (lf 1515687)) (node (lf 8043708269824413548682) (lf 1130496974085505032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3326217) (lf 828759099868315690) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 100065759117336) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 954863185017077814) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1130514567882424352) (lf 14698586323) (lf 14698586323)) (lf 3391803)) (node (node (lf 84023517546408279848181766) (lf 981884780365135900) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034138830) (lf 7305577260705321746440) (lf 15034138830) (lf 15034138830)) (lf 3449251)) (node (node (lf 35736342749213) (lf 7527136367765052981292) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 128657893703776) (lf 141300197695649) (lf 141300197695649)) (node (lf 1666396739890462770) (lf 7010483405318030360596) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053936880133685292))) (node (node (node (lf 1630343) (lf 1138814) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 981883683269722164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1130496974353940492) (lf 112713566560397) (lf 112713566560397)) (lf 3293461)) (node (node (lf 11879587985) (lf 112160387203096) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 918839882200645690) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1130511269750145062) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3342661)) (node (node (lf 18143619751945) (lf 981890277923356700) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 918839885556187200) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 6051198665889813790732) (lf 15772442819) (lf 15772442819)) (lf 83572212072472)) (node (node (lf 105563922038928) (lf 918828890439909420) (lf 105563922038928) (lf 105563922038928)) (node (lf 15235326147) (lf 1008918473428697164) (lf 15235326147) (lf 15235326147)) (node (lf 2007253) (lf 891813891221798932) (lf 2007253) (lf 2007253)) (lf 98965375615028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286781959) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 8043600170231632674868) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027664488512300269574) (lf 1053958869493825620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007229) (lf 6494019610548032061466) (lf 2007229) (lf 2007229))) (node (node (lf 80999653353768227677749252) (lf 9060728952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 100063611666486) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712335) (lf 1130494776001740822) (lf 1712335) (lf 1712335)) (lf 3326241)) (node (node (lf 1220629) (lf 981868289704280088) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1008918473160097850) (lf 12148170915) (lf 12148170915)) (node (lf 6510256153) (lf 138002266783818) (lf 6510256153) (lf 6510256153)) (lf 3539285)) (node (node (lf 32437673631771) (lf 117654455762972) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956091) (lf 1053947874377547840) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126030764498763946) (lf 7010483400919983849484) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 100059182235659))) (node (node (node (lf 1089541) (lf 9329164346) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 7822284277342989189172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1053965466563592288) (lf 58829979607107) (lf 58829979607107)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 1187979) (lf 774702705502683160) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 12214632502) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 1130511268944838682) (lf 15101206735) (lf 15101206735)) (lf 3244337)) (node (node (lf 810731505810817156) (lf 864790088797028380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 119855223881786) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305051) (lf 1130534362313244752) (lf 15101305051) (lf 15101305051)) (lf 3408231)) (node (node (lf 15944730714125) (lf 7527091331768779194412) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 14228111444) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040943791) (lf 6272586620770541846548) (lf 16040943791) (lf 16040943791)) (lf 810742500255236140))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 1450149) (lf 8265060178308352278580) (lf 1450149) (lf 1450149)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (lf 3293453)) (node (node (lf 3288473609) (lf 918817891968040984) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1008906378800791606) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1130496975964553252) (lf 14430134467) (lf 14430134467)) (lf 3350935)) (node (node (lf 118209782145171) (lf 100064014286876) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556703776) (lf 828744803935240200) (lf 193520556703776) (lf 193520556703776)) (lf 3219847)) (node (node (lf 35736342732817) (lf 117659287601196) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545760) (lf 983140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2007251) (lf 7010501419716539875348) (lf 2007251) (lf 2007251)) (lf 819754097288069172))) (node (node (node (lf 1188959098322862084) (lf 116557561495636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218878664867) (lf 1008905281033994292) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301325) (lf 1130512367516958732) (lf 121510062301325) (lf 121510062301325)) (lf 3277079)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 105559961894970) (lf 12953460909) (lf 12953460909)) (node (lf 5839151175) (lf 1130534359494672422) (lf 5839151175) (lf 5839151175)) (lf 3260743)) (node (node (lf 88520954929301) (lf 105561572507676) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 8634031095177303195712) (lf 106115288703129) (lf 106115288703129)) (node (lf 6778560549) (lf 828743704692031500) (lf 6778560549) (lf 6778560549)) (lf 810731499300257803)) (node (node (lf 1008911880453030032) (lf 981879283612598316) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161633475) (lf 112158239916108) (lf 14161633475) (lf 14161633475)) (node (lf 8121147495) (lf 7305766418486741418004) (lf 8121147495) (lf 8121147495)) (lf 100064886734902))))) (node (node (node (node (node (lf 155653) (lf 981884783653765174) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1053936877919043628) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943859833552900) (lf 8043744303011894837332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523800631) (lf 828753600967917590) (lf 8523800631) (lf 8523800631))) (node (node (lf 684626317392527492) (lf 1008926172627337306) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 1053941277307781172) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990904631520952460) (lf 1130491477332590612) (lf 990904631520952460) (lf 990904631520952460)) (lf 3277083)) (node (node (lf 5570256915) (lf 918817893578801176) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 14227767354) (lf 11879686289) (lf 11879686289)) (node (lf 16577650887) (lf 1130514568553513002) (lf 16577650887) (lf 16577650887)) (lf 3244363)) (node (node (lf 101715094462601) (lf 819228) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371814629418) (lf 981890278594658368) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1925227) (lf 7674512144379207122956) (lf 1925227) (lf 1925227)) (lf 954846692946640920))) (node (node (node (lf 1597573) (lf 119855827861562) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 819754096684089396) (lf 12148056227) (lf 12148056227)) (node (lf 963883583311200390) (lf 1053959969005453398) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 210015244697662) (lf 7010555466210603302938) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 774698310208405636) (lf 918817891967795224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059277) (lf 8043645207327418089526) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695943) (lf 1130512368188047382) (lf 1695943) (lf 1695943)) (lf 3260711)) (node (node (lf 46732801187861) (lf 1053925882802765848) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 112158642372666) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1130514569895690302) (lf 1794139) (lf 1794139)) (lf 3391835)) (node (node (lf 50031738740763) (lf 128649974808604) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 123158993305676) (lf 34638576148511) (lf 34638576148511)) (node (lf 876589) (lf 855785093665898508) (lf 876589) (lf 876589)) (lf 1105948))) (node (node (node (lf 1409392645) (lf 981890281211904064) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 864790092555223092) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 8456700006) (lf 120410282221763) (lf 120410282221763)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 1695883) (lf 8043591147639215128600) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 8265060179407863906358) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 1130493677161185312) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3424565)) (node (node (lf 954862087250813060) (lf 98964099989532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512780695877238806) (lf 128649974808634) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 5682263782215928414216) (lf 14832804045) (lf 14832804045)) (lf 3359091)) (node (node (lf 2214846491) (lf 918828887084318764) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 14362329174) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040730801) (lf 7305604288900155785236) (lf 16040730801) (lf 16040730801)) (lf 918828891312324652))) (node (node (node (lf 73735) (lf 15033171979) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 954862083760619572) (lf 1515697) (lf 1515697)) (node (lf 5167996941) (lf 1103463281961631756) (lf 5167996941) (lf 5167996941)) (lf 3260687)) (node (node (lf 9731940489) (lf 1053925882802421784) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 1053942375477198902) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 1130517866685792292) (lf 1744981) (lf 1744981)) (lf 3522881)) (node (node (lf 1253401) (lf 6711361564) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 12885934144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821409) (lf 7010483398720960593928) (lf 17248821409) (lf 17248821409)) (lf 3441023)) (node (node (lf 87046200935750735069642768) (lf 11543707692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 15704506474) (lf 4765294659) (lf 4765294659)) (node (lf 2023603) (lf 6494019607249497178132) (lf 2023603) (lf 2023603)) (lf 12080701492)))) (node (node (node (node (lf 286727) (lf 100064887242806) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 1053936878858616876) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366530) (lf 981901275455766612) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056427) (lf 828750302701420570) (lf 2056427) (lf 2056427))) (node (node (lf 352267) (lf 123154631262304) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 918834384642457654) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130512368053829652) (lf 5436465223) (lf 5436465223)) (lf 3440925)) (node (node (lf 14161191059) (lf 954846690597830680) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 819258) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 1130507971886301232) (lf 6510272597) (lf 6510272597)) (lf 3211601)) (node (node (lf 101715631349897) (lf 112156897542172) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559213) (lf 1008911876358930496) (lf 12953559213) (lf 12953559213)) (node (lf 7181262891) (lf 6051225687487578062860) (lf 7181262891) (lf 7181262891)) (lf 83571944243224))) (node (node (node (lf 1204363) (lf 128649974464519) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 954862082686664756) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 119855223980122) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17248821441) (lf 7231979445490303877146) (lf 17248821441) (lf 17248821441))) (node (node (lf 918828891447050372) (lf 83569594826776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846773498580123812) (lf 864791192066850870) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502292496) (lf 1130491477735243802) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195179)) (node (node (lf 99516071190675) (lf 94561892663324) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347742228) (lf 116556286296122) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558295504352788506) (lf 1130517868833275972) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 10403070090) (lf 128651317035036) (lf 10403070090) (lf 10403070090)) (node (lf 105565935550638) (lf 13691240524) (lf 105565935550638) (lf 105565935550638)) (node (lf 1957999) (lf 828744804740546580) (lf 1957999) (lf 1957999)) (lf 119856096296988))) (node (node (node (lf 4630683653) (lf 105561169854471) (lf 4630683653) (lf 4630683653)) (node (lf 11879637129) (lf 117659824472116) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 1130491476527284232) (lf 129207314800843) (lf 129207314800843)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 927837190414745734) (lf 810731504266543128) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879702699) (lf 954863183272247350) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 138001058627616) (lf 6107586627) (lf 6107586627)) (lf 3408183)) (node (node (lf 84022336846697872777953286) (lf 12214255644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 8053899322) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159933796558) (lf 6493920521460625080328) (lf 123159933796558) (lf 123159933796558)) (lf 3375481)) (node (node (lf 4228112411) (lf 1053936877918699564) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 14630764634) (lf 106115557171361) (lf 106115557171361)) (node (lf 974931) (lf 6051252713483388846100) (lf 974931) (lf 974931)) (lf 1008900883859898412))) (node (node (node (lf 1122439) (lf 1106040) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 8265123228703135580212) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1130491476795719692) (lf 114912724082885) (lf 114912724082885)) (lf 3195157)) (node (node (lf 10805715081) (lf 864774698050256920) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1053942376819408950) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 134702523793446) (lf 121510330671253) (lf 121510330671253)) (lf 3227973)) (node (node (lf 18143619768329) (lf 12885426204) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 918839883811356736) (lf 106115288719541) (lf 106115288719541)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (lf 1105931)) (node (node (lf 123705863905425) (lf 918828888695078956) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 954875279644983372) (lf 13356277955) (lf 13356277955)) (node (lf 1859763) (lf 7010555462912068419604) (lf 1859763) (lf 1859763)) (lf 981883684142137396)))) (node (node (node (node (lf 286739) (lf 105562444922938) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 100067638165556) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 1008922873220038740) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056381) (lf 828753601236353050) (lf 2056381) (lf 2056381))) (node (node (lf 1400971) (lf 9060679782) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 100062269489206) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1130488178931875862) (lf 7449731143) (lf 7449731143)) (lf 3211553)) (node (node (lf 12013756563) (lf 8043744270026546003992) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1032250) (lf 3959873587) (lf 3959873587)) (node (lf 6510272537) (lf 1130534360165761072) (lf 6510272537) (lf 6510272537)) (lf 3342673)) (node (node (lf 828750302635278472) (lf 116554944118812) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356244535) (lf 105561572802624) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407411962027) (lf 6051252709085342334988) (lf 131407411962027) (lf 131407411962027)) (lf 98965106622492))) (node (node (node (lf 1597587) (lf 9060679738) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 98964502691892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060803) (lf 123153356193888) (lf 50032947060803) (lf 50032947060803)) (node (lf 3219847) (lf 828759099197227040) (lf 3219847) (lf 3219847))) (node (node (lf 647199) (lf 6641602569237720039448) (lf 647199) (lf 647199)) (node (lf 846773498580074636) (lf 117659958689846) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513262256791060496) (lf 1130500273828397082) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 3326251)) (node (node (lf 117108257235077) (lf 94564711235612) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 119853613269050) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 1130534361642156102) (lf 14698569883) (lf 14698569883)) (lf 3539297)) (node (node (lf 119857170497674) (lf 8633886968994110799916) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819284142) (lf 14227898452) (lf 12819284142) (lf 12819284142)) (node (lf 69826438291535) (lf 5903651739295679725588) (lf 69826438291535) (lf 69826438291535)) (lf 9060679708))) (node (node (node (lf 11074084997) (lf 105562445430848) (lf 11074084997) (lf 11074084997)) (node (lf 1368201) (lf 128654940913716) (lf 1368201) (lf 1368201)) (node (lf 8634004080183119200394) (lf 1130500272620437512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3178765) (lf 855785095679164458) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 819738703521300504) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8634058111277509328950) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1130517866417356832) (lf 14295916739) (lf 14295916739)) (lf 3440955)) (node (node (lf 84023517546408279781031942) (lf 100062269456412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 116561118134336) (lf 135802102669463) (lf 135802102669463)) (node (lf 14631485646) (lf 7453151213295266594824) (lf 14631485646) (lf 14631485646)) (lf 3506553)) (node (node (lf 53328528793629) (lf 8633941012189639344172) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197630113) (lf 15033368672) (lf 141300197630113) (lf 141300197630113)) (node (lf 2023669) (lf 6272631656766815633428) (lf 2023669) (lf 2023669)) (lf 94567060668460))) (node (node (node (lf 1122313) (lf 112159514984524) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1008905279289163828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 1130500272888872972) (lf 121509793849485) (lf 121509793849485)) (lf 3162391)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 954868679756480570) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162439)) (node (node (lf 2214797333) (lf 105559827677212) (lf 2214797333) (lf 2214797333)) (node (lf 106115288719513) (lf 8043735284817523802176) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787)) (lf 774702708119928856)) (node (node (lf 123156108083344) (lf 8265096202707324796972) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 8634085144969901506636) (lf 13624729795) (lf 13624729795)) (node (lf 2007221) (lf 909828289731313684) (lf 2007221) (lf 2007221)) (lf 98965107228724)))) (node (node (node (node (lf 1106053) (lf 112155286781963) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8264961099116549947444) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 116556689244244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1810621) (lf 828755800259641370) (lf 1810621) (lf 1810621))) (node (node (lf 81000833945388945089052676) (lf 9329164408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 100064014319670) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 1130496975025029142) (lf 16040730831) (lf 16040730831)) (lf 3227941)) (node (node (lf 46732801122323) (lf 981868290106933272) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 112156897542202) (lf 12148170899) (lf 12148170899)) (node (lf 8120868889) (lf 138002669437008) (lf 8120868889) (lf 8120868889)) (lf 3178841)) (node (node (lf 50029859676187) (lf 119855223881756) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356211759) (lf 105561572966464) (lf 35738356211759) (lf 35738356211759)) (node (lf 1126030764498567338) (lf 7010501415318493364236) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 100064886702108))) (node (node (node (lf 872488965) (lf 12885426183) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 8043645206227906461748) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 123153759010912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391))) (node (node (lf 1187975) (lf 8633850929201975492632) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 1130512368456482842) (lf 15101206733) (lf 15101206733)) (lf 3260721)) (node (node (lf 954846693886673028) (lf 12080021532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 123152013983802) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (lf 3424615)) (node (node (lf 18143888187405) (lf 8633895976193365557292) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 123159664394326) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407344681134) (lf 6493947549655459119124) (lf 131407344681134) (lf 131407344681134)) (lf 819749699509993516))) (node (node (node (lf 13221601413) (lf 14362402902) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 918833286741590068) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 1130512367248523272) (lf 44535388921925) (lf 44535388921925)) (lf 3326221)) (node (node (lf 5435957257) (lf 954846689523875864) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8634085132875273601078) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1130500274499485732) (lf 14430134419) (lf 14430134419)) (lf 3375425)) (node (node (lf 819738705199775878) (lf 105557411708956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322663) (lf 12885721152) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305041) (lf 5903651732698609958920) (lf 15101305041) (lf 15101305041)) (lf 3416479)) (node (node (lf 53330676293661) (lf 119858310889516) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 1032292) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007219) (lf 6272640663966070390804) (lf 2007219) (lf 2007219)) (lf 819754097556504628))) (node (node (node (lf 1188963496369373188) (lf 116557293224020) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129204361732267) (lf 98962892423220) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793800333) (lf 1130514566540247052) (lf 121509793800333) (lf 121509793800333)) (lf 3293463)) (node (node (lf 1543675923) (lf 10201366552) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1053947873035026490) (lf 11879686289) (lf 11879686289)) (node (lf 7986667591) (lf 1130500274902138922) (lf 7986667591) (lf 7986667591)) (lf 3293511)) (node (node (lf 84122774184073) (lf 13690830876) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 954868682172563520) (lf 12416622745) (lf 12416622745)) (node (lf 1603336999258325028) (lf 7010429357724455305228) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 810731505138958360)) (node (node (lf 1335331) (lf 8634058105779951190060) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 112158642569292) (lf 15235375299) (lf 15235375299)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479)) (lf 864791193341919286))))) (node (node (node (node (node (lf 286725) (lf 1008906381418037302) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 94566053871660) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565911115702276) (lf 963886875201421396) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7986798679) (lf 6051252716781923729434) (lf 7986798679) (lf 7986798679))) (node (node (lf 1138699) (lf 1053962168901124186) (lf 1138699) (lf 1138699)) (node (lf 1053937981860438154) (lf 98964503199796) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990906280989720716) (lf 1130494775867523092) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326235)) (node (node (lf 10134659219) (lf 8633995044390051610648) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 14362001466) (lf 12953460881) (lf 12953460881)) (node (lf 14430036119) (lf 1130517867088445482) (lf 14430036119) (lf 14430036119)) (lf 3293515)) (node (node (lf 88520954912905) (lf 15704342556) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629402) (lf 981890278728876096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7449960523) (lf 8781316788803793485836) (lf 7449960523) (lf 7449960523)) (lf 954846693215076376))) (node (node (node (lf 1204359) (lf 119856096297018) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 864790088797077556) (lf 99517413499043) (lf 99517413499043)) (node (lf 113263053914246) (lf 1008926171352268890) (lf 113263053914246) (lf 113263053914246)) (node (lf 210015244632126) (lf 855785094605422618) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 918813498284261508) (lf 954846689523630104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 864791190724673590) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1130514567211335702) (lf 16040714439) (lf 16040714439)) (lf 3309863)) (node (node (lf 46732801122309) (lf 83570937593880) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856932) (lf 963886874261880890) (lf 169328347856932) (lf 169328347856932)) (node (lf 190221619183690) (lf 1130517868430622782) (lf 190221619183690) (lf 190221619183690)) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 8053882908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 13691027532) (lf 69823216705591) (lf 69823216705591)) (node (lf 827469) (lf 5682272796012252938260) (lf 827469) (lf 827469)) (lf 1138716))) (node (node (node (lf 2483134469) (lf 1008911878976176192) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 864790092957876276) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 1130480481410842632) (lf 129206375243971) (lf 129206375243971)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 8264952076524132401176) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1130494776672829472) (lf 1728595) (lf 1728595)) (lf 3506485)) (node (node (lf 1237015) (lf 98964502642716) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 8053882938) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101288663) (lf 5903624711100845686792) (lf 15101288663) (lf 15101288663)) (lf 3391859)) (node (node (lf 2214846487) (lf 981879282807029804) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 123159932829786) (lf 106115691389089) (lf 106115691389089)) (node (lf 2105553) (lf 7453178241490100633620) (lf 2105553) (lf 2105553)) (lf 954857688331354156))) (node (node (node (lf 188423) (lf 1106020) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 954862085102796852) (lf 1450121) (lf 1450121)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (lf 3293455)) (node (node (lf 10805715085) (lf 83571339903000) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 100063612026934) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704818709) (lf 1130534359360454692) (lf 5704818709) (lf 5704818709)) (lf 3547567)) (node (node (lf 18143619768341) (lf 128649974464540) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 7822338327135587500096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890896033) (lf 7231862342004387381256) (lf 123709890896033) (lf 123709890896033)) (lf 3506559)) (node (node (lf 87046201075363972919820304) (lf 11543756844) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 1032312) (lf 5033730115) (lf 5033730115)) (node (lf 2056403) (lf 828755799856988180) (lf 2056403) (lf 2056403)) (lf 918833289358835764)))) (node (node (node (node (lf 155659) (lf 100064618856502) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 1053936879261270060) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1008922871475208276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056411) (lf 7010483408616565243930) (lf 2056411) (lf 2056411))) (node (node (lf 614411) (lf 123154631426144) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 954863182198292534) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (lf 3490077)) (node (node (lf 10403111059) (lf 8634031073187070640152) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 835642) (lf 3691421747) (lf 3691421747)) (node (lf 8120885333) (lf 1130512369932877872) (lf 8120885333) (lf 8120885333)) (lf 3244369)) (node (node (lf 720660063086346376) (lf 1053954470104891420) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058221) (lf 8634085138372831739968) (lf 12685058221) (lf 12685058221)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 83572212826136))) (node (node (node (lf 1335435) (lf 128651921014842) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 98962757861428) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 119855224127578) (lf 1663051) (lf 1663051)) (node (lf 3162371) (lf 7674701303260138422298) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 1053925882802176024) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 864791192469504054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010252525584) (lf 1130493676758532122) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3244331)) (node (node (lf 117108257235091) (lf 864785690750451740) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 116556688949306) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853195) (lf 1130534361507938372) (lf 14832853195) (lf 14832853195)) (lf 3408225)) (node (node (lf 119857170497674) (lf 8456699932) (lf 119857170497674) (lf 119857170497674)) (node (lf 12886466742) (lf 117661971955796) (lf 12886466742) (lf 12886466742)) (node (lf 69826438324327) (lf 7010438369321756573716) (lf 69826438324327) (lf 69826438324327)) (lf 123154631229468))) (node (node (node (lf 4630814725) (lf 105562176946240) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 119858847760436) (lf 1450151) (lf 1450151)) (node (lf 129207314768067) (lf 1130493675550572552) (lf 129207314768067) (lf 129207314768067)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 819738698957897752) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8634031089679745056822) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1130507970812559392) (lf 6107586579) (lf 6107586579)) (lf 3424567)) (node (node (lf 84023517438318590189256710) (lf 918834384642424860) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 128651317035066) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034171606) (lf 828743704423596040) (lf 15034171606) (lf 15034171606)) (lf 3408249)) (node (node (lf 4228112407) (lf 94566456180780) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 15033204832) (lf 106115557105825) (lf 106115557105825)) (node (lf 974899) (lf 6272613642368306118676) (lf 974899) (lf 974899)) (lf 94567328940076))) (node (node (node (lf 1237127) (lf 1138808) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 981883681524891700) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 1130493675819008012) (lf 114912724082829) (lf 114912724082829)) (lf 3227925)) (node (node (lf 11879456905) (lf 8633941001194523066392) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381430800) (lf 100064014827574) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1098999269653364932) (lf 138001058676774) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260741)) (node (node (lf 2214797335) (lf 918839882200645660) (lf 2214797335) (lf 2214797335)) (node (lf 12416639157) (lf 8633995066380284166208) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (lf 116557561364487)) (node (node (lf 123708011454617) (lf 8633995055385167888428) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 963882478899740748) (lf 13624713411) (lf 13624713411)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691)) (lf 1008905281906409524)))) (node (node (node (node (lf 548883) (lf 1105978) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 7527091336166825705524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366468) (lf 1053958868151599188) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105565) (lf 7010510430214329516058) (lf 2105565) (lf 2105565))) (node (node (lf 1663115) (lf 128651921178730) (lf 1663115) (lf 1663115)) (node (lf 3020251149) (lf 100062403706934) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 1130491477466808342) (lf 14027448523) (lf 14027448523)) (lf 3244321)) (node (node (lf 14161240211) (lf 963853889852588056) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 954875276826345530) (lf 3959840803) (lf 3959840803)) (node (lf 8120885273) (lf 138001461477438) (lf 8120885273) (lf 8120885273)) (lf 3391829)) (node (node (lf 828750302635262088) (lf 116556286296092) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356244527) (lf 105561170165824) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407411765419) (lf 6272613637970259607564) (lf 131407411765419) (lf 131407411765419)) (lf 98965375057948))) (node (node (node (lf 1597603) (lf 9329115194) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 105565196386356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 123153758847072) (lf 58829979623499) (lf 58829979623499)) (node (lf 3227907) (lf 855785095008075808) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 94568200896536) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 138001058578458) (lf 123709085573325) (lf 123709085573325)) (lf 3178801)) (node (node (lf 117110136316053) (lf 94564845453340) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 1053962166686400570) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698504347) (lf 1130517869235929162) (lf 14698504347) (lf 14698504347)) (lf 3375461)) (node (node (lf 18143888236565) (lf 819749694074175532) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 128657088397396) (lf 1581121) (lf 1581121)) (node (lf 13503516619794991923246) (lf 6051225691885624573972) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9329115164))) (node (node (node (lf 13221568645) (lf 13691314252) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 12080578612) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478226456714) (lf 138001058430984) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3195149) (lf 936853188446388286) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 864774695634288664) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 981884782378696758) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130534359092019232) (lf 14295916691) (lf 14295916691)) (lf 3506491)) (node (node (lf 100615582834835) (lf 1053942375476805660) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 117660629778496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (lf 3539321)) (node (node (lf 35736342732825) (lf 112161729380396) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 15033417824) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056437) (lf 6493992585651732906004) (lf 2056437) (lf 2056437)) (lf 94567329103916))) (node (node (node (lf 9739988966106397196292) (lf 981901276328181844) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 1008905279423381556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301381) (lf 138001058463756) (lf 121510062301381) (lf 121510062301381)) (lf 3211543)) (node (node (lf 14027202705) (lf 117657945423896) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 981890277923356730) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653250196) (lf 1130514568285077542) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211591)) (node (node (lf 1677893641) (lf 1053947873035026460) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 8265096213702441074752) (lf 12416639129) (lf 12416639129)) (node (lf 128658095751330) (lf 6272559594774731063308) (lf 128658095751330) (lf 128658095751330)) (lf 810731499300257799)) (node (node (lf 123158188531864) (lf 954857685714108460) (lf 123158188531864) (lf 123158188531864)) (node (lf 14161600707) (lf 1008918475173527628) (lf 14161600707) (lf 14161600707)) (node (lf 2023543) (lf 936849887495585812) (lf 2023543) (lf 2023543)) (lf 98965375664180)))) (node (node (node (node (lf 1138821) (lf 112159514787898) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 819754094939258932) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504384708614) (lf 1008923970986836054) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153058959936684220) (lf 7010528444612839030810) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 81000834017446539126980612) (lf 83566776254488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 105565330604086) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1130500273559961622) (lf 13893198023) (lf 13893198023)) (lf 3162407)) (node (node (lf 29139004497941) (lf 1008889886126374936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 112157031759930) (lf 12282388643) (lf 12282388643)) (node (lf 8120967193) (lf 138004682702958) (lf 8120967193) (lf 8120967193)) (lf 3227993)) (node (node (lf 32437539397651) (lf 123152013983772) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956087) (lf 116561923440716) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126029114627145898) (lf 828753600296828940) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 9328607260))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 8265006135112823734324) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 128650914381924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3293443) (lf 7010528450110397169700) (lf 3293443) (lf 3293443))) (node (node (lf 1433745) (lf 810731499703140376) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 12214796342) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 1130514567479771162) (lf 123709085556881) (lf 123709085556881)) (lf 3309873)) (node (node (lf 954862087250813074) (lf 918833285130780700) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638307581975) (lf 123152148201530) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 5682227753418909384712) (lf 14832853197) (lf 14832853197)) (lf 3244399)) (node (node (lf 1279039888305635348) (lf 819749698637578284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047604256) (lf 14362116182) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1958097) (lf 828747003763834900) (lf 1958097) (lf 1958097)) (lf 94567328596012))) (node (node (node (lf 11074183301) (lf 14630838362) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 918833288486420532) (lf 1515685) (lf 1515685)) (node (lf 5436448843) (lf 1130514566271811592) (lf 5436448843) (lf 5436448843)) (lf 3162383)) (node (node (lf 3288604689) (lf 963853888912834584) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1008906380142968886) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (lf 3408193)) (node (node (lf 963853893275631750) (lf 475164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322647) (lf 12885737536) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304993) (lf 828747002958528520) (lf 15101304993) (lf 15101304993)) (lf 3359103)) (node (node (lf 35736342700049) (lf 123156845821996) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933327044768) (lf 983142) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2056439) (lf 828753600833699860) (lf 2056439) (lf 2056439)) (lf 98965375107124))) (node (node (node (lf 1188963496839159814) (lf 116557561659476) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129204227498147) (lf 1053941275965554740) (lf 129204227498147) (lf 129204227498147)) (node (lf 990906280989769924) (lf 1130517865075179532) (lf 990906280989769924) (lf 990906280989769924)) (lf 3162395)) (node (node (lf 1812111379) (lf 10201530392) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 105561169854522) (lf 1450157) (lf 1450157)) (node (lf 5839052823) (lf 138001058709546) (lf 5839052823) (lf 5839052823)) (lf 3342663)) (node (node (lf 101715094462613) (lf 14227767324) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 954868682575216704) (lf 12953526425) (lf 12953526425)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 819738704393715736)) (node (node (lf 2617548835) (lf 981879285223211052) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 112158642585676) (lf 1613893) (lf 1613893)) (node (lf 8121147447) (lf 6272586621870053474326) (lf 8121147447) (lf 8121147447)) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 100064887078966) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 94566456524844) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 8634040113371674230868) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577650871) (lf 6272613645666841002010) (lf 16577650871) (lf 16577650871))) (node (node (lf 106507) (lf 119856096542810) (lf 106507) (lf 106507)) (node (lf 1053936882281627786) (lf 864791188308705334) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 1103475377126588436) (lf 1695823) (lf 1695823)) (lf 3375389)) (node (node (lf 10403094675) (lf 918817895323631640) (lf 10403094675) (lf 10403094675)) (node (lf 1581233) (lf 14630469690) (lf 1581233) (lf 1581233)) (node (lf 16577650839) (lf 1130534359763107882) (lf 16577650839) (lf 16577650839)) (lf 3342667)) (node (node (lf 101715631349909) (lf 983068) (lf 101715631349909) (lf 101715631349909)) (node (lf 1414162721943142426) (lf 981890279936835648) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7449960491) (lf 5682272791614206427148) (lf 7449960491) (lf 7449960491)) (lf 981868290979348504))) (node (node (node (lf 1335431) (lf 123154631229498) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 12080070708) (lf 12148121765) (lf 12148121765)) (node (lf 117661100425350) (lf 119855223963738) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105569) (lf 891813891624452122) (lf 2105569) (lf 2105569))) (node (node (lf 7527046280383705464964) (lf 963853888912588824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 864791190858891318) (lf 103915728511117) (lf 103915728511117)) (node (lf 1958095) (lf 1130517865746268182) (lf 1958095) (lf 1958095)) (lf 3326247)) (node (node (lf 83418980732527781374738436) (lf 83571340247064) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856916) (lf 1008922871206674490) (lf 169328347856916) (lf 169328347856916)) (node (lf 190221619183642) (lf 1130534361105285182) (lf 190221619183642) (lf 190221619183642)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 8456536092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672815) (lf 128656551526476) (lf 69823216672815) (lf 69823216672815)) (node (lf 827437) (lf 5903633724897170210836) (lf 827437) (lf 827437)) (lf 116557292929052))) (node (node (node (lf 4630618117) (lf 1053947873035026443) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 112162266251316) (lf 1368229) (lf 1368229)) (node (lf 129207314784459) (lf 1130485978969063432) (lf 129207314784459) (lf 129207314784459)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 810731502521712664) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 918834387998048310) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1130496975696117792) (lf 6107603027) (lf 6107603027)) (lf 3522869)) (node (node (lf 30238650343447) (lf 100059450884124) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 8456536122) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255887) (lf 6124985639985762959368) (lf 15101255887) (lf 15101255887)) (lf 3424627)) (node (node (lf 4228128799) (lf 94564711350316) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 14630551642) (lf 106115691323553) (lf 106115691323553)) (node (lf 1712305) (lf 7674539170375017906196) (lf 1712305) (lf 1712305)) (lf 963864887586111532))) (node (node (node (lf 319495) (lf 1106022) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 954862085505450036) (lf 1515657) (lf 1515657)) (node (lf 5436448781) (lf 1130485979237498892) (lf 5436448781) (lf 5436448781)) (lf 3326223)) (node (node (lf 11879456909) (lf 105563317338136) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381430828) (lf 100064014680118) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1531270608053633044) (lf 1130496976098770982) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178821)) (node (node (lf 13745439023113) (lf 8053538844) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345375905) (lf 828753600028393480) (lf 141302345375905) (lf 141302345375905)) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 7822338316140471222316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 954875277900152908) (lf 5033746499) (lf 5033746499)) (node (lf 2056371) (lf 7010528441314304147476) (lf 2056371) (lf 2056371)) (lf 954862086109429812)))) (node (node (node (node (lf 286731) (lf 100064887291958) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 819754092120686644) (lf 15235080355) (lf 15235080355)) (node (lf 112163408068740) (lf 1008922871609426004) (lf 112163408068740) (lf 112163408068740)) (node (lf 2105595) (lf 6272631660065350516762) (lf 2105595) (lf 2105595))) (node (node (lf 1155211) (lf 9060679780) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 981884780365168694) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1130517865612050452) (lf 5302214727) (lf 5302214727)) (lf 3522845)) (node (node (lf 12013723795) (lf 954846691940007960) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 15704342586) (lf 3959857203) (lf 3959857203)) (node (lf 5839167513) (lf 1130514568956166192) (lf 5839167513) (lf 5839167513)) (lf 3260753)) (node (node (lf 828750302635278484) (lf 112158642372636) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105565801316524) (lf 1008911878103760960) (lf 105565801316524) (lf 105565801316524)) (node (lf 58830516477995) (lf 828747003226963980) (lf 58830516477995) (lf 58830516477995)) (lf 83571944439832))) (node (node (node (lf 1597579) (lf 128649974464523) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 98962892079156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 123152148234336) (lf 50033081294923) (lf 50033081294923)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 83570937004056) (lf 647185) (lf 647185)) (node (lf 846773498580123788) (lf 112162400469046) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502292496) (lf 1130494776270176282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260715)) (node (node (lf 117110136283283) (lf 11543085084) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 117654455763002) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853147) (lf 1130514570432561222) (lf 14832853147) (lf 14832853147)) (lf 3490145)) (node (node (lf 14631002250) (lf 98967589650476) (lf 14631002250) (lf 14631002250)) (node (lf 12886466734) (lf 119860995244116) (lf 12886466734) (lf 12886466734)) (node (lf 61030076833871) (lf 7453160227091591118868) (lf 61030076833871) (lf 61030076833871)) (lf 9328951324))) (node (node (node (lf 9463472261) (lf 105561169854475) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 123157382692916) (lf 12416508041) (lf 12416508041)) (node (lf 8634058124478226456770) (lf 1130494775062216712) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 7084369463003828371480) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 954863184614424630) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1130512368859136032) (lf 14430150867) (lf 14430150867)) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 954863182198259740) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 8456699962) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034171598) (lf 7010429355525432049672) (lf 15034171598) (lf 15034171598)) (lf 3424633)) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 15033221216) (lf 106115288670369) (lf 106115288670369)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987)) (lf 94567328956460))) (node (node (node (lf 1368199) (lf 1106046) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 981883682867068980) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849541) (lf 1130494775330652172) (lf 121509793849541) (lf 121509793849541)) (lf 3277077)) (node (node (lf 14026940553) (lf 864774699795087384) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381414416) (lf 12885426234) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1098999269653364884) (lf 1130507971215212582) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293509)) (node (node (lf 1677910025) (lf 954868679756480540) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 918839885153534016) (lf 101717107974297) (lf 101717107974297)) (node (lf 6913024035) (lf 5903624713299868942348) (lf 6913024035) (lf 6913024035)) (lf 83571943637016)) (node (node (lf 123708011454609) (lf 918828890037256236) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 981896877409255500) (lf 14161584323) (lf 14161584323)) (node (lf 9224480056518695862450) (lf 882806691967041556) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 98965107179572)))) (node (node (node (node (lf 548899) (lf 1138746) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 116556689080404) (lf 1630279) (lf 1630279)) (node (lf 2105533) (lf 7231871359099246788634) (lf 2105533) (lf 2105533))) (node (node (lf 1155085) (lf 128652189614186) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1053942375476838454) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1130493676490096662) (lf 14027448519) (lf 14027448519)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 8634040080386325397528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 963882476215304250) (lf 12282405043) (lf 12282405043)) (node (lf 8120967253) (lf 138001998348358) (lf 8120967253) (lf 8120967253)) (lf 3424597)) (node (node (lf 1269787) (lf 116556688949276) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 1053947873974894656) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126030764498763978) (lf 828750301761896460) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 100059182235655))) (node (node (node (lf 7158066364012550996100) (lf 9060728890) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 7527136372163099492404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 123153758863456) (lf 58829979639883) (lf 58829979639883)) (node (lf 3252619) (lf 882806692772347936) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 7527046284777389129752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 1130507970409906202) (lf 14027448525) (lf 14027448525)) (lf 3211569)) (node (node (lf 117110136283269) (lf 819754091852234780) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 119854821228602) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224362949183415074970) (lf 1130534361910591562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391845)) (node (node (lf 18143888236557) (lf 100067101294636) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 14228062292) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040943823) (lf 6125012668180596998164) (lf 16040943823) (lf 16040943823)) (lf 9329164316))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 12080627764) (lf 11879620745) (lf 11879620745)) (node (lf 8634058124478159274122) (lf 1130507969201946632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244301)) (node (node (lf 2214731785) (lf 10201022488) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 981884782781349942) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 1130494776941264932) (lf 14698602707) (lf 14698602707)) (lf 3522875)) (node (node (lf 118209782161559) (lf 100063611633692) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 119859653066816) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510223393) (lf 8781316786604770230280) (lf 6510223393) (lf 6510223393)) (lf 3187075)) (node (node (lf 53328528777241) (lf 116559775957036) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 15704342628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2007267) (lf 828752501322055700) (lf 2007267) (lf 2007267)) (lf 94567329153068))) (node (node (node (lf 9739988966106397196292) (lf 1008922874092453972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1008905280631341108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1130507969470382092) (lf 114912724033677) (lf 114912724033677)) (lf 3227927)) (node (node (lf 7674638256168252833928) (lf 119856968712216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450159) (lf 105559827677242) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (lf 3227975)) (node (node (lf 2214797321) (lf 105561169854492) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 954868680830386240) (lf 12953526453) (lf 12953526453)) (node (lf 6778806309) (lf 6493920523659648335884) (lf 6778806309) (lf 6778806309)) (lf 810731504870522904)) (node (node (lf 123158188531856) (lf 963864884968865836) (lf 123158188531856) (lf 123158188531856)) (node (lf 15235342531) (lf 1053954470105088076) (lf 15235342531) (lf 15235342531)) (node (lf 8523817079) (lf 1071957876316946452) (lf 8523817079) (lf 8523817079)) (lf 100064618299446)))) (node (node (node (node (lf 1204357) (lf 116557561364538) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 8633895980591412068404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504854511622) (lf 117656200708182) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 210015244697710) (lf 7231889373497756303386) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 112711552868493) (lf 864774695634042904) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 7527136373262611120182) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695947) (lf 138001058545686) (lf 1695947) (lf 1695947)) (lf 3211559)) (node (node (lf 46731190542357) (lf 8634085116382599184408) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1053954470104891450) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054145634328) (lf 1130511271360757822) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3277145)) (node (node (lf 50029725442067) (lf 1053965465221333020) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956063) (lf 117661435084876) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 6494019602851450667020) (lf 876645) (lf 876645)) (lf 105557411463175))) (node (node (node (lf 2483101701) (lf 918839886428602432) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 864790091213045812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 128651317035108) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 7084360455804573614104) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 12214845494) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 1130517866014703642) (lf 14027432081) (lf 14027432081)) (lf 3375413)) (node (node (lf 7822230218758660702340) (lf 981883680853491740) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 1053965465221333050) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 5903588682303826657288) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 1279038238836817932) (lf 864785690750566444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 128657222615126) (lf 175926222913568) (lf 175926222913568)) (node (lf 1958065) (lf 7010456383720266088468) (lf 1958065) (lf 1958065)) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 14630871130) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 8043735278220454035508) (lf 1351817) (lf 1351817)) (node (lf 44535388921869) (lf 1130517864806744072) (lf 44535388921869) (lf 44535388921869)) (lf 3211535)) (node (node (lf 5436088337) (lf 981868287690752024) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 100063612010550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 1130512369127571492) (lf 14698569875) (lf 14698569875)) (lf 3440961)) (node (node (lf 963870386017198214) (lf 112155286781980) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 7010591510958326464662) (lf 128655746220096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821457) (lf 7010456377123196321800) (lf 17248821457) (lf 17248821457)) (lf 3383707)) (node (node (lf 53330676293657) (lf 11543543852) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 1032294) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023651) (lf 7010510426915794632724) (lf 2023651) (lf 2023651)) (lf 864790093561856052))) (node (node (node (lf 10268778629) (lf 116557561708628) (lf 10268778629) (lf 10268778629)) (node (lf 129204361715875) (lf 98964100382772) (lf 129204361715875) (lf 129204361715875)) (node (lf 936861435992506508) (lf 1130534357749841932) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195163)) (node (node (lf 1812127763) (lf 10201579544) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 105561572507706) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134471) (lf 1130507971483648042) (lf 14430134471) (lf 14430134471)) (lf 3162443)) (node (node (lf 88520954929289) (lf 14630469660) (lf 88520954929289) (lf 88520954929289)) (node (lf 864792845495992472) (lf 963875880085143616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 13208400242012121219142) (lf 7305577262904345001996) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83572212318232)) (node (node (lf 2885984291) (lf 1008900881242652716) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1053954471044661324) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523800679) (lf 7231817313704694988822) (lf 8523800679) (lf 8523800679)) (lf 12214951990))))))
set_option maxRecDepth 524288 in
private def p32848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29415b808b05163c5c78883ad076a0b9478386b51a7218bc23b846d0c5a1aa46968d3704e201041f2819d00313cb679d869c9e5318347964ef99e66058c7908f1b19823ca419d8f6918c2018c0d782a51a260a8468382b71e8e18bc339869d1e2633e41ac8ca91df23d260e4814a9e8f3ccc0b18f291e4206bc1528d131ed2318406c80631e8e33541508d07056e0a2c2f385dd0c8e1ad403a8f4905ca00f41da8c91075e061c16c83649e673d1c66a8efd03e23d1c7994f299e8e335479483ac9e93018c0b1817900ea00f46484f479e8e3da46304f479e4206bc1508d071ec60b6467c80c5054a344c15b8f11075a0ed47a44f119e4206bc1528d130542341c10082b706763d1c7884f6984b634727b3c2e51d4608ca7b2c7570d393d8e0e78f21035e0a94309860f07660ebc1b883de9ec31d6433f4f21835e3d7c16783af035e3c847afc6130c163d6e15782b301260b547ad4efd835e184c30580b9017a0ebc17f8efd055e3d761598f5b840a0a2277ec1af017a0ebc17f8d13076a3bf405f80b90516184c307860d0c16027c07480e501c6115469c8cd507be318469b8f170696018c0468cf905723c1a7acc7570de53d5e3ac865e9eab0b3c1e383ae835f06bc68e4f538d22078a7a8c0b71e9f3c243484f458c26183c1d683b3059e0f7a77fc5e70bba01b403783651dfd06be7828d071e9e3bbc66a81af1a260f0c1d6833b069a0d2c6548cf900ca080415f825504c208cc6728c610d3a00fc06b816b0c5e191c03a4eef878a0eba0d7cf051a0e3bbc1468ce5051e31fc02c808f056e183466a8f1704b631840518efd035e0cec1a6834b198232a467c80ff04023d127a7ceef1e0a341c05e80c1059e344c146828f19ca31fc7a6c05901453d267a4816302e205ac6488ca91e9704140ad4f4981ba3c5c0f086970c761aec1764f4780ce08cc34e862f0c8e036478b8f4502d6000c03a4f4580ce05ac0a58f4384663d0633c873f0d453cfe0a580751e7b19cc79dc7570c8d3ce63498f378eb219aa79ac30707bd3cb67838f2c9e673354794c3c51a393bbe7828eef1a0d3c861e18d1c9e3f184c307860d07660dc473783de9e0b182c0498f209ddf3bbc1da8f291e3e18340458f33017a030406482b505b20b3c67c8d1300ce3c12799c08b076a01b41d9833b069a0d6467c806704020afc119869d0d4218bc31b86b50cc23cd46898f3305c93cd678f8305078e335479a80cb090e126405b80df1a713cd666a808f012231fc66081b70f213cce066806d0c26183c68983df01a6036463f8c61009e3cc60bf80829e5f11b422a4eef9dde3ca678f860d19523ca41d780c905aa154c68384f71e4f3c9c77cc0f901fe3be2794cca900ca3c7c30683b51e5202f406080c9056a0b3c16a8d131a0e022c782cf051e0e3354796ce6f1a713cae04a8e889e530ecc1b88d1c9e4f01941d683af06760ad416c815319f219ec10082331e4b18fc3524f238d4a02dc31f86649ddf3bbc1d64f0d8c1a3c32790c2d505093c7e78b8cd51e3633040e48ca91a3a3c761a683c507593c6e3068f19812206ba78bc60d038607146608ca91e2b02447864f13840208ca788ceef19513c3e30681ae9e1b04340d94f0b85ca02dc35a8f098eae1972783c60d0c16038417286b50c5e197405b848909163c02782c60d01ba0b9435d863b0d2e153c2aa81e51e0a06bc6604f05836a06dc6488c7f1e07015c0514f019a663aac69b4eff818a0eca77ec0bd07653bee1ef83ae9df3330477bc60d1deb02440d94ef38946154a72fc5f71cbd3bc625184249ddf0d3468e4eed8bee1822762c2dd075d083e76286ce841b083410785ee9dd70e142e785269dd3119c2ac4ee782ae0d92772c1a103793b8e2fb86229d7f3afc3674ee1864e3b7e3a686c18eb61b0276cc5f31db1190e3a786430dbe0ee276ec62f0e1212b276dc4a90b913b6618b83329daf173c1934ed59d1a00da769c4c70a4d3b4630186229d9f077c1dd4ecd8c8a1b6c1dd4ecb87760d0436d86c98ebe1b22764c1db07751b0e36183bb0c861b7a763c75d1d8b1d7c35f4ec3861a0c9a760c53d0c391d1e3a385d08e2f1d4438b47218ebe1c8275fc75f0e953af626085689d77190c36683409d731a2c75bc7510d853ad601880330ae93ace16a82809d6314f4223847c9d5f180c1ce833e9d5b141427f8116865b0cb408481389ceb0fcc73a4eab812a12741f984569d5317cc1bb838906613a9e0bc810502713a961748ea38d3a3a863ab86b49d3f02fc2a74e9d894614142a54e9b8716187274cc0bf03e53a5e03884249d2b01ac075818501053a4e37c8e918e7e19e2747c0c3018e00da746c207041217ba745c071093a1092211c071093a108a744c49f08ad3a1e075817f03e13a1625380ca9d0712642a544af891212ba740c0eb02fe07ca73fc1791cfb041409d4e7b8a82121273cc60b169939de0958225006d39d604a849d08a1159e30786110ad1157e2b385650c39156e2af855b0c39399e04a83ed1ccd39ce24b8e7180e20fac2124e6f8ac239b624c854e9cd701ac24b84249cd301ac07780829ccf11ac24a84509ccb125c2114e6384160a0239bc75b0e6d17662f285d91cc3150430e4e5f8c1218843a581ad8ebe1d7208ac1150359397626984d5006d396e18983930705396610582d3047d395e5598511156d) (ReplayFast.packedGroup 6 0x28247c7893504de03242e481a10f9e32bc6558a0103a63c727e7c08b18de31a46358d1d01ba070c79147cf8c1a182c3e789f91392282449a858d0976068422a8cbc9f9318343058487091a124c7e08d31012a115425d854e9f1f0af430689f91f1e27227ddcf8d1f22067431d82bd1f923ecc6738d0118a2124c06c8fbb1f8631c27e6c1c3036e02dc04d8fcb8cba1d5c3294fbb9f923eea7d9c60b01260b541428fb31ebd3f2603686130c1e182c7e4809305aa0a1414483af07663d7c010834d01c6020c0bf83de9f933e347c8819d0c760af43098ce70fae03bc12f82ab19b207f411a869d0c5e1ad47e28c711f8f034c14b82e89f8b023c02780a29f8700ec7b78079046a191c00b862f0de6106a797c4951e5d3f0624884931a5d3efe37e8fbd816e19043334f6f8d3a1a94317863f0c8e1bec7b74fbb9f1a3ecc0478f91033a18ec15e8ce71a02314424980d90fae03a47dd80c91e5e340c1f3841b0de61bec317863f0c8e1a9403c800504693eee0368fb98932032a7dbc6371f6b198405b4fb3811e182c16a828507660a841a682689f6302dc32e86610c5e18dc32386f71edf3dbc03c4faf816e106c3308fad8e921bda7d5c2d519f93e3e7c983af07660ed419d82ed0d6a18bc32e869d016e08dc7c74fa985420a127d3c6a50e561bea7d2c6bd05d13e46033806919e53e3e0d18cae9e8b127c2a94f3183f60a2268ec201046918ee7c6819d19d23e4468e80cd0c7601b47c7804f04ce3d1468880df1e6233227a2c04f011e3d14352863f0df63e7e24c8f9d00ce18347978d0f0aa63e8c27b8f979a1a3e562be83e708413d1603682c71f2e0cec7988f449f1f183462980d701b63da66648e6f1a213cbe047860d0c163cba31dcd1d019a02b47c8819d1f1a33a41638067193a3e9467d82011ed2314c06b8cc91e363e54659823301fe1a8c31d86790296058c6848f87878a07c27b4c2671a113c36309860f0bce17741b283df075934767c8808f1f1a33a40ce8f9f1f4a33ec68e80c91e1a3da47c34f0d84020b1c0338f0d046a15f47d18d0c9e1b3e7416380670c1a1a8435286370c7e198437d80b71e1a33247378f8f1a2134767c68ce9033a3e447d28cfb0402023c7cf8f9d058e019c306860b0bce17741d783b306e20cec77f8d1d06ca08cc0658f930d4232cc31b8661016e128c24f8d0d1a1e15f42c68b49034630a27d2c08f0c26183c30585e70bba0b5414282a1075e0ecc14483710042009c68e836507be3cc41344f9f8c1602240458cb319f63bdc16a8f9980620a227c3cf9d058e019c05b86610c6e1a847cb8f951a1209741338f869f2f019c30582331e2607ec67d82d505113e5619d8f9707593e460ce8f9d1f1a33a416380671ebe31cc782808719f63e547cc8f9f016e0ecc06080c91e1a33247b48201058e019c3068fa31a1a15f411a8e6f1f223442786c1c3038a32cc7868c9c9f4718347d0c5050aa53e7e1008087058e019c306860b0cbe198431986370d561a8411a857d1a1a3aac687858d04e60a4c66d825d1a113e667ca83ad18e603446648f97878a34227cacf8d033a3e546888ce91ebe3c1467d8201058e019c19d82330d4218dc3308c73010e3e747cb80b701a23e646644f9d8c1a182c24884931f37343c7558d0c9f3318347374f978c1a3da47c98cb3038639bc6644f9599d23d7c7828cfb04020b1c033833b04661a8431b866118e6021c06a848d016e3e447b44f9381223c327c8c087091a1a9431f86fb0d3e18cc3808f8f093e128c6878d0d0b1a117c1f3843c9f1f1234033860d0aa613dc2828d0d0afa107a7b4cf1b1ed13e3616c83af07660dc4307861307be3e2e3068e6f0faf183c2e447cf8c161f5c3e885ad0f9d3e2605b865d0c5e1ad41744f879992336c6298f331939002e045828f01a6002a7c2c0750006052a7b9cf73091a317a7c1c6551f031d6435b4f7f812a12540654f779eee02da7bec7490ced3dee33b8f798e9219827bbc6631eeb3a440a54f73857a3dac78546bd8c7e1af27b8ce6f0b913dbe003841a80170af4306860b05ca3c2c35a800b00ca01a43178c9b19461aa475582730b1a32927b6c089011632c27b5c0e101b2317a7a3cf471ec60a347b4ccb3039232727b1ccb10392326a7a3cc97039232b2781c08f1e053cee3ab86729e67019401f80d702d63c8603a8f09816e3c243234efd875a0ed417646838e7e1a0a68ec6130c1e039477d41af8c163cca0cec6130c1606bc790808f033a3bf416c8d1d05563cce10582889a3b3bf468e8f1787860d2c1d64efd833a339467c81fd00ce06bc14586131dfa02b40588f1719aa3d5468982ab05aa0ecc1d78f2986760ed47b34efd835e3bf468982cf1e4f0be41d74efd833a339467c81fd1e42023c0d7828b0c26182c17082ab05aa0a240188ef71982022477e8f1d01ba33547778d1c9dfb0b543058f21011e0a240138efd090e032a78ec2b900ce02dc7858661076a18dc1d686a1067608ca788cf13076a0cec1d6419d9e4206bc1528d130542341c15b808b0516184c3078f1b1982067416c83b3075e0d2c1ac83b507be32a403281c91e51067678d8cc11e4206bc1508d070c1a34740ce8cd51dde0f1478e80c9195207247938ef989ee154a0cecf21035e0a946898f6918c203641508d0719f208040338ef91e36330402c8efd011e)) (q (ReplayFast.packedGroup 6 0x191c62c8c5b007e05bc03a4c9781b2034c7b58f2f188931660ce84930d3a18bc32980950c7618343058f6f0fae3cbc24a8e67188a115462c8087052e011c22c809c9253019c15e8c97188e328c0fe80d9092615f4319cf6f04690b9e45d81d3033a18ec15e8f8d0c1a182c2f385dd12520eb41b28fb705ce32646528eab04ba328c64b857d051a3de2173cf8d0c76074c45d89291f6e022c2ee85e7075a0d9419d819d0c1a182c0328fd3012a18cc6618eef0192115c01982e71dee32ba319cf8d0bba182c306819d0c7622ec49483ad0676179c0e983651f6e01947e98eab04d6022c15e82011e261a7c31986ab04e60a34133825d19be313478d849301b23d1c77e4fd381160af467a82011e261a7c31986ab04e60a3412e8ce09f6f3edc7e98fab1a053f4e03283ad0676067415e860d0c163aac1d782d519ce3404249857d046e1cf635086370e7a16d27dbcc9b1f570b541d7492983a63e347e989291fb6326a494cfd31176074c31d8f8d033a3f7c4948fdb19cd24a62f385dd12520d947d583b29253182c3068eab012a019415e8fd706e20f141d980c905aa115c6808cc700660f84249857d01ba071477b8ae31252052421086f71eda3eda7efcd031fb70b546788f0d1fab0dc41d94fd39f1a074c7e983c519853c46306860b012a3aac22a8c7908da34c2661c08b1176074c0ce863b057a3e34306860b198633d464c8cc51d563e8c2498cf2998718ec1338f3304ba022c45d81d3033a0af4306860b1e220a3464b8ce119863aac0e28cdf09263bf2799c0dd01b2312a45dc63b1faa3f6c06e80d911760f147ef48bb91763ccc100819d0b1a019c046863b057a0eb419d8f130d3e18cc355829104e53f6e0ce8f330b1a3f6c7ea88bb0922023431d82bd1dfa0724788828d04ba3c6c6564cc384ba330a788c20100ce09cc35486ab0c5e18cc35a869f1e220b927ebc37d06ea0eb277ec067057a02dc32e86610c5e18dc35a86a11dfa3c4a7afcedf0c113cce7ed8fd5033a1244046863b057a3d7c7828fd7198e3ccc1338c509e670714799825d19b13f5e7ea8eef078a02f41d6837503e13d8e7eb86549ebf3f5445d8067033a124404681d30c760af4309828b1ebe0aac12d8c5101b23e2478d8f629ebf3d7c047828b1fb63f5445d819d092202340e9863b1f1a182c16a828919e200c40fd8ef71fba3c7406e80d91fbf099c6254fdd838a07246554fdb9faa22ec0ce8491011a074c31d8f8d0c163f6c64d809305aa0a141448cf1051600c40fd8c951dee037464981c31e393f6e04682bd0b1a0804133825d188e325c06c828d04e63f663558fd79f020ba27eacf8d03a63f4e7c58f0c9df70a346364e9580a23a5245dcf8d117633b24d9c1c91e3632ba45dc19d1f1a18ec0e98efb19ce163464c86130c163f4c66283c5075a0dd41b6826704ba313c1558cd7051a283450589cb117626cc2fb8167061e3b8677086089fa706747c6863b03a63264248808d1fa30af47d1c1c504ce09746278f3319ad3bee64c80650922023415e860b01260b541428289051600c477b8caf039233c466280dd1f1133c62f385dd1dde0d941d941d39f1a3bec0e9464199ea15f469741d39f26067431d82bd1f1a183c306860b1eda3e8c32081d319ea02543e785c91e5e12547338c6f08aa33c4147804708b20ba47c1cf83013927ee3ac865485cf3e3431d82e70f9f03840698cf71e5e31ba173c19d1f1a182c3068eab19e6124c7c8863b057a183c17382e90d6a18bc7e889fb0f9e3d7a173c28d19ae097467641d3833a3e347c981d30c823ecc7d18f6d13520b9a4fec28d19c2097468c42e7833a15f410080670c760af46978fd305ce16be0ce857d0c7618342d785ad0fae3cbc7af8c7913fa273406981a31e393f4e0ce857d0c76183c14787cf18f13eee19d8f129f6718343058caf197a15f47558cba8c833e8c7c98f6d03a618ec7c6819d0c1e12442c68fbb195e019c2be8cbb1f660a2c146828f195a31a412f8059189203642e4808f00da03a424b8e73084a029c65c83e108b2010421e870700f219043284fb38402019c7d94fbb833a3e8c2c684911f263db431d82bd1f1a3eec4d48f9119e60f9c1488fd305d21ad431786ff1fa211027e9c60d01ba03846628e6f19ed3f4632e86a904e609d40ff81a319ae02dc12f80d9189d3eee0ce8fa31f263db431d82911f751916322875d0c453f3e4d48d309f9326a463c4fbb8402019c2c68fb3857a0b9e13986a90d5618bc31986b50d3e3c4c19d83ad076a0b9a7d1c1d3033a3e34673857d1352340277ec33b1df93e3e15e8f8883a726a40e94efb8c16024c16a82851f663d7c03686130c1e013c071825f04ce020c155817f05aa3bea7bcc08b00ce080468e8a0984e61a7c500c7590d5527e67bc86a09393019c68e49a989463e8a49ac08f04df03a405141d38c763eec14881d31f76022c7c68f911f26067431d82bd0c1e09bc65782011a3a1a7c31986ab04e6163465e87cf9e5e1722137c60f0b923eec13781d31f1a3e440ce863b1e5e184c13582ab057a1834305825f0f9e16345a48c29034226a23e7ccf518ba347406c8ea484df074c7dd8f93033a183c306860b13f22724504858d0b923cbc65e81a11269074e7dd808b1f1a3e447c9819d0c760af4307860d0c163d7c7c58fc91f9e0a3c06989f91392) (ReplayFast.packedGroup 6 0xcec15d860b1e620e6444b8ea51733019c3058b989e63019c305884905ca1ae43a486a117333c4c1198f31196116ce7548caf00ce1adc6598cb7057606c430581c7076e037457d884717320b9478583a50d72121c3a486a1046e3f542d98cc09d531adc7d14ae9878632d235bc30703621adc520cfe3075d1ade17e8a41196e1adc3058a0d07320c1c4e949bb941a0e944dd4a838c162a0c1c983a517312a0e3058aeb07322aa2520c2631f261adc2f385dd0c160d8c52082f9141a2a0c4dd4a418bce17741b186b70c1629045548b9915070e9468a4a418bce17741b186b70c1634541cc839315d51ade30582fd139506c60d88f1b1fed17561ce8a968b5f09041b041b19e3632d465981b10b5e32dc30588310516183452080bd01921754656828d052e32c4634828705ae0084053854f0c1e12ec2e445d5836216bc659860b10620a2c121825b189203642ea8caf196e32cc15d860b105e20ac73c86b71961290615d860b036220bc418882b1cf20a2c1428cb1051a3fac6568c490486036465786b7840209dc35686ab0e921d6435086b71e260e7417645af8516182c7828fe31e3632c465a8fd71dde3dac7f588e31956324c0b58c4883633c6c0d842f5860e0eba0d8c1b1196909b63008622836306c47f185ae836309b40d88d0b04c609b468a41b185ea09b465b828b062a33fc0d886cf0ebe1afc1468fe7143f0c3c19242f59e360bd2382cd230922349a18ac0910c160c522eac205050d0bd619d826d196e3f8c1d9426d8516184c307860b072209b417a833b074a0e4c44b889517323c6c6588287050a00c410582cb195e0f5c19e837d02b6324a18ac28700623bda17ac26d072206c4367875f0e960a2c30985e70bba183c3058a1f07320c542ea80911f260d8c55483d705ea0a1467e45d58516182c65887050126175250fc26d07220a2c30588971fde3e4c65887050bab07ec14343158c160c541b88b991dda2e5a18ac60b15d63bb457441b18bce17743058fed072209b41c3831506260c3c3828f931fde0e6452081b104863f941b48aa883633e4c04886130baa18342f385dd0c160d8c50f81b1066529062f385dd0c1629047f28ea906c6287a520c6130baa179c3058a4115520db4198470585161834307860b1962024c1438285004200d4102820b017a032415a82cb05ae115c6568caf1966330465e829700ce08cc046849118d21a94053872b08b21c1421e83e5197211dc2e4426d84da3c6c5418ff507323fe465a8feb048609546248caf1966018c06c82e79e260b9c34e4ff9995a0a346598ff784c632d27fac3910c162bac7f98cad051a32cc13185e70bba09341b04a839e36182c1d2839317322a0c7f9c25d19692a0e2f3860b195a3aa4541821b187d3fc618383d69fdf179c2ee860b15d60d8c12883689fdb0e14189830f1fcd3fae130825b19660a346564fe79fce3fa678d8cb68363041c0d84fe79fc63c6c1d7860b196a3f961b88377143d3f8e16e82cf00153f8618983a507093f7e0728f028ebb1d7c3ae8ee28cd719ac3ac86489fbb0c3c1c286cf0ebe1d2c3044fdb9962163465e4fd58c1616ea7e9c2b70572339a7e8c4a70a9d3ede1708fa380163de616e8f758c16129c2dd4f6b869a0eca641c0e31f8932066418c8118ca06d46344c81837606dc6404c83990632ac0dc8c6a98b30c3c62c4f579fba324c0e18c949e8f331c0e181c519623e4c64d4f1d9eea019c33186a3016e16cc11c4f0d816e3d5c3554efb8eae1aa231fc63f1df631c277ec60d0c16340c7558d0099e3024c16a860b050a0a2414581fb1e39325e306860b08aa3c4422c803b013531d6100857d047126ce0338f13046e15f468048bb8e921a823e7c167029518fe14b828f19b118ee34a86378e92192a319c58d19e918be306860b0922124c67a8eab19e5074e03280b71ef6054a005cf8d033a1834305863b057a074c45d800b19ea32643e780951d56019467984930c5e18cc673808b0c7e0eb419d89b3198a3bbc064845700663bdc65781c901fe02dc33086370cee3be40a949b38116124c7e8463f80163e3445d8cf5033a18ec0e9862f0c66339c045860b0c1a3aac679849319320af41e28fa3198918be305860d1d5633cc2498c9900ca1f3c15e85e70bba0d9478683ad19e20ed416a89b319ce022c05b865d05cf18bc35a82ec8017074c0ce863b057a3e34306860b0bce177403382e706ca3c341d68cf10182032416a8c971d56115c01983e11dee002c6518c9b092615f468e86a50c7e1bec20d400b9eda182c3068eab076a019c15e8cfd1a2e32d410084930afa072411a800b0d4231d431b8f2f0cc2346c661c0e1016d325e17388bb1a310b9e12e82e698b30c94107838492531d7c367463385aa16be7ea83ae85cf22ec0e9819d0c760af4306860b04ce0b9c7558ca519c231740fe80d9007e16bc17480670d6a1ae431786370d3a192c1198075067605ac1d683c519a116be145828d1e0a340a173c2671176067431d82bd0c1e0b9c6708cdf192e124c2be85c9189a337c0338f2f1f8631b2173c19d0c7622ec03382bd1f1a07f41738c5d0c823f0469780d90c650b9e0fe819d0c76074c45d89291f1a0b9c307860d0c16025462c857d0b9212a424a8f1108ae021c14b80330b5e3bdc7d94c598c76325c0fe8067033a0af411a869d0c5e))) (q (q (ReplayFast.packedGroup 6 0x33940648fa8a00319843a486a10cba1d5c3238d070126225467c8391203a018c3059001059607f480282890466058c013803106760cf40ad8ca8a13b182c253909d21530b6c2dd509d894e072c84d90a1213a42944d4905b19ce326c0b790a7867a3cfa852d0a31a5e3404244905d1a61428e247848b1a06417469a50a185760b14674509d894e072c04480630c1602dc33087490dee427484f90591a01427e30684a70aa613dc0e580891352416c67390951935427630684a70aa613dc031909d07ce106284ecd0320ba40f284dc4a72133182c84bc2d10b75425607f9093867a074a848c57d1e45423e0b1815ea11b15f45a4429d85960a72219d079013210cc845c19f003140ee147903a9db7183c76d503ba07641e2844d0671eaa334a68bcd21075e0f0c68b508399de420c1d7508786760eca833c0950c1a182c833508587da039c2425067892a03d48338456a1070f0c6764d27833a349a840c063206234b283fc60f20fb09342e4507b8b4212b283cc03b01393ec62be8fb0a0e341c41385063812a1284306860b20c541de244806307ce106a83ac0d9019e31ca839c29104e141c62d18276a0df126c2dd506388ae00a483150618c16024c144802720c141b663d82af20d70a3c4df50638c1a182c04a906308a94186309860b01260a1414480cb040a4182834c4f702c60572810c0632041419e01480caa0cb126c7ea5063897e032a830c0e90565417e049860b05ae0a2401a860d0942115a81ec0630c16340c69a8093112a0b5c06d903ca0bb126c82dc60b20b30b5c2dd503d851233d410282c519c202dc01f903ca0af31fc7978d38a0ab32a469380ff20a70e040d450519a66333c7e0848d036e3c42827cca1194a413621c9032a0973c5c67e46678cce02da814c58d087240a2824cca909223292823cf6b1faa410a822d04505820b0c7ea8d26a08b3dac67f8fd51ff9410e77e84911a0d41067fe90409e0318343058f00a08333fc1618d26a07f02dc81ec65d0eae191c03c503b88b2115281cc06302d6053281bc063007201e281ac1af1fb63302819c58d08813ff61608ffca063010403c502f8c6e1c32816c5bb1f1940ae0db895ca05309d42d4843c88730b041c08015002e06a421c82769f63018c7d8502782d62832812c16b1e1d3f067e08d33091e34da811c65d016d40860028078937f0edc1c089bea03f3ffc15d8cfea03b407416382c919dd407667c82c51a4d406e14582e8a03315f468e4f239e4608d27fac60d0c1612442498ff49e9b163467f4cdd851a31dc7a68cdca02f16ac00550158eb61d163a285d0a02708041c0828b04e13fe63068ff907260e7459c50118c1a2a8c5c483a515e940160319004a01f18dc35c500d9e1201f2805c0d72013018c03e500789ee15542a65005807e01d2801c16b01ae0ae479f50019a0e0a646724fff85820adc6854ffd8592341a7fdc3b705d93cfe0318f850e561a941198013000a3cfa7c2c0630c9e19ec7c249f993f208da7fcc60d15ae0e645474ff599a23aac6674f4f816e3d3c0f34fef9a160cf464e4fed81fe07240458381067a06947878feb9efa1a027f3c72b0d613f5e7eb8cc08533081414c4fe58dee10627ebc3811a0d1bae3a486ea8dfb1b6437e429d811e182c14e82849f973f2c05b4fbd8cbe02da7d1ccfb0702342a7b5c09311290a66305809305320a1a7a8c063019e026403b8f318c6e195a787c0ff02953b361c082709d530b3c1d74ea5811609c2416c82d016d3a861cc83b89cf30b2c14448958c1622525ccc7610da31d6c3684a0d80c6035c0e281e102963df434a4a098e261b6432d46598d621cac32c42a5811e039c1528f4c93a73d5465949bb8e2a1b7a44bcfbd0e25225610582d30511211e395863c905f3d440f2482d8e7e198a3e8c7d1192a05dc62347d182de05b4625474f8ec21c8e3ad87228d9f3b3436747158ea21d3a35bc665016d17567c98cb48b671d6c38a41b1861e0c9a0d7c1b10d6e06bc3e88f0e84630ed430585b2835f3aa43058cb7046206bc1da85b39506175473c41af83623aa465b82310b661adc65982bb0c26183c41683d7035e32c47b68895055632bc12d8201189209cc06c86a91d420b920d7c60f0c261adc7548cb7046220b41ed81af05ae3e2a416c60b105908c60d786b719663aa465b82bb0362179c2ee860b067608f4657836106d2019c1b8823105ae33047c58cab038e0edc06e88471e16124c4d48cba8463019c6588f6d0402282478941af9d521adc0d881af046232ba0d7ccb70fa2184c307860b035e225441789cb141a0e644e9837107ad20be309882e912b32dc30985b3105f0aac1218cb4905b2a0c57d45b38c1626ec4e5423183621adc3e88ea90c26183c11885b3076a0f5c1ed837106fa20b23e8c6130c16024c04782af0fa120b635b8cb31d5232dc15d81b10c1a20b45cc869d0eae1ad417280e11cde32fa416c82d0d6e3aa465b81b10c26182c1d2833d141a2254417482d8d6e3aa465b81b10c26182c4e5882d152e0cf4417cc9302b600c4144825d055516ce65786b719663aa465b82bb0362184c30585b31956225c73c89cb106220bc57d839d152e2e6465a86a106ea1d24356827519620a2410282b301ca07c244bc5b319563aa465786b7196632dc0d885e70bba2a0c1b08375112e03340f848979506) (ReplayFast.packedGroup 6 0x155480d842f1a5e01c44d48ca501fe05bc0a686730cee1d5c3a486910d020694471908f1a6e123469a8e6f19a2079c0db83b718f6343c04782cd19c1238e65282c1214e33d2217c2370872406c30684870a9e0e043058491091210bc21b8b1f11c6423c25d8d3891c7182c30684870a9e0e442f385dd11c642647e0903719f226a419e8369152d238e1c886130c1a179c2ee860f0c16425c4d4836904622bec1ed81ed1cde238c0b7907aa12f0e44309860d0c1e182c6988d0d1cde333c1ed9095876e2bea80dc60d090e153c2aa81cb00c6105c247848b1f8234d4737906519a20b440bb8d0f076e18ee03e84af8c76079a21cc2370582072c04480630c1a02dc32f86610eb21d2433f86ab0e0219dc21c84af106234bc4d484a320363292257c439046e0b0404481cb00c602dc33087490cee1834803855309ee408484790b5095e40a469789a91949423e30590a8a0431834803855309ee018c81b8ef181fe3bc2257c60d200e153c2aa855309ee08dc16080890396018c05b86610e921a8433b865f0eb21aac32e87570e120e041c886130c1e42d41008277086a40a481b9021095e41ec73784bb07b62c8c578839d1e2541ee7e78ca6a0430b4481050379a6626a465450298396022484a5021a00e0e442f385dd1faa34cc03889a919c20da4654833d0ff1401e25184a71a6510e611b82c10112072c03180b70cc21d2437b865f0eb20e043068439200e154c27b84190d56022400b858704ed401e11b82c10112072c03180b70cbe1d6433f86ab0e0210e4418865d0eae1c243238381093234d4810907b04ed3ea603189fd800e01e2418c3810582072c04490288873182c41884391a6e129c8544831906208dc16080890396018c05b865f0eb21aac1c0900719ea343c10089fd04e120c611b82c10112072c03180b70cba1d5c384860d211e0b3421c8d37094e41942a78d350aaa12c221cc237058202240e58063016e19843a486f70cbe1d64355867f0cba1d5c38486470702183430584391f5234b420c8459086a117c27b9037106209d42a9828b017e129c0538c7ea11f182c8038d37094e425a803c237058202240e58063016e19843a486f70cbe1d64355867f0cba1d5c384838108723ea4031860d1a5a106421a84f704ee154c10084a719f13ea6031860d21163e0e24c84a71a7134b6031860d0832401c255423783960224306860b046e10b404a8eab093e115422b8459006a0fb47d4906320be0a2414382cb051634b47808d0d1a5212340208f111f06423a696c493091634b482b908100823cc404e50638c1a10b41c886130c1e3bf4249848b1a0e341479790631cde31c41688cc707b606dc67d83b712d53ea6306849f0aa613dc04a860b08ae0fb41f08029006a3aac1c880631f52225482f8289203a0b2c05b865d0cc21d5c3a486470dee420485c90b119e542e603184189f53183424f854f0aaa0254305845707c2115422c842d00c63bf463686f30dee1d5c3a487090cc212ac05b8d05056a418c7fe42378396183484e8fa9046e124c7e0848d0922410c03889a91a6a024c44a90491cde18bc19e8cd12006343c1658ce0846f3ea416481cb0112018c30680b70cba19843ab87490e121bdc33b82371ed6340c85b8d011352128c80d8c9aa16f3dac031860d07ce31b424c8d050962401c20c4c6d80c6183484542379f520b240e590ad086608dc0e582c90112018c05b86610e9219dc63690b580c6183467989a90946326480dc55301fe13dc778c16f029931b604982c900c602dc33087490cee19743ab86b5072218343058c6d018a03242a984f7216226a48598ef120360a1a778c0351de142ce0318fef193a05bc0a850b1812619843a486a10cba1d5c35a86470592018c3058d0d211e0a2c143803103f608141198cdf06760cf48028ca302c6056a847c2c905d131b604986130c221834307860b050a0a241458027040a0acc63684a30a9e032c83080e50ad131b632e87570d6a0b241748d0c846f024c16480890396018c05b86610e921a8437b865d0eae191c305841718da33d43208235046e07ec00b800506760cf4144842100ea329406284f7211d31b60448063016e19843a486f70c1a0f9c6368cd70192422e2a984f70831335e049865d0eae191c031860b0512081466b803f00f131b61f3809300c602dc33087490dee1834305857d084213dc2a980c9051207ec79144338126022403180b70c160b2c14c829d050a0a24145802703f631b467084331a5d3386308860d0c1e128c2a780cb01ea03c42b444338cbe1d64318865d0eae194c044806319be31e401f843298db022403180b70cbe1d64318865d0eae194c636803f19c233d463783e721153386031909098db197c3ac86310cba1d5c329808900c6338463683e70076422e8458098a15b0b2404481cb00c602dc33087490dee18346818ce7215e34044d484a3215a326a857c0630c1a0f9c2be842120ee13dc68290278932154a7d4d09d072218342f385dd0c16341c69b8093112a33e47d48fc1091210dc4d48d3906d232a4737823101fe0cf466a8a970342409a7d4cd070126225467c8391203a072c04480630c1a02dc32e86610eae1d2432386f71f5234cc4d484a3195242b62a980ff067a42ae27b81d29f530f9c04980630c1a182c20c807909ee00ec01f855318fe)) (q (ReplayFast.packedGroup 6 0x349c16e8f1f075d3f4e11b84330c1a154c2a7900d210e066c2aa84f7011201cc3058cef1a42349468590571d5626a482d8e6f1fa61f440e18d23194233fc354843701fe080481c86730cf21d5c39f86910d5e078c0d08276a10f184430789650b8615a2806c433046e40348478d27091a421c7c68d0b057a1aa2843c4330c1a153c80684a90c22183c1669087046e10cc806908f1a4e123485dd0450d5140362548433046e4034693848d215e422400550afa03a1aa2844c60d0a9e184430790879eaa15a2838cd211352328407f81c902de3dee05b8f7b02994036219860b210e08dc219819b0c1a182c76d8d210d523aac2448d229db7182c84146a9833608dc04480631a4226a465081c902de40320cdc60d0866154c27b82370112018c0cd8edb0d52423c6938f8d0926342c82b82bd038605dc666c0b70cba19843ab87490c8e1bdc03b800708311aa676d819b086608dc0448063199a349c2498c6d0d521bdc3a48661016e070c00590578c1a415a666c43303363b6c8449071091e183411b86131faa0b7416b8d251a16348c67f8f2f1cde31dc1578ccd036e0a3c49750898c16421e15a85baa1070b742dd50719db61834219855309ee0224031907113fb02dc32e86610eae1d2432386f713fa1062838c2370c1a070c7ea82dd20af34947378ccc9db7066c30684330a9e15542a984f7046e3b6c793c48b00c63f5416e8b1d08320f841f3904b1a45066e126819a992f065c0e18f57199a0d641d9444f9ed618342a985dd0bca33fc1d983590a11066e21982370112018c84c8d270926113c7938c6d0dee1d2433080b70386066c4b28cd1199a0b3c84449658c1a39bc7aa8d24833708dc21990991a4e124c044844f1e4e018c63686f70e92198405b819b0346070c37987570ca6182c2169071192e00ec04d843512c931b624984170c1a154c27b806318da0f841f3904b0c82107a825c60d0c163d1e04a84569e4f0ad416182c7203a0ebc6738cf70786024c07a8d179dfe032a636c49318d9113e11b84332132349c249860d0a9e15542a984f70112018c68b844f1e4e15f47a38cef05863d5405b81c319893c9e03184330c1a154c27b854f0aaa08dc84c8f271a4d3d1e20b860d0c1619042be809508ae339c01a8e789e4f124c58e841e889f124c20b860d0c16197433087570e921c2437b84ab0832107c22c83e1089e190268bc2370866426469384930c1a153c2aa855309ee018c1f38419163b1bcc3ab8709096110ce11b84a3094e10cc690800b019208dc2518d17086708dc25384990866349400580c9046e12642198d25075e0f0c68d4433894e126430785c9049a08dc219849f01922c747938d23075e0f0c68c4f27894e08dc69380c90c1616345a4857d21052c7611b84a71a4e10cc161849f090e03240448063034602dc33087490dee1a8484182010afa41dc11c90871a4510ce25384990c1e10cc2e446a9857a0b1c6744433846e10cc7b5904b19fd10ce11b84a71a4e127c24c84870192030c04480630d523c9c58e8433053a33fc6738f55058e42bc7a38fbe886708dc63b84331eaa070c6354b1d8c22025c22f848116393c9e3058d031a463c9c1424b1d8c162c7c59185ad16391aa611b8487019202240d181a10d521954219829d19fe0ebc1e18cfc886708dc2538d27093e121c638843318dd1aa611b84a71a4e127c2438d0319ea10ce16384328cab00ec1f3845f0136195c32a87490eb21bdc3858d2c846f18342f385dd0c160e4411b80cd01ae036406780db1ed2325c1c09097011e1aa458690a91e22415c7378cd1199e33144d4909906d2325466a90b9867a163454b5057961a0e442f385dd0c1634d47e7907b19ee0da419e9099152e163469c4b0d8932128c69846a9846e035c06780db212e023c06c8f69192e0e0406686a92152426483890571e5e33dc2be8b0ca15301bc16680ca8d53127c35450978c1a31f47378c6aa0e318343059099085e39bc6688cd5198a1634846442f9a6a34e42c6842e9ed318347b44c978c1a20c47378cc7053a31aa418cc7d053a3412354c23701b6033c06c84991f0634d46888c7d053a34141c0858d049a10ba21cc67f0d561c04418442f8c16423467b42378c261834305823704d60b041c0842f085a3aac24f854f0872325c35488e31a1a40ac788908f212e025c1478f010b620abc4e6502b8c1612348548f008d530254306860b093e115c1f68eab1a52022467982010082018c03c86470eae1aa48384d2b8b4609c264bc439085e127c11b83810c16124c2458c9721521a7604a860d0c16127c22b83ed07c200cc014854f08aa12ec160808900c633dc6958201008201e432387570c5a1a7400c8f1301fa03fc19d8c8f194e056c0be8d1a992f183482b8d391cde40ac66a44398c1a10bc24f854f0aaa154c27b80950c16115c1f683e108aa116475582370582072c0448063016e197433087570e92194c38486f70cee42e46948041087242d44718d0d09563c44147809c91c70254306860b08ae0fb40148455059a419c06580e71cf510e621780950c1a182c24f845707da3aac2a7845508b20f842a984f7046e0b0404481cb00c602dc32e87570e1219843a486f7217234a4020865f0eb218c43298555040200640cf84ab192d10be11b838103960224031860d0872121c2a9854f09ee) (ReplayFast.packedGroup 6 0x349c24882f501ea032c44485b1110919560cd860d07022c744128ce0889f067424382cd082e123c17a90670b863f0217ac60d1a6a238c2a7419d890e122c2468489211e3c020ccc237059a06640ce81cb12ca325a0cec199046e0b347b5806f03360224031860d0c160bd45c28f55075e0ecc1da833b06b2113c7ea819d0caa0b0c05b86610e9219dc63c80f520ce032c04788850b1a1eac66881b718f519566828cc7193603d40b580ff0196283404781b718e1113e04480630caa113c16180b70cc21d2433b8c79092e3c3a63cc06319a640946534b8585ea066411b82cd00de066c0448063161a3f5482280b70cc21d2433b8ef11a4a349c07a90672042032a227c44f1a72125c69946559a0a125c680444f8936129469842f5833208dc16680890c1a105c32a839107663c5c19d8b8505ea067463c80ff0aa6113c27b82c303a52e1632a823703323dac0cd808900c6129c0ce8499093e341469a82c3170931e632a8237059a0ecc1ac81991ed6066c0448063194e326c83382c3194a2e1605b8fd72002197a32ac199046e0b347b5819b0112018c5c28fd5208202dc32f87590e0231e432a4b85846e3dac0448063094e410405b865f0eb21c040cc82370336022466f8499093e3e0c7eb8d348cab33fc6928d2720ce3f5c6914199846e0b34037819b011218345c28c9f0396072464b8f5501e2328406585530a0a023c04a88251a4231dc69181990ca940b62b4854e993f40b411b82cd07660d6419d8f171eaa0e445c28f6b193e423c693502d970a08dc166806f03360224031860d0c1640b482280b70cc21d2433b908f1de2349c6908eab19c240861528d229de30b347b5806f0336183430585530a9e40844718ef107022cd4412858d19c234ba778c4f700c634042828ef1193540b65c282371ed6066c04480630c1a16fc82080b70cbe1d643808c7919fe349c7eb854f11c6348a63cc6610e921bdc32f87590cfe08dc0cd808900c618342a9854f09ee238c20c8c79002a414a787cca3204a333a64fc08900c633f416180b70cc21d2433b8c9f1e1e05ac6654fd787ce40ca7a6c381166a2ce42d68b329a5b06a4001807899bf127c63cc6610e921bdc32e87570e123dac85b8d02970b129c254907f046d1aa66908d010d5234ba17ac5c31a3508de11b82cf05e92b4e16783af07863d5466549f993f202da219c2bf1e250a96306860b01263d344424237886608dc2e38d24846f10cc0cd860d0bce177430581cb046e121c2a790990aaa0a9458e8eab13520da48248ff9170a18bc19e8ad70b622b4a5c2c0730c1a34e48108e6f0ce61f4466a875721112c763068487033634c4737905112fd0a96306819b032e105c2498fc11a72419c1658fd7160d08de0e584330112018c58e9099203a02dc33087490dee19dc11b8c6d216a10cc58e81cb0112018c0cd9099203a02dc33087490dee19dc11b8c6d0cba1d5c34886470c1a153c2aa855309ee01cc2f385dd205241ec73782a513520da464a87d11ff2079a152cccf02ee078c80281b719be0a9463c42378c1a154c27b8063046e408258ec19b0c1a182c06180c90932127c7c18b0d19ee34d42be8c29166630ac2c68399215a2e1418082848d530e042b3c58b166910ce696843319de0224031860d0d52154c2a7909909ee155480e9071163a159a354c19b0112128c253849f1a42349c691857d07ce41dc35490178dea40063ac8700886710cc696c4870916123424490991e0110ce0e584a90336022403186110c1a183c30584330aa6153c27b9099203a02dc32f86610eb21d2433f86ab0e021bdc33b85671a5a408485a80711d5626a4814904f0ad242b40788fb181260b2c0654d2d8c1a154c27b90990112072c03180b70cc21d2437b85670cbe1d64380865d0eae1c24323854f0aaa182c69984ab08b234b46978fa9812a1152696c19b01123ea422f903318f20a74680456780c608da219c1cb0336022403184a3094e127c80e80b70cba197c33087570eb21d2438487010dee159c6798cf519f20f9c2198d2c8acf02240e58063016e197c3ac87010d5619743ab8647094e128c24f80c703363ec469785671f5210ea7d8c0890396018c05b86610e921bdc32f87590cfe19743ab8647033618347d8838103522ccc07c8015000603fc2be841900ee41a46544fb18112072c03180b71f624002809c063016e19743ab864700f20014791500d8c16024c7e9c2851dff0c0c0654d2981e207ca354d033087633fc22f829d18ed159e16280bf0186022422c845b08be34a463c829d00b6340480980a6886740cc22f8ce7053a31ba11bc4170832107c1f083e72096190469b419b846e066c06680d701b2033c06d90571ed2425c1678f55075e023c66983c30932345a0cdc60b08663bfc2b3819b05b240b20cdc5671dfe3dac0cd8433046e18343058d211a163aac847901f0e0a1aa22b3ceff201a1834219854f046e01cc16689651fa63c5c1d983590ace03d43e8819321521dfc0d087709fa710cc77f82cd1faa18342a788e3046e1c1485d4eff9fa6421c77f9016a1131a440f34effa10e40340cd860d0866154c11b85e70bba259484482cf01ea0ebc1d983c31dfe0d94065850502ae023c6678c7902ee06dc3b850879fa616ac0cd82370c1a182c69090af1d561c127e9c433046e349c76d8fd29e3f)))) (q (q (q (ReplayFast.packedGroup 6 0x3d9a055c10100fa06640cd808900c61834305857f01563dac80f80b70cbe1d6433f86ab0e02040c0ce858f04de34946938d211d56348c152858d206610fc00b845904e60a2c1478c7701d202a2137cb0d203e15fc044860d0c160e0459a882503521f5c00980fd01fe09c4145828f051a3c44137904f0b1a26a4697458f833a040c03e857f0112018c080819901563dac80f80b70cbe1d64380865d0eae194c0cd860d0c16163c6928d271fae348c04a8f2f092a40ec63b458f833a040c03e857f0112018c080819901563dac80f80b70cc21d2437b865f0eb21aac33f819b0c1a182c1c08b35167220940d48015002603f4138828b051e0a343eb849904de16b477c842084df324463f8ce500ba09ba0cec0ab1ed633f40ce80ab1ed601f46828cff0afe04040cc901f0336184c306860f0b1e3fe48088e6f07b5163e7b580890c1a0cec1a78c9b0aa603fc855419d81563dac03e84991a09040e03e857f0112018c080819901563dac80f80b70cbe1d64355867f0c160b6c081819d20de34920cec2db00fa066c044860d0c160e0441281a9002603f4138828b051e0a348378c8f18fa338c847805d017e028a081c2db1ed6182c8378d04815701f42bf810103360224031860d0c16040c80e80b70cba197c33087570eb21d2432386b50cfe1aac38086a10b1e02ac0ce8d251a42349c7558d2320660f94319ce731a3d06760cd807d161a40742bf80890c1a182c1c08b350352004c138828f1e2206742b3c63319f1067603e857f0112066c1c081a9000603e430688231672018c7898d1d00ea0cec0ce816302b64152055c58f00fa15fc04480630206407405b865d0eae191c0558d251a4239cc8188d1e8157163c03e857f0112018c081901d016e19843a48677216a163c03e857f0112018c081901d016e04040cc860b0d52024c2b380c5019202ac8588f890516109401a8286833b183430585ad033a2cd2055c1010112018c05b865d0eae191c78080ab00f11aa62c781031a0e3bf421690ac8acf024c080860b0acd163e03e857f0112018c081901d016e19843a486a10cbe1d64355867f0cba1d5c323810103321f5c2c786a9070233bc80c8d268d53066c044860d0c162cd459c882503522ccc00980fd0b5a09c4648908105160a3c02f826f18fd163e081901d00fa15fc080808900c6182c2c78cef19fe349c049857d1e4619560fd828705163e222c7c07d020615fc0448063203a02dc33087490dee163c67c8ce718da032466b458f833601f4081857f0112018c80e80b70cc21d24350865d0eae1ad4080860b0b1e024c7c482ed05163fe4143833b03f608ca2c7c4170c1a341c4d9857d16660e9461545678512159c142457f8396070c82b41038afe16f40cc8fff020201f40cd86130c1a179c2ee860f19ee349410081cb0702040c1468ce304ba0d841eb8ff915e915fe2de810100fa182c67b8d051a4a0b1404982d705120a140e5856783f60a2c081410183320404005810100fa0664688860b0936420a080c07d033234440cd808900c6342c0e585671a260b2405b865f0cc21d643a4867f0d561c0433b857f1a1a113c0808f6b209a33ea080c4971a16072c0808ce88aff066468581cb0112018c2b38d13059202dc33087490dee01f42c78f6b0afd163e6898d11093231b22b3c07d0332344424d819b0c1a182c2c7844f20b633ec7d185668b1f066468581cb00fa344482e857f91c633ea03ec19b0c1a179c2ee860b00fa121c245848d09123c048158edb0b1e3aac4d48d2319ea15fc84e458f891a122c2448f01033618346908d2f20be418c1c08b068aff0da46528381067a2a3a227c60d0c163e6a03ec4a90332183c03e85c8833b0e6417640ab8112018c05b865f0eb21c040cd8039000e001401d843b020631fc22c828b0155040e0448063016e19843a486a103363c2c119833b1ff1040630685530a0a13dc859407d9ef201f40cd860d0c1604047b5908f09421294354410180fa18342538101039607246908fa11941040603e8101094e0224031860b020633bc82d82b919fe16ec06080bd1f120a2c1478cdc820701f4080819b0112018c15d80b70cbe1d6433f86ab02060e040d4801320e5040e03e81010576129c44241018b5606640cd808900c618343058d0b1a1a072c75584a520b6343c8478cfb1f46428459a8b39016e163c599865f0bfe1d642bf867f0e7206a43ad810302021d1203ec4a90332183c2e4844f0c16420c227908f0c1a01f40e585530a9e13dc2aa8f2680fb113c0cc808900c6182c0ce8fff016e197432f86610eae1d643a486470cfe1bdc3508655070233bc789807900fa0cec00381630b76106406284f70292057c65048e38112018c0cc8fff016e19843a486f70cbe1d6433f865d0eae191c135819b0c1a3e8c41181a901f2005400180ff083201dc8348c9c833b06640ce88e321420ae467748e3833a113c442c60b20b2022403180b70cc21d24350865f0eb219fc32e87570d6a191c0cd8ce719fe01e40018005035208cc1c982ec833b06646858cfb20be067232ac19b0112018c696444f8952066430782f5894e172211bc0c90186182c144828503f60a2c7b3419d895206640cd808900c6428481e80b707ce197c3ac87010882168421d419983361834305823700de0b340cc8487033a113c8238fd50caa) (ReplayFast.packedGroup 6 0x6bc04a8eab089e3dac1528633036602b405981c7093e154c2a7904b08aa0bdc27b83e108b23e4c65d8cab0ac2106465f8edd0de506ce305860d1d56025403a860f0d5232ec0d980330ce6115a354cf1b00ea018c3068cb31eda330406c8493016e19843a486f70d52412c1f0908a8d53183c339c4950b9118ce250908e889f182c30681af1d5601d4031844f015a02cc24f855320960bdc27b83e107da3e4c65c8cbb008218cc03c444f80fa4284305860d035e3aac04a842d00ea1aa42278cbb19e603647c981b3020e19ca354c07d035e182c30680950d5206cc0198e888d53428432a842d00ea018c6608cb3195e3ecc24980d920263dbc00782348cab182c3068eab00ea018c250905f209600cc1f68ef7197232cc65d8f6d0082036403c86470eae197405b848b0b7a32fa0d7c1af0e0a06bc80e807d0d523c6c03a8cc10ace32cc65e8cbb195e02342488655039a26a4649465581b2024c03a80630c1602dc33087490d4226a4649833d0caa08ca354c1af0d521c167b58f1b0acd1c061db81e08d6b343c67d858d1a251aa60d7807d203a3c6c20b8fc100ea18343078cc1197a32bc35481c71ee232aa354c57d011a01d465980d900c63c8c0fe8ff3195906be2538f1b035d19fe19e81528ce7328c3398c8a835f01d465e807520b632c42c581ae8ce70cf40b38f3e85ef18342ee85e50a12154a152cfff203e33ea03ec075035e183430585bf00fa32dc6938091036600cc152858d1d12348a152c07d054a0b2c67f407d8b7e1844306860b00fa19cc7b582cd1e360bdc2b384a9012a115422b9085215119ce03e80750c1a182c339867f012a3aac22b8cbb006606ca33fc6730b7e01f478d80750c1632ec2b3807101260b2c7e946738b7e407403e807500c61834305855309ee19cc216809508ae00d401983e11dee33046578fb30926108437d872b0d4a39e403a80631a3a32c2339c07d0c1a154c27b84170b7e40742ee85e50ce63e4c2844673882e3f0403a8063198232bc65e85670afa0f9c14c8421195a1bec0fe872b0d4a08d22b3c075206910fe04581d285ef01d40d78cbf1982419c7ed407d80fa03240618075035e183430584991f06127c65f8d350366163401882891a0901f603e80c9018e030c03a81af200e338424f843f0b1a34ba03ec5bf0cfe3e4c03e80c70c1a030c0d98031019219ca03ec0c90c16030c30681b300620a2408380f91f2601d40d785e70bba0da424f807d039a32a4652858d193501f67fe80db090e01d40d7806300fa1a7404580b70cc21d2433b856700c615f46548c91067a1f3a03ec0db090e0324061806300fa34dc67a82f7194a3234100808b067a059c78e8ae68d3b341c2be8ce68cff01d40d78cc10cfe3dac2c38cb08cff01d466082c901b6121c0d78caf0afa19fc24f8fda8cff01d4031829d1f8631a2339c5e70bba08fc12483628ca70b146734633883215fe7ac8646854b01d4306860b196e33fc04882a4887f01d4306860b19760a9468042f780ea18343058cbd1a060a967cc81b2833702dc76e865c80fb018c0468fbf20ed01d603a80cd01ae036406d807d033641d46648d11011e002c16e849b1dde345a0cdc07d00ea035c569419999de349c306860b1a4215f4614407d80ea036406d80d700fa3da2080c2f7019501f60cd807501b2033c06d807d0b8e18343058d111a4a34e47a6883080fb01d406d80d9019a066c309860d0c1e01f424d85c3020241d4685808f0702208c06582db19d206642c78a8f07ae3fbc1be88df02b604140ba8c88833301f424d85c300ea036c06c81011a160e040cd860d019a41d4047882301960b6c06b8cc90bce17741b4836106e202ae0c081f080fb01d406d80d90b7e344203ac19900ea002c03a80ab090e3b6a03ac0ab0332066c309860d0c1e182c152807505ce10fc03e8381166a2ce42d88e6f07b633541db8af480fb02ac03a807d0c1a182c3828d271d56124c58e40758ca601d416d906480eb194c05580b3090e01f403180730c1a19fc2bf8d210aa6415c737850509ee32843e880ff207219cc3ab864700ea0104319457f8cfe194c2bf82a50332066c309860d0bce177430783811cde0f6c2c78af506d20edc4d48cce8cff194c15280ab00fa066c306848f0cfe348c82b8f2f18ee06dc4bf467f815601f434e901a8ca70a94055848700fa066c30685e70bba3494847838119ee194c83d8fcf067a0da454746538156121c847807d091e1a7469a457f8156121c84781991a1601f468882a50336184c30685e70bba183c2bf8d0d1cde26a41ed83690b1f3fe4808457f815601f40cc848f0d3a343a152c0ab00fa06640cd86130c1a179c2ee860f0c160a94173843f0afe124c2489043012622547378b1d07b63fd475589a906d2348c1db90108aff184c30685e70bba183c6938d070126225473783db19aa0edc0bb901111d20dd41b0443f815601f4306860b1a72124c2488b1d1d5634d2173cf9d1a250a96055826f19fe0a9477e842d21390a9683190a284df121c82d41019a2233ec16b9060815706640558101001508de0318236820302ac03e860b05ba04048378cf70207129c84741018202040c15b80ab033b0b741d9833b075e0ed403182e6820702ac16e810100fa16f41d9833b075e0ed4031860b1a0a024c44a8f05051233dc14581fb0572)) (q (ReplayFast.packedGroup 6 0x3940138e8484df01f405886130c16024c16b8285051208141598027051642840e5808900ea09bc25380cb01c6314c03a8c4f18963ccc03383b71e150796662906b18dd02c603e80750c2602c462e8d030702079414c85d50556096c68c42999a06343c30982af18f60a3c4e041e59a060e0467a820100ea31740358d0f2142072c04486130c1a183c30583db19a20edc06e8afb03ba038c02784a70a9e1554041816303ce1a5c39f86af1a5507766818d0f0c2641b2058c60d016239bc058849b00fa42840e5808900ea184c306860f0c160f6c0ee8c4f19ce33a4662806b01de0e041db80dd10222bec57a8437016e19742a787570aaa1a440f281e7036a06dc0b18c8518de015c04141dd8c1e184c03e83db0162126c85080890c1a019c2a785530aaa06740748457070208040ee829d0b1e18cc31f82990caa0b8c66582710d5a1d243508233073a273412d82aa8c7f179c2ee860b091e10dc31f8cce8c67182c1db8652853b01d462583b715dd077603e80b100ce4284307861307b6126c30685530a9e15540ce8457070203a403a8c53199201ac027858f0c8218cc32a81dd03b234247f6829d19391956305865395f610d425d8af08c83179c2ee860b091e10dc686863f95f626a41b482308c6701d4629829984020e0403381cb01120a6222bc60d0936153c2aa85530c1e184c1ed90a100ea314467d8cc7076e03742c7845715dd163e02785e70bba163c1b481571cd1115e0e580890bce17740d081e50d2e1cfc33180b7086e429454189a906d1067627b806703960224309860b055e18cc1c0820108ae067431f8c6b051e034c4e58271086e3c3231fc6410702067430583b701ba26fc57d895b051e18fc21b8c8100a640a4633817b1cd1190603a8c4b20d6311222bc38100ea314c6648c73036e24ac149845719b518ce0e580890c1a182c67d8c71198e06dc06983b70acf07944ba89710d2e10dc41642a58cc602da14ec183010506763068af5138a0edc1478c6a816301f4309819d053a339c1c080b1054a1754155825b19d90a966748ce719ee184c30882af090231bc22f828f13850a7603e819d2142072c044861300ce02c414e82a5070208042ea828b0556159c138825b0d621cac3328d1b0912330a2eac0eb1f89159e30982ab08af096c68442a5894e18342a984f72142072c0448cfb1a0a0384152429d894e18342a984f700ce428430986110c160abc240845707020a746888c7d051e272c4e2843513850a7603381cb011212242b38c7301c202dc814866118ce1d2414e8fc88acf12241c080eb00d6035422f902913860a3c1498c9d19b605fc029808288af129c306855309ee42840e5808919f631c468280d3054b122405b909f0cc234043a4829d87ce3f9214cc0b70cbe1d64355827105163f120d9c489016e038406f8cc8833b42840e5808900ea313c62f8c5118a6019c07084890702080405b865f0eb21aac138828b051e0a346228c4d011e016405880e5014502c6308860d0c1e129c816407d9fee01d403e8089036602c4305809305960a24013828505160a7414c81cb054a113c1328075033a3172227c0f5092e032a0cec07518c21244627806703390a96058860b01260b2c144802705320a74142828b036602240e582651f823e4403a8c5d033a08de07a8fb8836702c4253860b01260b2c14480272019067603a8c4f18be313462282c5008a117c06a81999f960272058c60b0162426c81a81cb0392348c6778cff1a4e32844d4858d1a4206642be81a3169102c603a819d213640d40d982a500fa179c2ee8369016218343058381046e33d46528d3700ce080407f833d15362a5c2d682390946154c35284f70e5619ec0a942378bce177411b42a580ea01f42ee909b036640d42f3819d06d20e041528cf5194a34dc320833d15290a960d9909b206a179c2ee819d046f0da411b4261928e0e744ad42378702099403a860b189e311c85c8c608367426c81a85e70bba06741b480b100ea18346288cff1a06339c64d806701fe0cf40d984a30aa613dc0a986790e7e1a8c12b8cd903fa08ca0d9cd070c16340434e858515c506760ce909b206a099403a860b189e315c62e8c61070216344d4908d18b506be03a8c4b01be317a0cec07518a2098467e40b181620b0415f8cee8163194c67f407d84ca315a03ac07d036601d416c83b306b202c47aa8f1b1ead02c60588075054a01f2058cf1b00ea3dac081856680eb3c6c2278095035e06cc05680b100fa01d4306860b195e32cc0ce8cb105aa0ebc1d98289076a0cec01a823708ad06760d78075196632bc03e800b036602b4058819d00f9113e78d844e88ab1cfc337444f835e06cc05680b100fa01d4031860b195e32cc22780931e0a0b54144828b075e0ecc0fd8f28889f01d40d980ad016201f42b3819d19610a963198f8c83673c6c03e82a51e3606cc0d7807d00ea32bc65982b90caa002a0d9cf1b00fa06cc152c2d907660d2c03a8cb4836706cc78d80d901ae01f403a89d3195506ce0d98f1b00fa0ad41d78075195e0ae45748cb283673c6c0d7807d072201d46598cbd195e06cc24884891e3e32fa0d9c075197a023403e8063016e33c4330856719621d2416e86a11f760eca0d7c07d00ea179c2ee82cf075e0ecc1e185d506c901f603a8fe900fa01d4031860d0c16) (ReplayFast.packedGroup 6 0x1a360468fd68d130b14814467f810e3d42227c071089d19f60e290388cf307148014677810e41e203cc06300f101ee031807a80ef018c03b423380ce08ca04ec087013909ce0458272834f02240d341a9811206a220ec0690839106e034841a8133021c04c443d811a10f220cc069083110860348420883f01a420f423980ce08e20a9c06502a50536032814c829f01940a7415180ca05420a5c065029510ee046843a8137021c04d4277811609da220c08d088109d604582748ce706040d9466f8ea21d1a336c7510e7519963a886cc8cc71d6c34445b18e9216c2330c7490e39197e3a4869a8cbb1d2433646558eae408a2cec7570b39194e3ab86fe8c971b9437146418dca1b5a31fc6e50d8d18f6372868e8c771cc439746398e621c9a31ac7310d1917463af85d08c671b6438946318db21bc2317c72b0e8118b639f871e8bcb1cfc34b45ad8eb216b22eec7590dd117463a185d0803318f400c45d58c7200622d8c635003116b631880188b3b18b400c443380ce10ca2cdc0ff00ca3d220d2c1c3034916660498eb2865b0174196459780e23992228c09508a1029e04780a6866b17cc19a43378be60cda229c09508a5163e3058598847f01bc11f428981260a22140c09305010a0e0498282850b024c14245678126398a143c093050d13be2f884ee8a6f182c2ce44f58c1a14da0adc06d02b5057e036815e82c301b40b040a5811e0292051c08f014502a604780a882bb01b40ae44f38be213d2278c5f109e113b62f884ec88af17c427944398c16166a21bc60b0b2d0cce2f98332867317cc19c43318be60cc208ac091022906ae04881aa884f01c4213442980e210a2211c3f3084510be0378e5880eb01d4629442b80ea3122212c06d0302056a1eec06d02f23d2a0d2c08901fa06d40d243d58aae18ea1e8c571006d0bae32587490d720bb2173c06d02fe056a171c38d05550b7e1e8861c853b0aec06e829c85433e04355429d876e0baa14cc02500661092138c071085509be2a7855109ae14da127c6150c360f5a118c3dd0c2e0f520fdc6d90e0d07963ab867c83bb021c0698297008a026203ecf1b00f906be00c88470d49040e0488236816f01d462a407d80ea01f405b8c49049e32d205bc1af016e01f40818f8a836701bc1a7815a835f01f412580750492315205bc0b700fa01d462b824f1a2902de3078613016e0f6c03e8f6b0c1606bc6878cd11a060edc1c08aff15f6040c69b85ad15f106be03e80b70c1e184c1ed82531ed601d4629810304dd02de03e807503ba01f403a81b303ca01f47b58f6d0496072c7b5904100ea182c6308c51092216341c0882b08721d6432f80b70b8e06ba0f2c07d059a3dd20eec24b18ad06ce1258c5c833b3c3413b407d80fa32d403a8267189102c602a8e6880fb01f403a8c5704ce345203ec0b100fa183c3068f710339020e0358082833b183c309807d07b602c485081cb011201d4306819d18ba33d46878d3719a2019c1db80dd036607740f2854f053a1a5c39f86bb1ff5079624382e283bb343c66880dd011218343058c7b046206dc064897912ea153c2d88555105d06ce668807518ba01ac307861307b60b7c0f281dc833b183c309807d07b602c403a819d03f609c40d98c4b04ce332a0d9d0a10396022403a860d076e037414c8cf9189e18bc0d9854f053a1a5c39f8663016e01947c889a9193106ce30781b2853303741db81cb011218340338299092202dc32e87570d220a84171829d0a9d0b8e03380930c160324142828b1e150a860e5808901ba019c24880b70cc21d2437b83b700ea1834150855309ee40a462389a91f2a316a150c09300ea182c0648499050a0a2c7b9429980ce03741db81cb011201d43068c610532153c2a984f7053a1a5434b87490e7e19dc33180b7091e40dc07f867e853b1554071804f00d6079c0b180828533019c049860b01923e0c142828b1e0d09c685081cb0112183411880c90a9e154c2aa84f704e2331466a8ff518d6019c06980b72052198464a874913521bdc7ca8cce84e3072c04483b701ba0a6463781b70f3e09c214cc1cb0112019c13881b718fe124481480b718ce19847e4874907ce15f437b842084e31834305856683f7183c85081cb011218443068ce919920b9c689806704e20a642a7855309ee15a40fd829d135232747f780ff1e86054a14ec5dd0bca3434284857d1f3e3e9c11a41fb8126182c0fd81fd050e0a8466d423580ce08d214cc0671992024c30580c90932128c1448d111a1a07ec06f909084e3019c0e580890c1a31cc06880b70cc21d2437b82310192154c27b9029193a26a47cb42318126184c3058f5d05090676307861300fa0f6c05882df046209bc035819d03cb023c07180cb036712642e4419d80fa02c4307861307b608c4157829903ca183c309807d07b6428430681b30932153c2a98555033906ce03e80b10c1e184c1ed82310c220a64306902d0402019c1c090a10396022424384a304e21d6432f81b3085e34c2138c38101121aac21c8271051e31fa14cc613055e182c6638c71076e06dc49685a312e909be03a860b18c23144625858d07024252118d0a10bce177430586b519d233ec7d182e71a2620ac5a68afb073a10e4118875906d21a7c4d48c751a1902c6309807d0c1602c404982d7050a0a2410282b304de))) (q (q (ReplayFast.packedGroup 6 0xac0b0880518ee1e746718801012200ac173816118ee10943d681a10856021443b80910126386c0478d8f07120ce42f982270f960a3c1e68e20810b17f418981a1028a332c048802b05ce10940b08c7702b6058c04a808f010a0e841d185170eda14146ae8e291b1e36f4713803d019e01dc2478f088f5b33743d64ce3805605844028c770f3a2004314802b02c231dc0ad814506fa338c1c883d9071221dc66e81a1011e02447058d8f037636f243bc0910f5a21dc3f681a1024636f2671c5fd0626338c66d87ac99c733742fe831319b70684665c3851d761b4a63ac5f318e9201606083b3005604640b08ce10f3a05144028ccb100621141c487eb0dd233661d2888899971e746658cd90f35201e2d3880699972014015815b02fa1e740a28ccb19b30684015815b02fa0f740bd816319b1332e08c8ccb0f420e243ca86e9074a1eda665c08f01260e4c3748e531b461e541c682950f212016402809500fa332c30e484587ba00ac0ad817d100621143d54ccb805600742f985f10281201666d8804908b332c421480587ba00ac0ad817d100a211431387ac908b332c314862710892016313880499c302540488cdf89ae13d266ec5170f51336e2aa809500fa030c137c09104dd336604a808f012602447058e291b1e386c6ae846301a20a5466ac03b00ee3cc433b46e98bfa0c4c19386e9068121d643a851711052006400851710091f762fe831307263b2a3cec7dd0f39332633787628fbb03041d987dc98ff0e2c64648398c360f7a3eec7dd107231fc015816102b61f7441c883503da0f744138517103e133c2778307049d1f7641a8cd90fba1fe4186802b02b60514060808f012217f41be83ab102633241a086cb0cca1b0436f8327077606d466a4cd980560dec0ad4cd79b7e33560dd8d9099a706d40db8d7a9993204c66487f89073204c3fc80c10756332c40987f901820eac047809107ba20e41ce8ccf9c4a368c0dc8dec9997023c6678ccb19a3368c0db8e34999f02447128ccb872633261ce883882973cf40a54cc780b6029a662c157099e13b4661c5091983128c7384cbf8422084c2f74cbd891e0f9c2109017088132ee24883e70afa108220fc57d083d32e607f8c98996f05bc0a84cb58bfe1882659c0f1019532c602980828ebb1d743a54caf89b2140c1fb85ee995b2cd420c4cab82de35aa3a7c74f0a4d32a607980e51b05329e15c82bd1bc132962c686e49947117c04d4ca18b1a10f264fd02f09591d160258744993b024c16a80ca8cd713943358076993703ec07f8d6c8cd719ac09345ad8b5a192264cc0651ef5325e030803685430adc17282a11d49325615b81ff051a09ca649c10d02c1324616a83aa991f3adc36f4c8d85f20f7a645c13506f20cca644c53f0c39050e29f84ec827b050c00f813c882b0fcc74b440b8816008c20a4c858a7613442774c6d8c1631b2640c60706c531fe183823098fb133c2784c7b861a0e741a04c798a7e31de26784ee98eb0e2430e4c73862e0cd2638c573006d31be303815706c531b6313861c98d718a479a4c698bba1c2a633c6290c3931861798efe853709ec14d8c510b91317e4dd83ba98bb048c0df4c5b92521a1a62bc30f070d3156102828298a70be41eb4c51893213040654c4f85aa0eca626c08d09221952625c08f01ca032a624c61b08f9311e29e84f4988b016c0524c2b9f523d1c1f68e7a8e5f03cc3974c2993f61bd25c2c41b169315fc03c4b3981e63ee259ac57f00ed2cce02780a4963b04340d541158a660452412c099104a078a586c11303552c1e1ba816095f306540ad4af5820e06aa408c3eb10212ba67d2867a87a315cc1e84ae38aea17ba569c17502de36ba54ac3f707ea17ba541c6fd0831067604582c107020672506c051010527e62a0847c93a70cf407d84331e82052a1e6c3d3079a18724e5c4971d2d27160fe90051e5a08ca4dfc317066126ce0738f02935300ec232897f80ee3cc404d497182fa04e23d8c5370f61259679d8f528e7b1cf44e4492d82f207c2495c06d0195238e067803b00ed22561618fb4910b150c30e465f859e08da10fc1ff04e6197c10f45d583c617942ea48478aae12aa418c3e3083120be2db80ca905b04140b0482b82ba00cc138482593f61a4a411c6f308212046251873e8faf0b7474247d18946141421447cf8cba195a3cfd009205e12aa32cc0dd0376010c32c475f861e0e0a3adc46501351d662a184ee8cb30a3c32c47578aae078a3a8c497098517162e2861c8e930aa430e447988f202923a3c035081d1d1627281268e8705347f581a68e830fac138473f8a0a09c239dce8d045d1ce631b80788e63129473846f181b21bc2397c56103ed1cae082815a8e4f1c24255471f85ba0ec238ec3b507551c4e31b90088e0f18dc03b470587d6104237fcfa50c9d196604c865904e51bde07981f28dc70adc37146f387e20fbc2f746f1891a12b2374c6c90d7d1b9615b828d0dc707fc7ec82728cbf197c35646d981e6130a36bc36702b91b360698f630131166e0b5859a86cf181c1b0435f86be178c1b346c79f4e106a35ac04f01c6020a1eac06307a9066604381988d63019c79146af80ce27e2355c5fd1fb91aa60688fcc8d4b01a47b746a387e63a2a350c1311ced1a760458ecc8d37036c255469785763fea347c08d2065) (ReplayFast.packedGroup 6 0xee43c9c64b0ecd1dbe3c9876e9017193437c88078832001c03b48058c0e2a52401c2b90d611a963528234900307240e58eca8fd717a42f682148fd307f43eec2c704691ce639c870c8fb7008c014802f006a397427847cd8912116c21d84010dd61c0a3e5ce8f1d2d1f262528e968f8f02fc05e85ba8f8b11c43e1c3ed08a11f060e480ff02a51ef607280a28f7713643dcc3fb0bdd1ec605d80b907da017c01b47af82f205723d6c2bf04711d0e0e480ff036a05943a1473d8afa163439e47a98bde1e9e250859107f6114a3cec79d0da91e863d087a7115604844c947a7823a048c48547a1918e250408f8a628eef15a425d840e8edf1dbc3c181230eed1e4e3d0879302421e9a3d0c11f023a1f9a3cec6390a4d1e6e26787958c0e17ba3c8c62b1d351e3622384828f0b0e741dd43cb9c82392c2c68e4e810b0214047809305f2089c1564085810a0f2c3de4085810a1dee3ea85a711210f3e14b8da0852b15043ce4085810a1f041e7877b06821e8414a88830a7e16a43ce8784852b023c04980910342386c14a8d8e8f1307b41ef477b8f821dec3b98787812a023c017801d0f111dee3e083cf0ef615043b9477b8b4e222a3b9c5a90f090f3e28b87c10b4e155406188790682153a127cdcf1b7a06dc6bc417d8f0e1f0a042c08502fa093c3bd82910f760df43b983cf0a361f121e7c3410f920ddc3dc837d0ee602443c883cf023a06846d281490f8e147463c87ca8f13104424147878b4a1f323bec38b07b11dee12782910f7910ae186811d064d0f3e015801d05bf0df41bb8138849f05f412782de8797169c41442df805600741be83770efe04e428e88270a36207c63c85151041093e1bb837d0f1a021405c802b003a04e421583cf078a0f2c0f9877b049e1df43ee87710be214fc16f477d8056007409c808f03420e043c38d7b051e37aa127c0b903e60f2c1e283cf0056007409c80930122093c3ed877d023a321c6dc81a1100614e416f424f8056007409c808f012602443c481a10f621e1c6ba8297049d1e1e3b883410f0e04743f5424f849e379c6e9833d0486376a3c4cd8d1bfa386470e833d052e38441218e0e8ef71e6c3db83a50f2a0a2c047801d012600b411787af04361ea471e442b8f4200ac1be801d06ee04e41458085011e00b4048842b0f5a1f743f48d871b1205943bd822f0f12086c6c547ad86fa0ddc015801d027210ac060808f0f591fee6e581b71ae11eb61c083b30f591fa614782930376382412a8e048fbb023c0488d6d051e0a4c6dd82551b691ec604780931b3e06e46f147ab8e9a1b0450f47a99b360a3c71f479d812a023c25d84808857024c215879d036e06e46e6479d8856023c0498d75036a36523c6c0c1012a0ecc03e47858b4e21ca1a0c095012214ec1a0424f849e1e341e28dac8ee31dc43ce877b02461e123cec11f023a1fa23b8c7710f2a04843d4478d9b4a35ac0db8da6849f36a41c08da482fb20d4405824f0f6a0684443878d0a7621f40be831302460c9c35f81ad11360e94768478d906a093c3da81a1110e202c0608095011e024467084f51102134443e879d0a1e1e34285888d03da0ecc44d83a50f591e76015801d02820de409d476d8be2187238cc63f0e31093e12787b487b3023c04982ae8683134427a42e7811e024c158424f849e0b9c047802b003a024c048837d06ee1e3409c87f1023a35b46da82931b710b9e047802b003a024c048837d04aa0ddc3c681390fe204746b68dbb051e36e2127c7d5011e024c17387d50716023c0498255055d05f61bb87f0810b093c04280c1076605f2173c2f9055905f6015815b02fa1ed4047809105ce38941ee8cd082fb1ed40c0817d0f55093e3ce8085049d0a461c583d8849f202c1d2889a810b00ac04282910722056c1a083070c361854127818107b510ae04780930122363470381bb1b710d063ce82910856203c1cc87fa8523021414883410eda1e443d0c5a70f5d1db630d83d9811e024c1ec43418522021406083b306810f6617c82ae868300ac0ad83410c3618540be83dd07b10d0601587ab084a0b9e0478091199d0a46042879d05221fec30d808f0126201c3dd82af05620b8410b83b90dba1b0450f82270fb50a46042861b0f3a05140478093062617f417387a106821b2c33286d10dbe396c1dc82e105220abc3c842e781820eac3ce802b02b6058405c808f0eda0b9c2a281f70f5605f466880911c491eae047809107431eb41d042e7908a0b9a3b6c5fd0626051466d408580560584670879d0182201404287ab05ce0ecc015816119c2200c63b815b19b2023c3b687ad03da21d23d6ccd31ba206e46cc476d811e02446df8d9110ea06ec0f68e0c85cf1e743d588030bfa0c4c0a280c1011e0eac42183930fba0d0466983850da21b2a042c02b02c2201463b879d0182023c048808507560b9c3cd87fb0342203c1cc8dbf1b2206ec70684251c490b9e173842b87260e9442942e7828a0b9c0d08313011e02441c28dbf1b221b540dd86390fba3b4c42042e78bfa0c4c04a80930f521e84263839306821b2c36890151cb615ac2c487b0810b00ac0b0880518ee1e740ad8145018202140f683b30ffe0b9c2fe83130f6e0e9477183a39d761d8a173c08f01220684173887f074a0e8666b8e0c85cf068426385270e5219047f08870810b)) (q (ReplayFast.packedGroup 6 0x1882472c39311c9000603480009ee72bcc1d28aa09ee30e747b7c39915313db61cc8383173218927b5c6650ec53da6084810b0bdd3d9e187830d15211eae3d58eec9ec708040ce4c0380da0ebc1af49179c322e12489cc030a1a146c489490d921a143428d89169807242428a8c028a1f2edc47e850f1781301e4ec851511692436603851512193a3e7478bb486470c8c2734f5d82b61422610c5ff18410ec605e83b09eaf0fac2134c6b86ee31aa63ac62b18e93d4e79a833087ff0ffc5d44f51848e0d927a6c7930c411d3e30084c90e9e187a3e9c0bf0aa512f62d387d2896b12f425a80ca9e9714446024f498b4a27c27a1c40708ad3ce63148ff09e6b088c11580369e670df46354f2f940a168c61e4f298e423b4a505c5a70b3e282a793c0e11f1d1c6638c84e69e1b3c3435f4f238b96149a78fcc8f07753c767678c8f991e0c9a78dc49f0a95138601a84e09e2f2a541384f138a12128c2a74f11817e1542787c4d90bdd3c3639085269e17127c2294f07824223f2674c15719d1146647e851917a53c1618685fd067d382661284c7182136265278d891491364624f855097772eec6c88e09176d2eee5d88bd30a1a2eea573c5fd0bf22b9a780c51d0a2223d277fc8f90a2a2eea77ec0bf0a95399673284829df3049c79c81e29def12941384bbf8a222efa6f3c1db1bcd3bce29d84d109da32141f6805f081d3bc608c8ec29ddf134429d84ec97fb17dc2fc8bfc9dbf015c2424edd82323212321c6430c113b6e08f88ca9d9b145c4c04ecb8242228275fc3071a2504061848100983b17e43044bf7861a0c923dcc3f90f71280e2868517183927b628b8c3493d727ac50185a70b4a27b2501ca030b522fda4f5c5a10b3e168c4f54ebb80b20292759c2e105551b0e1ce86c297e316842cf8bf09d5716842cf8bf89d4b0fec2ba44a1892a12842e44a7d94b6168453e4e9b9dae139a747c50d177d2ffe2d28bfe9d170b742e44e898a8611ac24a84ed09a613447a34e8583b6075448e4dcd8716373273cc1a1130523ae47589729cef2f3428e88fa9ccb3d1c25b84849cc7172c31148ad83b622b272cc37106bd394e17e82b29c7f180c1ce86209c7b12ec3138e0c9c53048c70e4e2787323bb475f875e9c431d347764e1d83623b7c7764e1b89420b5c14480351e8d38666d787628d871b0c7614e118e9a1822707c123024222c2706c2fd0b9138262888bac9c0f136c2f74dfd81c2066a6f3c3bf137618226f1c59f1715378625b84a11a25376e41681929ba30e645a24dcd85f20aca633c38b18cd36be38a8eec9b530c046894da19d6e3b0a6cfc51717b1366e2cf8bd891d7075c4754d9983b606f26cac20b05a60a226c8c5170a162f026c6c3930d55362628b8a548e7b0adc39e482581a220920cec1cb03390f5606d83d4999b012c6664d8781b6346a67ac0dd19e9202e06d880a8f9b0f943e649d3839a274a32cc2b70cb134760478d1c813b011404e478d8a7a1e323cdc5f10f35107e249841e8eb703543ad4d5d859e32ca4d4c0d513511a76160869c8d2f037434b468f89221a3a346c48f0d1919fe01d867e9a2312246884cf998f233e2677c04319dd34fe3148c7e9a7b15043c34c8b8712322a69cc39d1da134de07480a488f3039423c4677819e19da2b3c2d30acd34d67d4845309a20fb422b4d338afa1a92698c4a71a5f0b5c0654ccd89ca04a2000cccd000200446564d2d820a007c01984111972103a695c5ed06c920b60af882d0329349e07480a890fb0a3414e46a590fa1a923d6c2010f59349602e8140988714fc27746058c0a17ec3008c429a4729445d9812313053486303850506c9347e27f8ef29a3b01ac07187d69a37155c2584d1983fa0b141194b3381c62cca68bc051020a05ec09d4d1587d6165a689c6290b9134461f2845b0875343e1a68c4e925b03944964d0d893e14d42a74d0b8ae2111421b4d09840608fa683c05b014531a6232804701aa122c1f18c6910621bd47d685dd0e1a100428c84aa98d3119402380d50a1e144c2008c690955341602a80829a0707cc3c881f08fbb15f43ee4cf5837633d2680c54308ad33fe1ce875c99fb14d477a4cfb838a037464c4cf9818e32142a74cf788d6399c642840c99eb0a5c04c4cf383a20b92678c7070d2933be0dd80d1013533a6303836899cf00940d547cf808603443e74ce58a86133c22b4ce3867a19e204ec2970139338619d86ae99bb009400d838d0271336e10086b093930afc4e44cc58c0e33123aec75d1dd91e2e2fb8eed0e9606b430f857d0f150bde063807100da0bda66ccf5f1d85335e3608ec299a71be47d68e911f6a00340a64cd198ea04e2667c5e90bbe1422354c0890d51332e16290a69973150c63b4c879ade07146b547cf83761f3a014c0290036103a614c0c70aa12e162fb861e9327111c21b480383fa200a44dc3991dc522361f3843a9117072465c4883910634fc0dc8d5a910706ec0da8d3c8f9f026c3e7812691031b0c0d8487d802e00145c248798a7a31d20b3c06d00d6059a43bc6471eb2106243acc2901352116063807100da1544422854e90e701c40368853899e1422422c4d70a11210e0b68d5882cf059c4218d4d00da01ac0b28d58908701b40b3806b1ac1059e0b3816b02e236aa0b3cdcf02ce3802410c2391e82054a40fc39d1da2) (q (ReplayFast.packedGroup 6 0x14e427a50a3812a024c29b50a1836e078a84fc6fd1b2d42761c58c52988f00cc26e81ab188d426e15880e701493d361cc8f4d1f3d1ece1cc87b31f3d42661e2871e829f03ec0a74f5f8bfa3d7c5fb457f8afe377a84bc5a5173942561f585471d2d2ec65d88123130142460d08a4ca11f11dc622487581aa377c22f88749f4f07347d3500d81b64032846c1ed1e65422e16c83ae98bf17f462f5089831a099c0c750879f522c42840d081176d367e5e68d9f176542164798a49023a25f2840c123130d41fe2d28ba8932b26540908942a0f705140c849158a362452678c04b19e141e61bb8f38a0ef041c67e50758726396c1dc8eb384d63aca839c5f106ca3e643cd815ca0e32bd4623474780421d1a837c0d9200931660d08c58a0db03ac0f9506b823231da703ce07006d3fbe2538fee85cb0b948025069899e3f3a809c5f10c1a404a77cc0fb038a3be2053c04f014d25c62678c7709da017c4b8506798f214fc831c05f09d9382e1d283130705363e8318e0b1b1d26fe1b689bea0cb12ec4fc50638376363a699c4931a65418627e8e1a9e47033c03c4d97838e037c3334429892e10a230fc1ad0e423c8c30f47938a8613ca3c2c7930f09363e6cb81b51b1d1b1e10084930d8d382e0dc8e0a912322443ea821b0fe1210e0bb8842a0bf00bc207505d8076026282dc0ff0299416657a84f48edb14fc3b65057997e0a023e1c49f0a6a1f0a82ac49f0f85403e2918ef485cb403c172505389fa147a4b8c10512e141461f3848f0835413e63c853f032a06342778373209b04440b05049803e4122825c31307090a860ff828d05414126019840ea08f05946bc50458c62196a3abc0df0ead410e086815c8d63005c358504187da3c2a81fc38b05f20aaa10fc589043d40f61be8f38a077111c623503982ae064a81bc0d90dfe01e281ac489095940ce030822ea0630c6c01b812b06650fee2f484f507f63c2a664ccc90c4540b624f8450a057186c27750238712408a171c38b060e18a41bb822705c60f5c4df8c4ea053136c284502586d63b62811c36b137d40861c583010c520f6a43cc60d10f1407e0308fb28747180c1d18ed0879b07cc0f885410799407607084aca037018c81f4fd3807a03f40da80d7034e3f4c03b4fb9891613f44184ec781de01ac7dc4df981260b4c0654ddf891e0f9c20c497f81fa070c0d3428588c225fa109c2850502084c21b466b821a33f21e4c03d0cd50f061e483c10c3933c61f184e50801335e074849508da029401184508f671ecc36e4c6781b201e210fc577043d224e66b8760805300a441e886110d6144442d886b0c0e21bc67f87fc90f73b1c0d848338f263e7a3f7c37506bd1f9e2c7826b18ad1ece36881e0805300a4614478382463b0a0f0c30f0709031e06b8cf103c100a643585e10f0600a406385d38a8613b2063c86f018e02ec26188550b521efc6d485ab122d00a62e9802905ee150c43285a718ce1efa3c1c8610f061fbc28b87e68f0721843d9883300da01ac012801b0f06050443d81908f07145c3c1487b8a2e0df43c1483390c214743d9c87b1bbe181c44987b3024620ca6efc02500360502419c80911320314038806f10660ecc0d883a50d7e377c6fc81ad0afa32d280cc30f0ba1404e29d861c8b5b16b403c501184d60aaa68cc0a5056507f61c6831706de0cca0d7c1fd035e346267ac04319e9202e245880a9c3705948084c6b871231aa069c5951c350276069809c8f5f04143d7470782d21c1a7bbc0651eed20060e1880099a7019466946c78afa1b1c3ee5011838a3e9a806c04100ed32b60b5880b1d2219f400a80031959222e044888aa00f014c76a50038a7e15a27ffc4c91ffb06842934ff9824606c27fbc38d0c39103602f840c810302040654ff59dca3ae675c81b09fe715842e44c5f98be18227f8c2cf1d153fbe1688cb2991f323c7cf4fed811e02542414feb8122025427a4fe982b2333a7f2c1591f4214227eec15906c9381e7c78e069fb705541b241178bc2178c08b40a781c6029a7ecc5eb0bbe0d8a7ebc36506c63f5611e83ae9fa73d8432446058bee1812466c39911993f3e30381570a113f361f58f8e9f97134426a8ef49f9302ec06384c29e1f181c7874fb78f8e1722728c2b105660bcc1444e3b96a614345aa40759f6e01d21e7ce51079e38ea7d9c0951f6526d61ce839913693f161cc83849f8712642a84fc18726288a3cac4d70f293efe16582808eb7011c3ad4fbb821a056a7d9c3ed006d3ea6584851716053e9e07d814c9f4b0b541444fa3a09601f21fcc3f908a130860ae836495cb188c7688ae48c0b18146104d919b2213d27d0c4a31d2d31ee3018c7a9f3f0e641dd4f9d862e1e5236bc6d706bd3e065588ab70a2e2af27b8cf711f013e6e5f585a118313c061cc8a889dff3c0477f4f9986ca3e5e08885ee9f2b02f41d74e078c0e381a7c9c5370b720a027c8c9dd0a2e275a18dc319063600da7c7c31d1f1d300e03780c518053e3e18f80369f1b12642614f8b9d8a01f27c1cf8311e614745d84f838a36145c47c4b4b8c3e18942ff8b4b07322e527c0cafd074a2aaa72ace550aae38d27bdcfab06c1146628c8bb69ef3181c26d831f0bdd38fe5f28e3f17713b9e3038ee69eeb055c1af4f6f96c22d4c28b8b589c7f145c5ea4ae58bfe2b92310ce3f1ede) (ReplayFast.packedGroup 6 0xeac0ce8d7521ce08043ee857d0d4e1bf415283e7093e36021d5d11719c10676243800f1af60afc0ce8d79069a0eaa152c487083506760868d6d058e35cc2538031051236142438089057e019c35b862f0b06128c6bf857d0b69003e35884a70056009406582a50d061ac4882810d1ada072c1638d730222043c07c803300621aec0ce8d811ec60a247958d750a46003a0cec0330d6243f46bf9105021a35b404482bf03960b1c6b98067021e0444015802501961aec33381fb0d6e3f9c01883e70f4e0a246ba82010d3a168c0ce47a780ce319463185830882148c87f85ef0b261e9a87fc5070aa53d8e03385830b2a1e9e7b18d748d77319463190fd1afe122c6c186bb091e360235dc4bf09821e9c2f785070aa10a963589105021a35b40e582c71ae6019c04482bf054a43fc35d4ffb8a0a108a35dc6b1021a35b40e58089057e0b1c6b98067220a0a940158025090e032c35d8d83195208dc7fd8d6ea20b009401580cd222e032c24d8d828d63009401586b11d5b033488b80cb19c312646c146b19b0a04346b681cb058e35cc0338089057e0bfc7da8fad19c213dc2828d7f0afa1ac42104ce185fe00cc2138d7f1af20b1c6b9857d00ce04346b68089057e072c7da86371f5a33840af81630306444c69d4ce1858e35cc2be810d1ada022415f81cb19c10bfe087810d006612342498d831afe3ab42cb42c7a1ba00c411f42bf856a00c415f823f057e09246bb82bb22090afe6b982b91aee00ac15a82c7058a35ec01280cb057e35d4018859905fe3eaa163cd73058e439a227c48d092612446c18d7f1b0202542274c9b81f206ac64d511b891a0b247da511981ae05dc03b4cd399a610623d6cf250f59445e06d9102a22b39c46be511380ee001c20d504784ce411a888c2591ae13cf679e9008a21f32fc144510d995634ea885c0d9220544262178d74a20f0af41765105a1b235ea881d0d31a75437e29f8456849309246bc4ffb9ff635da7ddc48907ca10f2125c24b046120866bb82631af108e654a8e9680270b743e484a5005e032a007c381035100360e68065067a00347da81d31176004c11c400d801a003c4104ea381c20ad416c82d51ae635d47dd8d7113923a8c86f4f41856a0b341678d731af6080419e82391e821f02880c1c5038e35ac1ac8d7a9f2f043c7cb50ff8912122c2468d811afe36141f990fd8a0a3bda87dcc6518c612242458d811afe2394211471f87861c7a87cc16302d61c760ad8d6a85cb0adc146871d05c943de01882d921b208fa1adc17720110d5616a83b318ca318c1aa835b152a3e8287acd79048635c27c3cf871ae143c603580ed019543460e382bb0ca93cb679690d1030306046bc4f2d82fe43c47968d82a1e72a542cb50f182ae122c2448d7f08463602868c157090e3194631819506a60d247968d830916436a796c15702aa3cb40778b069e5b055c03681630676121c6328c6321a234ec0ca834f06a60d246b990db015e02d4243848f092636046c2809501960b5c6ba820104663cb480450ef87e6165a876cd79069e35ca64bc6f3192d43ae0378c6518c6401403b8d710072080c02080370de635f2874cd79069e35aa873c4a71b0943960758ca91a76438e01f90e181b601e286fc28d05d143761a78d78a1b73c5c6bf50d9869635e266dc08b19b532466488d749f77429c7dd50d78afa124c7d688bb0836005c3ee50a781c20b1c6994ec7891e122c6c08d83012a3b1a7ddcd3b1f0f096c6bc4d0f9ad632ac8534b35966a35ec0e581cd1ada19ac6b54b3598ca318c1e083ae900f0eac6bc46c79aee0af40708d330d7335cc1e2c2511af10eae1d58d6f084a06040868d6d039635ec1e283b11f0d0eae0e181c71ada35ec7dd8c9302c6060c27b85051a7635fc1d58fad0c6e201a1d5cfbb0d721b1c6b982d906fa0eaa363cc930a0a343c6ba8d7f1f76060c69d84f702c61b1c6c2871f076a0f0c1768d768d8f1b1c20f8007166943563ee8d7ea1a7099c6bc50d1830635e2867c57d07c6124c2104f8395ea13ba28ccf830a3143361988ed900ba04ea45cc5a514b922de45b88b90b52240a7a4c5a71e9122de2d385a5116d374628d851d1819363e5c88b8b0a2e2dda127cd8f049d27366e88b90937b2b845c98393168d26d64da8aa5074a2bda4dac39d07322a4a477c9b5137a0e4c4e648e589fe140c10648d3919a239447748cd919a234a700cd6102de38025c7cb7d171e145c5cd4da782de05d40bb8da6a1972dec4bb8123148527be2d289eea193383c488473981b61ce481a50c782d60542372c0dd0dc9346e2458d1a99ab033c66a50c580ae0502861c45b206a163438590010879430602f8140a06b116c81a42b1a1560ac2504c0db096240bc03b44ad941212b285fc3ed08213b6e64c8cd3002a1062467c5650db114be2978f18919b23344674e0f9c1e3b6c4a250bd87320e7454850bb8a9e09bc0654a0d81de283285cc4e511e5220e0ba88829e030e7478050b795a22cb41c98b7ca16b16945d550b38b4e16944ea50b19e6a0cd2296c46f0a5a4152857c1db1dc92c1e0ca8b07031942b605c829103ed42ae00e802d215521262d088488f0b1e1469c50ab85fa08ba702c5e9214509be30680c3012a09ba6eac293051e37526e5c3a51c49323e1878c8e8ff71fec6da4d939b2638140dc8dcaa14b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33403c41a98572442c00086371176402414c816319560cec0ad41539afa010439c81178d463602088cd6b039a343a05ac063085e34246ba8d7101160b0401f8f2080cf06ac6b6400d9ade34ec0b580af016602d4033806f001a35cc6bb8d79022235ec38f833b1e7d044605780b300de040e6658d7280cf003c03380ad85a208da007c001005a007401780951b02123c3e58d7e801b0034037800f1ae5019e6b78d3b1aee00346288145090e153c0c68c850a31003e33c8ce306760ecc6bd400d85b60b746b98ce31af5000601580250066003c6b585931afe019c6b68001090e124c247848b1b0a36046c1853508a239bc6868d6f096a0b6c16882dd1ae635dc6bd90d319c634ea000c0671ada003c6b582bf01f2009401582ff001a02b46c281a9094e032c0008d831952040c0778d6f1aee34ec0b58cfa800300340568d8503521a0c17f85931afe003c6b582bf01f200046b781c5195a32648238d3a800300340568d8503521a0c17f80011ae6164c6bf800f1ad6019415f80250056434c7f78d3b1aee27f408886fb0dfa3c943288299028e4022088c5931afe02b46c290d31a76003c6b582bf00ca0bfc0068683035227f425380671ada00cc6ef84191b020f8c29a84511afa11bc59a40ad801a164c6bf80011ae61a0c15f8110801b0bfc0008d730b2635fc0078d6b057e045c05681d31b0a15f40068d7b059e0b546bb8d751d4627246c186a70dfa32ec8678d811cce35f2056c0c905fe00046b985931afe003c6b580f9015a445c8858d831aee106c16882cb02a636146ba867b0afa1eb20e9c2ff000235cc0078d6b057e03e416e82d71af635d40e6833d087d045e17f80011ae6019c6b6800f1ad60afc07c85351b02023408b81d31b0a0b746bd81cd2125074e08b80671ada14d46c0852305fe00046b985931afe003c6b582bf0afa003465e8d7b0b1a0b546ba411781920bfc0078d6b01f202b488b910b1b0635dc20d82d10596054c6c28d750cea40040338d6d0b2635fc29185350d1a3602000c00f1ad6164c6bf84fd21a634ec00082cd1aee442c0078d6b05b235ec0e682d31aea022c15f81168003003c6b582bf01f200c434182ff000236140d4823f0676074c0e690f71af5000600082531a76164c6bf82490d8d0bfe2c98d7f001e13f46b540018d06164c6bf800f1ad600940158d83167212646b780cb038a03bc69d816b09fa164c6bf82bf0001095616c823e835300c4045808d1aea36042ca8288822f03e46558c9880cf019c12a8d85078a35cc0078d6b039202242c98d7f057e03e4012802b05a2441408b80cb21e203c407a8d3b1ade360c0b5848b1af23ddc19d833d0e3e35ea08bc25521cd019e0078d6b078a35cc08b833d1af60cec03383b2822f35dc03383c51ae6164c6bf800f1ad600940158117090e122c76380cb195234ec33c8d6e822f35dc885862e80cf09546c283c51ae6003c0cb81171ad607242c982bf01f2032416e82d71af635d41c080670352148c814855284ab0f146b9800f1ad607242c98d7f057e15f4249825505fe35dc885869d067a16d46bd42ff84aa164c6bf83c51ae615f40078d6b059635d427e8f4084ab1a0c2c98d7f09260f146b9857d001e35ac0e4808900ca0afc35b86671e4a1bf434e82551aee0bfc3ee8d3b002e001421081491e4109560078d6b078a35cc6bc85931afe124c0e482bf0112019435b8f250afa09543f48d708d3b164c6bf8493001e35ac0e482bf01120f146b9857d0d5d1a0e012802b1d5918be2c98d7f001e35ac04481c901f20afc27e81d28b6b0b3c16a8d771aea442c66d441b801e35ac012802b0835164e0198fa08837197c07a8d7b21520cf46b942a59e7a0532150d10b20110a66633800504650a36869910c833b09246b940ab847e09c419d84f70f81019e34088bb04020cf4119400f806602ac6c2800f21fa35fa007c00f0156361416d8d7300ce0b5c6ba82d11aee0b746bd84331af20cec0868d6d0702442c12e8d71055a0a3447782a080cf003c0558d8505b635cc033810d1ada0b746bd82d71aea0e0410082d11aee442c0ce80c901120afc07c80330d3e22ec5008f611f6a09dc0d4848f0b060a92055c41b0d3e003c0558d77059a35cc1658d7504020a6486a441b821a35b400780ab1aee0b3c6bd82cb1aea0e041668d730402067406482bf01f200cc5008f6104ee06a42c1858d054b148c7a38d80815702ac14c8d7e81570a946b990d31a76018c0868d6d001e0b646bd910b033a02f404482bf09261adc35e841b076a0edc6b780ab1af1106e885910685ff442c2be88031f0d0a6600780c905310b1e80d804122290a9617f910b033a019c0868d6d01120afc7da800f019200cc39f90d71afd067600780c9017a04346b682bf0066009401580ad039635ec3eb90d305b2361469d8d730e7e34cc6bf400f833a003c14c8d7e801f003c6c2802b004a067406582c71ae60afc0668111a1a634cc69d400f805600940ce80cb019a003c6bd82c71ae6019c0868d6d0112044408782bf0066319463185b50b0618bc6c082a50d7617bc2c983b31aea0cec0ac820108661a7c45d8a0120023ed413b81a308350a9600782a51af518be2c882a50bdd16d60ce800f210635ea20dc58308823bdc1f38d7e87570d346bc42a586ba0eca0cec19d094635fa0cec2c71ae6) (ReplayFast.packedGroup 6 0x1406680bd21a634ec07a80f1089e360c6b78d8500ce05ac6b98d790e3e332c6bd407980020cec03c8d730166003c6b58005019a434c69d8cab1e7d01e619d80b3001e35ac00280cd21a634ec0338d83195203d46b7816b1f0a052c35e800500ce360c07a8d77195235bc00b8d7f0d2e0d546bd4067802e35fc86980ab1a75005e0078d6b000a434c24584931b0632a4006c00d1b09000600b8001001e35ac0e480b4800300046b98149001e35ac00280cd21a634ec0318f21000600fc7bb8d7106760542000c00f21a634ec6558005019a019c6bb8001076a0bac03c400180023e540024079800a033486990091a75019e000800f1ad6001406690d31a7603c46b781c51e7e35e419d83c300ce022c6484067801e35ac00280f11ade071406690d31a76018c32a864706b500060078d6b000a03348698d3b1af607340338d7701e235bc0b580010205019e00280cd21a634ec031800f1ad635ec0e680791f6a22ec32a8647000235cc19e82988003019c8698d3b000200fc6b881518406001405e823e8003019c0078d6b1af607348698d3b00c6001406680790caa191c0008f2121f235bc6bc824302a235c203cc00f1af6001406690d31a7601e40888d7280f3019c045910880cf35ec03c80671ae50546872800480cf019c0a4c089016b35b400081aa80cf0cec0078d6b039a001406690d31a76018c32a8fb50c8e3df403380b5028e35f2033c00f1ad600148698d3b000232a46b7859b00cd02d60078d6b039a434c69d8063000a033432a8647017602e40008c6518c612a412480f71af20d1c1a880b521ca35c205ac203192d01e60078d6b1af6073400280cd21a634ec6658017851a003e00b819d001e02d403c8f59002e003c27b841f0b7e361203cc64700f1005e0078017016b14146bf40179aee02d46b982b9001e13dc03c86471eb23d940a88149046a005c20e4151801e13dc03c86471eb235dc05a8d730572434c0028f650002360c07b848b0832005c119833b084a35e203cd0d31a760014066800100f2056c0b1900880f3434c69d800f000a033405d80b90002319463186070a02074c03c90091ae201040d48e8d192e35f205ac001016a43740ad40b582c635dc00280cd21a634ec6bc82431ae202d4802400f800205848768151001e35fc000815d000a02fc8698153029203dc0f5855082a705446bb82b921a634ec0078d7f000205840ae8f2d000a03343524151800205840a883ab1af50546002800102c205740b1833b019a434c69d81511ae60b144e2911082a3000486e8160801f00040b0815d000a02fc8698c6518c6003c6548150801f00040b0815d000a02fc8698c6518c6003c6bb80f102a306541a983491e2d003e86984a90002057400282e1030203da002c0051afe128c0078d83000a35fc8698d3b1ce2054a0a3c04121c1003e2de80051afe125c03890d31a7620841e28d73221609dc1008c9d1aea39cc6be8041001e1c0c31b88bb00ee051c219400f800a35fc24b8e9707c210a40a88d811b0a01c413b8201193a35d42c6800f087a11643a885050ac2321a13bc821078a35cc15c910b02a2360404690d31a76003c0028d7f092e0b1a100cd7b039a1f446b541a98002058c0ad83491af1054600281178d4635fa007c0051afe003c6c28491022d003e41083c51ae60ae488590d31a7605440888d7b000a35fc038800f0fad05460028d7f00020544282815c82a300146bf80011e5a14140b04147867600040b181470e3905262be8148800b00146c18821078a35cc15c90d31a76442c69981498b7a3612002c41710420f146b982b921a634ec88590a702a2122c6c281a91aea024c16b80cb00da35ac100876b00c619547da901b13fa191c45d8005201205241194201839a0b2c6bd41a9878a35cc8698d3b10420ae424590a71b0a105c0a88201054235ec16e82bf059635ac4958091012a35b46c083e7210606a42c186ad0e0609dc0d1844085970b740e48d6d0122339c06542bf878a35cc100808b0916434c69d88210572442c03180010caa3ed44fe8647117613dc804823302c6052415f42a1878a35cc100808b0916434c69d88210572442c0318001054219547da89fd0c8e22ec27b90090466058c19e82bf82ba35aa150c48b21a634ec41083c51ae60ae48858001039a35ac15082330d4e3d943238c672012001c0b1815d09ee2a0a150c1cd1ad620841e28d730572442c19d880684e301c4065802f1d2d06ce15e8fb48023122c0e2816d09fa06cc0088eda836705b40e284fd19a505466bf8d73094e3614853910281570924251806f00c631946318d77036609c428288e51ad632ac15086470c6e3cec15f80ab1ada02440a880ca857f445c16c82d305b635ec6ba8d85039a022c88d41b387d635f402083f30e7236020a5c1b32202073c19d8d772216000486c8d7b076e0afc6bc834f06a20d1c6b590eb1936052a15fcd7b1aea02446b683810efe204c11bc375046106ce0b590e882a308dc0008d771af202d40b181b3195502d61218d710c9e1af400082bf1af605446b5834f0ce602d40e38d6e82a3191c15f8d7b048635c432786bd1e7602fc6328c63039a02d419d8351068e054427b84fd21b502d606680bd016a08fc21790fb1aea32a443e8d6e857f02f41218d71019a0d2c21782e51ae908de87a81d3807e)) (q (ReplayFast.packedGroup 6 0x48c1868393064e1b0436e83bb03b615145fa46c787160e3421780810d8e2a7c5b28a3712da2bc418688bb82460e94456c32711531afc43dc1ad1da11b1e1c6842f01021b1c5608a15129a2a2c0918c8f03b6151456146c7885e0e34363893d0d3a151452c46c789ee0a2c17dc2791a721d8c3b386650c96062213cc6bf035a34e20c4c30d073a31ec40f83bb1d5e0c9c70d80dd05722ba207bcfab1b2a0d7a040c61b01020e3445640819176152430d844309ae3fac1c6838b01020dfc63b887b09da15141698189030e009c110847108d60bec07b82ad04f2032a040c8bb09ae02048388cb8810322ec04084470a92186c26b838d071613b464285450d8e3a24204847119ba07d40188d2d020e0bec4548153010602f414488d384be0ab2454c3ad03ea003c71a8e551c4a368c0db88a88103152430d844309ae3fac1c6887b09da1514013822108e20bec156820b04f2020413448ad990a22b435182d29177186c77984d705a606ac8248456915b321426b860720d2142408286c6911b0b141608e4085f70bc417d90ba90f7135c7f58c770a8a21dc014c02910e51a963528b8d133e075448f4345868a0eb2422c87b11351e860da8f9e8c8b25cc0918b768c43076c647442f885e0e342a2838b0b4a2394446862102ae1e8432288ad188119163d0884503621afc0d68d8f11361912422c8d314e518861c588ef0c4219164f68c168c430e2c477875d088326d44de442f8b4a23942a285a11176152426b861b1fd615142208cdf11ca1134322838d108a31842d284590716185c2ef85f50c0e223431085c90b1e1cbc261829f085e03bc134837f2112046447786090e9a1b040d88d8891df26946208c3317221a7456f4621871a0e2c2d5888d14a2348c18781b11dc21afc6208b91035a1882422c029108911062a288e50b4a0e341c58197111a348c22048bb986230f428b8c148883169422088ba8c8b3a5c2844441888225045398a3f0732366453d86870bfe1912220c8f311de25cc1cc88cd08822682479cb8b0732233461784418c8217fc22048ef9b1e23b66cc8c5b1199239630d8c8508b23bcc16948d38a3a231a466c39903c122ee2d28b93168e269c61a8a8103b606c436286350c763ba40e048ad968a2e446198925139a29fc1878f1c911b2ca459d85171689176e2f185db0bce17b4887487d821e05820d5c1ab09e921de0968133006d1bee0e186fa82e3070c0b8401181be0042421c1c5218d20be06f8d1a8887110c623482183da413a409c48d2039201e247888c9007116c7dd42e58c520b923f4c48b106104461c681108fbb150c7a147cb80763c8a3e0c1b512fd1eb60378df88f4f133c833479581d2423a3c6c06b200d1dfe5c28b4a8ed73b8c5724743863e3e6239fc48d1e4d1cf6249873c87ab05dc1ea47398be63e72333c60d0f29143e333850e894b10dc29b84a51a5d1c7e0728c448e3b14d478d46fd80ba3b5237dc0d121410b361668cb28d8f04e409e805f1ddd1aee0e4905a8d730a3c82e46b180b60fb4238840e8d5f0b5c2ca8c548d4f178469546a58d4a075c0ef89748d4b22b4476469f826a31da34ec1db0f090a662f882988d2f06841cc83ce8d1b0e2c3148c528d07048c0de467b985a06844d646798dae056a33acb7d024625e2339c44720e2137c09d805f00ae1e32333c6670a2a146c5d6466791e6143447a462f86ea0db409e45b59c820e0472245af84aa09a22cdc59f13c112d60f4842884670e44119448786264052191c5b306464052237c0470802411404d4117822e17a481d444f87461d843b386c10da2192c22781b088a3065c3d9444f9f3e1d0c7e244418ece188a136c39904d910fe5f2843397aa14445e14429860a0f7a212c48b195910860e281e2883f05cc3ab441d82e61d120b8c1711fa5106e0d985751d6a008409c43cd81e20f321e7cee3078b1d841e1c6d10e463baa002c49100090eae04b828f079d0dae01d8045008e35921b1c021006204ea1adc0bd03e10d5607280a886a7016c41140af8dea192420c80af00ed0d461c983a516c50d3e07e83c886974384245887686932d246ef4347876207da19ec0b903ed092e1258e58866f189c1c6837903da323217fc37b0a7e04d427785ed09a6135485842eb8b4a168461f42e58716404a169caf519bd0b2e07282c780ae029215fca95084d0a1e01a8281050e0b5c68542a18c4e398214cc627191108a61148e52851b182c30e42778b7220ba131c4091a0109261c4902300ba409211fc31706de04c419a4235862e0dbc637423384d60e0a116c31706de3b9a101c38d044e26fa100c2ad0566186c069848083a70e2418b902306d616bc1eb41b38066008c09c41a98352264408e8a5e8353047c090893e833b025424f80ca830306046d581751ab106060b781691a9905ae2f085ed06c5054e4218e0082a3183429e814b8be63fda0a4c65d024d045e2238536822308b409b8336820711f405ac935090502ae2f585df06c101e616e80ca80cf041c77a401781ba06ca007c8cd11a60e741d288d4801b0e24812400587ca3282000c6b91af2000415c82631aed00060078005019a434c69d800100f20034654848d00ce36146b981111af242646bd400d8002434c055800501ee00346c08017022d00360078d6b21a6124400640ab80f20004059800f1ad6) (ReplayFast.packedGroup 6 0x87c0c485cf03c217b42f5831f0a1211442a3872f030e032c0c88fa100460fcc1f584a508fa0bc407b80a511a5173e00d802500d62422228c157031e40e40288140843f186c30b81eb0ad203bc81c41e198de422c773418982ae181c3d38c790baa21cc0c48328820f184c1c5821f020e11442e78619071a020463c81190baa1e9c19386bf0c7e24a43aa87170eca25dc5c3885103c11d96193863f0eaa1afc3908eed12f22e240d085270b963b8238bcaff1dda2bf22e7c30b061a0c3c3cd8a8683c32e6c42681a103c23dc4194cf790f3604e41948f8e8b0f30745ae445188a2087a273cfa1199d041e1c6838b1272020451d8a250342184c30c821f148629142ea8c790f4e11442738139020e3de41bf83ad1b962842273c7e10fbe29143d383cf074a28448348fcd0f3511462ea8c790f4e0e3430d861707e21144753877688a3175484a8cce86530fac83442cd8342048c228421f81020e341c5821f059a23a45b9851b170d0b365a9889f059a235428d8afc859b131c0d085270e4a3adc3b5851b1ff222fa130c1a10f39087e1c58b63071602045ab8329043e055c303838b059a13142e784c70a122dec4b781a1079e0e442738529085a0e2c10f8b7b065224fc1308587070e19043b38b850b5616145bc843707ee272a2c3c42d108209ac2c58b7910923142273c38d071628e45bd83290e5218e4320876518ae2e1413585870b562de43518438859b0ca41c6838b059a2dec51c896f0bee0c3c0d085270e4a1ca431c866f0c821d942b58c57170a09ac2c485ab0b1e2de2166c329071a0e2c13084bb12d6068429387250e521c5c31e8a3516a2048c62e846909cd087e040838d0716087c16648938342131c3cecf0d036119d60d084c70f39087e1c6838b05160ca44b586751546087c5504675874a19d45bd895516e519d630183a5043e28ec311812311250ca61c58aee858323d434a421f898e068429387250e523adc31e86411fc223bc62b81e115560c3c0918c5d058217dc194866f008a087a166caad12f22bfc5228b8916fa19d426381a10a4e3684392426181020e341c5861b0c2e15a40e7894d0c2e0e2c166861b0ad2073c040838d04c2256a3cec79d2095256e57e897714862e1c5bd8aab03421a0c62d8fe084c30e341c58eed0eba1d341308f730d82256c1d28e291421256e543878314490b361ba82cc92ab06841e7494d92f22bfc5228b890cea3fd24a4ce97199d212629b84390bd620fe16d8ce8859b185c1c5893f02ae186c2b481eb0a8e0b341d78c4b019606747ec8481012620fc29b8848928f39d41fc8508927f055c303806f00e2031428483af0bda33a216cc50902d60b6435342cd82ae185c11e82f11d160d7a0c3c38b030e300c1c682cd1eaa0ebc7d582d91dce0c7c8628d2505590b360c38157071a18643098fd91eea3de43d68141218a349400e82cd055924ae0918b2a924b283c4a381231519247e519896902462cb2382ca2312b2048c568441580c21c12130c41504c1243e1c5872e921305040c848f59efa1aea20ac41512f20e944a441a98352242409188c2885f23d421788bc91eb047408f8a2a8bab133c0a1419988ce12240cc41a381ba0e141c181a303fe175244fc96f12ee146c44f48af915e265408f811d14c922be48788af02462322479cfc1146523be5128fe11421239675b876a841b083467448bb91362e6446648ad97323f123b5d0cb0362290a363cfab0559135e1c9904a882b0e641c989588473076c7cf41898bd63f5a040c5490312181c26b861b0102055c2848239082a337a11cc5490c0e18643098b0d047102062a280810a3119962cf8c008c8b2fd428b8bea8c4329cc4a081db147d114675c8682889f378c5c6442f885e2584090889c885f048c08e88da85f70e4c189844f1a71062604084d7071a10bc363864503121514310859f05f62b6c50d90bd152240ec7b3819708a23f1217dc38d01021b1c3228189085e1514310859f05f6285c28b8a2085f7135c17d8955128e40ec1cc8197119a114632087670ed50bee26b81db05f62b34546845120750bee28b82fb153118865658953143a2a4c56c82fb824618820c4c6450d8e0e3414584f7115a0bec2cf85451a721d843b187670d821994325818914e61a744a042fb89ee0e3414582fb14a522b632286c7085e0e3414584d709ee40ec4728d390ec21d8c3b386c10e2a19943258189145e307451846458d8e10bc1c584d7115a19144a4897312b6167c472903b12e922b6363842f07160e3426b8a3f142228942cf88e52076294a322c6c7085e020426b838b11de40ec479830d0c8a167c5bc88bb15f5191618684410c8a22b2479caa50b3e2aa2477c6c7071602044778aa1150e048c1878aa70bfe3b8455548ef81020e2c301830d11ca2bcc0918ee115f923960cb83a51fc219043b38ed08d8f0e2c04086c70a8a2e3a363c081071a0e2c363859f0882305c4d38a8115c2048c76186c10dba0eec0ed854518691b1e217838b071a020426b85450d8e40ec0cb88e512d225644a28d8d135923964728a8514ce145c53c48e591ca42dc5968ad10d56306a472c12311ca3d9c61b8c3b0bf23b82472c1230a2e36645768da10d151b1e5298c3913562d345758c19061a076c09183931e3d10be1c5838d085e02043638b7117d6263c52e8b23158e))) (q (q (ReplayFast.packedGroup 6 0x21ba01cc37f02ce003c6f640138c2e00e426083030b9216ac30d801302ae15a40e7838d02b20a8c63c804d020e02040b582f1122e22ba01cc38d0026055c0ac82a318f2185c30d8505163a0134083808109ee18643098d030ad212ec0c380c519ae1ad469b803901e222bc0c4821f0352146c4be4189873222ec0c4817302ea356a0c4c3cf118503c6078821f114236cc6e18d431b8a07641a44187871a055c0ac82a318f20134083808102d70b641c6815702b20a8c63c82a8818b004c1c6815702b20a8c63c804d020e0e6416d804d020e0e640ab86190c36184c68180c50a8e0e340ac82a3163a01b4040828b000205ac041805305fa007401c842f055a37ac06583a10f5a0b5c65386cc82d7055c0ac82a3000231e4078821f1b82350c2348cd481e30e640788d4f069a3532078c17705e1031630d86170ad212ec1c6815702b20a8c63c840a8027181c009818710a5004e30b838b018a07841ad83af071a04f4009804d0c0e041c04084f70516067c0f881890a8e1cbc38b80cd01ca03c41b485c9061617ac3518e710b5616ec29b826b053e3db416682a900020dac0b58397072a06646aa8d471aa6350424486888333018c0b78ad3033236c20b5cd4f02de36b2062c6070716186c30b85690a8e13040628271075e14240b585ed06d21eb417e8242818b02042a386070c36185c2b484bb128e13041c681e1027a004c02681070716030406282f3047a0944284816b0bda0da41c88fab0fae0b1416d821f1b4e099c6a98d491aa2352c6a3873d1aad0b6e3ae88ae858b01340838081071a1b1a128c0c50182151c303861b0c2e15a425d8947098204f40cb86190c26272c01183f7195e34dc04184a504a21d9416282cd9162068448d42c59b4e03dc6a9899b131e10d44d54251827a0e6410f81811b4e0d146b181731a9d087e45081a90342230c422891883c3087c128838b071a1cbc0f042518c36185c2b4819f05fa1c5c16d85c8843f185c1c5821f0e5e062c3f7419f8c0e0e2c284872f033d087e1c6838b03c1004e303838d0716004c4298509033e15840f08607002614242f6838b02d609441b483af05ba0b3c7d580810a8e067c25d8947022a214c1c6813d043e36ec6e48db71b8636e439e8dc4843f004c1c586070a1217b40b5825106d20e44429838d115e1d74154416b8c0e14240b5821f075d094600985470c0e14240cf84c105fa1eb411e824380de3144121808f0559067e2f6838b0c2e062c1b4825102d5062e7f883ae8027004c0c3c4a31ce21752009c61b0c2e1ddc2b4873f0c0e0e2c009818703e23e541b4830b0ed5061e00987770716185c17e85c91d8a128c3bb86171ce2172430d856903d6058c0e7873f01023c64038804d020e0e341458f750316061c1cc82cd0196067c35182d720ca3e6c2728dff1c3e274c70b41879c5a38ac6af8e230dfe3852009c61b0c2e1ddc2b481cf0e7e020478c84a300e2013419d8107071a0a2c16281eb030e39c46e080131eaa31846df83990599004e6db8dc702c601c430b85c91b761bfc6a1818b00260d7a37fc2b901c21bfc80642c5871a0e2c0f88189027a03347ca8d431b4a36dc6df816f058a0e5c79f47778102181c78c84a3071a0e2c30c86130516158425d84c11ce6251c2ea89cb004632bc1008d3706160784041876b1b8a37046a1800108c2369c66a476b809a041c1c688af055222b444d4765a192383c44189968e7f08f438bc4a30716186c30b83af04e215a4128871684e3130413847178c2e01340838081071a0e2c6408fd90616151c39782fd0b9209c435185ab0f8e1cc40f585370baa09ac7b686c785520b62317c1a11812048c53745ad877626ec77644519816048c53842cd8f6e21fc44482cd0fe907861ba81e0885f0e2c75486c683c3114418f81e085e30e6464783bb0dba1b6c33181ad1dc629bc772894285b30b6445889970a3626b216cc2d91236244444988ca85b3075416c851b185a0b3454242d994ce3fd460542a9871a383c8648997023a299a0d4c1a103510a8e09e87a7027103de0ea8da71a89013602688290b4a0a5440e404d809a0dd407b427584f610e2100c0330046050207bc61b0c2e03dc2b4804d0c0e0e3410085d512e239cc429420196222c0c28d88d681ef0134040838d01ee07ac07280f104ea18bc1c682d9085e00041c5872f0c2e172412e8201055a0a8c233846301a637ea151cb151642146c46c42758a8e181c30d84cf0baa25c47388508833f0e2c0f8815701960204303827b1092251c22289490b1e067c2f686a30a11067e3eb883e81ef0e2c0f88375009b03dc303838d0716300c02687a718f206cc09c8f8f020a3f5a026c6170c360e2c07b854701023c64083838d0c32184c145813d05b210bc6de808905e23534031804d0ad237d468180db1f2a03940788ded000237a40e582bb007606646f98c2b0b06067c14f8de504ea1ab450086371f7a01dc24581810a0a37c20cfcde900c60a2c15680d30e7e37da026c06301120e3416c842f027a15846e781d903aa06dc46f8001033e335c15182a90f2a37cc6f28dd71bde0f940ff804d0b590bc61c6813d01023c642178dbd03120bc40278001036e373a178c61b0c2e39a42b442d9913a258428d8966843f181c16c41898c36186430980eb1a0503de303838d0716186c30c861302ae) (ReplayFast.packedGroup 6 0x306a0cfc1a9007202040d1861b037e067c0ed81d903422b5463b8393023222020eccc77023223b40c68aec833f06fc0d480390102068c30d8cc503b22464835819e83b306bc5e441bf80722c420d7c11d033d06a6040838b00722e1c01c838b03522dec267861b09da00e41c58b910b4a2dbc2cf8b970c2e25dc57e81a1109a214404081a307fa06bc17e85c9096e12fc733843904f6032a0d7cb950ada0c3c425884f0b562e6c2ff877f0c3e1d843b187350da240541e1866d0af63f8426684cb0b0208740d741bd83423fe479486be83530e2c01c8afd12ee0684271838d1da6239439241a380720e3430b8081001e0e2c5218a31128629dc0ed8a6f034229bc53b81a307861b743968761077a156417084a90b9216ac3128a8483470e64542419f9d7242ba0c6cec3041e135a0c3cd99184a382429340f198ee3042062c3930d9e135a024ccc120d100e607881870092020427b838d0c361864309828b033e068c01c81a9037a133c0d886c10dba252c0c68ecf018a22820c6c7a307221e94267851d18ee13b40c688a0837b133c0d886c10dba1b1431a861b0c32184c76490af0722217442f8ab50a3a31dc276818d11ed06a60788049030e068c0d886c50c6a067c0408517035242bc5d741a9833e145c4be41a381e2061c024838b036218fc3aa8586833f03c40c38049001e06c431f8755183a2f3a0c3c00f030e2cec2d2859f16322cfc0cf84cf001e061c430882701e201241c6861b0c32184c63b84ed0812101c0d18f67065204947d08fe883473b842fc8b3c833f003c7d44187801e3ea41c5818715dd06662678c7720d221dc1f584ec830f257440b838d0a3a235c007802901e201240c38ec90dba1b7c3608715064e1734304418991b2169447041878722133c30d84ed18ee0e3430c8613031a059e7808b1281e30e34513838d001e36240b3800f01020e340c38a6b03420e2c51e80f10c36186430984cf18ee13b40c483c30e9a307453a41898fda21841c88393031a286a0c3c081071a29340b3838d071601240c381db0312145c51c418987160e34024816701e2061c0ed87e10fbe186c30c8613099e31dc27681890722063450883a51489063609984cf0c0e41a419483eb0bd6083443b418987160e340b389551489061e772868b0d0e1c5439081a10a4e172c30440f182ce003c040838d0716012407888bd0eea1de446188c5117e06840ed8d990d0e18f431a87210e661b841dd83bf072e0e54294855908ba12246fe40f181e2059c0078081071a0e2c024851d147a29ac0ea8ee50c6a1b847cf8a7882cf0e3449d40c5a0d2128c73884ec80930124007838d018a3622092cf8f006e15cc3cd411b803a417a062c0490716003c0628f6e820f0e642d640c58c36046463b800f1762003c30d811918ee0204062851712fa2ebc0ed81a10f6638fa078c38d144d031630d8119001e31dc7d440498c3641aa009c1a11fc236bc369400f810213dc1c68107001e004c1c98125030e03c40b3811b0da2412c0c482fb0726046c368904b01fa1b045fb8049062606340628173024e19a41d18f3b1c35063608d86c117ee1b4472d85fd098e13941918589018a1b9440f416b8c36185c0b5856882cf061c4c480f10bfa0e4c0b38e10831306d43c24187823231e41c984f7030e29bc4a1867514c9061e0c38c1b024626b20c3c8af02c61e141c983130aaa34e440f83a30ec203740e28e1b0da23df482586950c5e078a092c00f020e004c1c9831301020e340928187064e1afc0d68929209634e433d4187950a29bc4a181a11fc219043b38d38824b003c0838013010213dc1c6828b007203c208dc761113503c62fe83930c121d343a586d1035a412c44d8945034229c201cc5fd07260c4c37483270d7e1b0436489290dba3c1482583bb07720ae440080ff02da0374574814c80270e340838013001e00e4092811b01e104965a78a3104f23b0a078c38d0072003c2fe875d01e1046e2fe839d19b223ca078ccd9146500e6083800f071a046463c891f19fe28c44958966801f00e4009810701020e341c5800f01e2046463c892481e3041c1c680130716020401c800f141e2a645478a9b1c322e1408d874d0d823b5c078411b9dda2a6a078c5ab0ff2185c3918525085a161454b829b0871003e0078399024a046c422895715aa068407888cc82370e640928555023231e408d4125943224dc4aa8a208237046c0918187159e06d445d411b861e0e644a887990f2e255c4a785f71136146c263811b024a1d843b187670cde1b0436887230c960c942928f9f1d420fa40d1418782462b240d087b2801f2b5c4ac8a23101e061c0d0830f03621afc3628721125218d41c28c57037a06fc13581d5001e149c29484c7085a162c23190b715d62b1c3d38c790baa04b429b840718e1061e08c8c790e09059e18986c10da20c9c8258119034231e422840f18daa190431c87671cc6149a01cc013004a006c083838d01e200e408c814102ce21cc41b880d11321fcc2fa83131dc100e6078838b00260eb405d806d00d60e3430d86190c2631e40c8876f1a0600e20b3c06d00d60e3408c8cdd02ce064c0b5c1cf0f0903c61c5801300da01ac083838d06fe03c40c6811910d621bc3f188451029059e3fb87d9108a2022078c013020e073c02640c58726317a026c7fd0f0a)) (q (ReplayFast.packedGroup 6 0x16043608bcb1786321428a88ff023204d47618a568b0b073c270c5472169090e55f8ab90ffe2a244a58a9d0bee138455b8e5703b614742d2859f0b4e3d344688aaf157626dc2d58cb91a16090c1ff44e189c23e7c0e7857b8a8e15ea270c6db09af06b444d435182ce138426b85851f523dbc6cf85ad0b12076c2d2859f17462f441a88e0b209609ac0cb81a1022e2f122c4cecd12f916160b385850b12162c2cd8e3b0a8a25545ab459b8b5a073c2a390970b5a073c2a3850d0b4a2e7c2cd8fe10c821d9c44d459b834215145d0458b976614345de84cd06a23f82266c545099916264c1896b0b5a073c2c3c5470b4a25ea2a3c6270a8d16163138b0b15de1e140e785a50a8e2c0226bc4e116262ee44c48b631c7e14345e1858109ae0d46369871506a116060d08545179513860b38abf1512252c558850d09c2255455a457b8b4a2aba2a3c4bb0a8215a2193c28d064d14c63a683508a5f0e9443d41158a76134431581ed022a15a427a8ef3088e3a22294c53f0a4f182c3c845258c561e22289cd890a8a292a270cf810a8a2aca26fc60b029715040a544dd9562146c46844cd9cf22f1a1a8c6091dda2b9a0b3c167153a059c1a88aee82cf059c1c98f01157d132e172838b041e2e8225ec391207912d62d388b4870b0c4c36086d1085642441c244a599722aba243c35b09dd118e73b8bd888bb02f40fb445194aa230428a8a4a886b23ec28a8bbc885f14545cf42d9823e3b2a00dc01b05b1087600d821c84f3006c13c42a580360a9214dc01b0535066600d8198824b006c092441380361bf21ffc01b10ed040600d810085ff006c17f419d8036067213bc01b04ed0fee00d8f7e87f3006c64b43f78036407a056c01b015901e600d807887d3006c85d43d1803640c21e7c01b1fdd0f0e00d8fb28637006c18d43bf80363e3a1dec01b1e690ee600d8fb08747006c65943a1803632721cbc01b1ab90e5600d8c4a86ff006c3eb43798036197a1b5c01b0d41032e00d80ca806f006c01b435b803639721a6c5a517450c0e83f8bd8823f048c08f88c085ef0c0c17b43498b52277a181c5a506050bde17b8ba4868b0d147fc8980868b27740a88a4e8653169458043278b3e2c3a192cbd90647169c4f142db85b62c2a185c5a70b350c0e2cf8ba685f7167c5f042f78b422f5a16fc03109c1089e5db83ff17b1067e49d821b1305061e0a985ee830314ec1a083fb02a7006c1e8407180363d4a037c19f030d01b61be823080d7006c04790c5006e3974026c4070ba500a6082815c804f3e5c0ae402587c6100200dc04d060e21ac0a98025003601b4013813919f20ca4614402780da054c014804d00de01ac00d802700e20b7c1348227045e0e2c181407185f60132036c1530646006c012814100da01ac2e781810ede01c20a9c02902a601341c483770c560f7c17b85f30abd054e02683890052054c181c04d05ee0c9c7e44153809a0ddc0a98325060500a61858029068a21ac194cc7900d601344108328868b0c2c014853f009a18ac17b8025003615a40f68cd086531e0428a885a85bf0134012801b05bd0c9e314820e805321ac1858c290052218428e8780861721ac191830b004a006c193822702750c9e435832590c2145c42c4323809a21641be851b0f010c2e036806b032201b403581810f0100a60148cf882a70134037806b05f2054a113c04d00da01ac0f6819281ef122c20c40bb8a46069a026c86710d6219418580bb064601341b68c1d0e9a15b42fc80f7064a169442a40f78a36216205dc83d044e02ec036806b004a006c3f181f10f4604e408e80f6864b1ff42e984c5090e2052191c56d183a1d3439b83fd0af6169c10b804d06da1d54325874d0da220f43fe87bf071a41d440a430b8f02089e026837510d6013411387fd10ca0c2c2cf8868861717f441e86090e9a1b447af8583102a0e4c72d86430dca317a113c37b0fc500a609a802882a7089c134407180e201bc012801b027e1e3c6f8878b1bb901360a98c03039e013441e415380da01ac0c981530f010bee1be82fa860712f444742f386fa12d2042c389026a0de476c82fb010a0bca17dc06b00da0642179c135191617b4277854306f2310c1c482f285ab0b542ed42f39e663ce40f48f8d0fae3afa178cb1b0b52271a16dc5a713810b662f88f6909d21bf2162c2c50ff50b364fc8b32858b364c0dd81b51b150ade298849f07f10aa629f84f2854b3c3c703429f80d2124c7d7429b90ee13c213cc60d0bde137c26e803684e3010c0dc8ca284cf1234258425588f63112128c4c10b91090e2b9827d0b1d087e0b782a4843b024c698420f8be22212106c055082507861ac825483b338147f541d5891a37f20dfcdd5000106a674986ba8347022c15b8fb4833f13dc77f8bd30a2623f20c6c807202e377a0c3ceff1781045608a8af50a5e13ba078c4811a0e11f2040c08117f216a450240818b4e27ba01cca0b1e5d003e01c8987001e00e404081a90346067c5a0861b030e30440c6811901e1063661281a1031a06c456e86c50c6a3b940ea8cc51241061e61281a109c6048c7fc86bf0d8a1c8431a8186833f020401c8bc90072067c0d08b10833f068c0cf81a903b600e404086830d161a1c75b87211da63fe459b419f8352076c01c8081033e302459581a1007206a459581a30f66) (q (ReplayFast.packedGroup 6 0xddc31583d71d160eca0c0c377016e0602121c30700ea090a0c0c06f06b20c5c124800d204606041bb83890c5231ac1078e7f0d8d0d660c0862910f2090c33a854e83030c1c037818106b2408c123822c86b30e24314837707be0f5c1d9867505ba1b642e44181871218a41bb83d707be3a6403786c52046003412483170c0e2bd43638e7f02b20d6483981810a9d1b1e3038f508d8b0e24314837707ae0f7c34383b28d870dfc689469f88b62e8a341c033082102160c786b480df0ddc34f8085071201bc34180eb18d501be037869f0712090c1838075053101be34f808500dd19ee18d867a8d73150c241437b812a11141bd416f82de380a352c58f087202540a9457b80be15ea350c05f08211a7e34f850e8abf157c37b469f871242345dd469d81a23d3a149ce391b3a0a4c720468b9d1e2f82344c033004604ea343c0bd03e5000601e803b0001079e06b81e68b5f16bc1eb46839962020c09b833882d718ac0b5467b86260cca33ac0c9076519b6198833300ba39f232fcf4520c918f646687a1036118e62a1869e8c6b133c2e942b18126023c15882ae8c33151c7ef86188c5f305c2868c1e8c4b167c1a64527914a143445344dd8b3e1372172c59f05c90d2e1f1834a85b3149c09d411f823e0b6449d4285819e0a1218cc5ed0631187e3068ec084a3189c128427181aa09c2133c0e104cd187606786b88b5b037c2d6442581ae109221fc62b087d186625d8e7a8bff0d5c43e45f589a61f722e7c4892185075615e81d4850b011c14245cd807a1c1a1d5c2e107550d3e0ba834e84970dc412545cb81ba43422ddcfcb1f0516b62458846879305d41e4444f9f22278a0efc6a50b3e077c74288eb089d077e4b988ab03be2672252c0571cc9114e229850d0a362372229c8db0a2a2c92214c0230142017c73243d18852129422943358bda135426983bd0669030606083ae86330c64189826306350dee1bd831b07a200c4038416787160be40b342b9857240da28bca730a2e298a110cbf11861008601082211a310e165018384897b374425e459b81ca0aba2c5c4291909162663c858783660c9a27ac4cf0a7613d458684088b0b1afc3648eae8b030ecc1ed45318a620aaa2bdcf69027515b604f848089b7136c29cc6071fc914c675d82ae896f12fc25b80ca8a5f02fc0fb45279d6a3da21a4c3491749144e50385a917f50b961728915180913864c585a91265137e4fa85a917cd13762d08902899b0c5c86684cb9d6a3de2263cf1101e112f648e85171215126e29c861c86a7126c1a944a5893e10a223ec2130871118e26186d901ea08c221fc1ed200510d65df8bd08853134429d9058881317c430684d10bdd0da619b803683070d840c18368878b0bac5fd43859e9630321b7c05705650c4e09b831286d7150c1b584ef09da101c1ff436b8a86134c1ad83ff081213ca1a9c4c101950d4623e835309010d365de850d17650d1625c80ca866f418c27743298a362302193c7a7081e1752191ca411f450c4e0978036860b07bc1b8830504610b9628a850d12150b8e18f8fda851b1d0c610423f845608fa0cbc38d062e07f41b7836b066105ae0f7842882cf0df4292416582ca3be208bc01317ca2f6455e8b11018a261c08b816702a30e9476881a10789045e0098be517b22af458880c5130e2edc08b8a5517ca0e945db88a90f05045e1d28313022e2f243148321065218a40a8907e82cf2f241728322822f180c2638cc90ada2f7208ac4c70e3206c2062c013157a2f945b080c517a61a744c340c580262d8455e8bd917ca031452a81150be214fc2d2859f17522f8425d816b18d9045684086c30b4a073c2a38ba8818b004c5ec86270b4a167c2d38ba917c2137c4f14013818a18a40b3828d022e0c9c08a819705c60cdc00943298b4e0ca48594013802618a45e2851d11ee169c1be89db0d1a0ecc2d28fe309950b8e1d2846312aa02145e38a510a5e321435f8ef0832f2c2c584851d11ae169c4e0838b097a1d7208ac327018a059c1468117032e045431482e3066f0b942978c850d7e04642d390b31d860ca643c89ae85c7004c1d285fd0c461d842d3843f13b60b8c1c24115874a0ca408a854508690ca64aa8bc6832f065c585432782ce0a344ae83a50eb9065e29f85f10c52169c4e0838b064d045e1468167018a18a41a88329032e367c1d2833712aa045a19bc51700262f1471086c10b4e0d141a6419786a20ca419b84a50026045e5d78e210da23f8470585a50b3e065c1358b9d022e2ed2252c51b0a1a3884360843f0f06183429c8c750a2510fe3688fe10b4a06845d088f7077707b42a343379766146c28688fb177a07b426685471fc22e943698eb70f0616a4528833713bd0ca65858b03210e146c46b81ed06510d464be89830b12146c45081ed0b0d0a360628bdb06a217c431485a50b3e169c5d58be313ca150c1c5828c86a338fc5dc8bdb0a3623fc0f684e084870e2483c406d83da01b20b3c0c515722a240b38243156e395c28e88d1010a284c29886c10362169408c84a48487031455c81670a7e17c455c85a70b3e26dc2938aba82cf3e0426e81ed0af503160b3835104861d7406243298a8e0ca2062cb1317b626245b183bb17aa10fc0ed84cf0b4a167c0628bab17c6065c0d0903b17950eee5b189890b0a0eec06286dd0342) (ReplayFast.packedGroup 6 0x153201ac0c5006a01c403a80d3137e091c06289bf0446181c040831706da01bc1b080c10d91034e09b812f010218e4062860704060c5c1b685f30c260b8c35c802d031501d60388137025e020401a8639018a181c101831706da01d42f9877b01a501c61528035818a00d401cc203007100d606282030102150c18b836d00de0c240978137026a09fc37b837b02a600d4111823b042a01c430b83230dfa171c0c1854c864716f42ca85bf0dfd0c26062836d18e6088c115838885ff017c2524235846a0312152ccb90101040e30d82a5006e159c75283f10205091612282ff01050b96122835e84ff03142688341026a092409783bd04fd08fe06283170dbe0d94197866c81030314101808081a7054c069418b818a062c5068326830714fc36d40d38c1641cc2f7823b06b1030e57b8b3b03b6258a05ac27d088900e603a80388103020403ac0750406031203ac0d3018a0c5c367806f05ca060c05a8075005a00bc061857506461e6a03ac6390a86181c18b85f3047e04dc0978309141a24d41938035080e0b8c24189bf0f76171c123807506c10c9e01b83bd04760c9a184c23f025e04dc2a18607062e01bc0c58035080e0b8c24289bf0146091c17fcf9506c1062e303831700de00dc038823b0c2e062c1b0423f8bea0bfa05ac18305ca034c06286cf047e0c243c380b4861317cc308861b099902d630383170be60cd476c8c7305fe0c24309822b0f761bcc05a43358d120d8c30684430dc2399402b813a8613181c18b85f31db20bfc30987bb06a10bfe2f98ed918e6184c26583bc847f060c11680c483070b9406980c50d9e01bc11f854305fe0c5c0378eff026a31cc37483350bc2135419e8b07048a03040c142ff8c4e12ec14a82ff06110cd619a86e885c717cc09b812f09d108fe17280d3018a2eec2a0854705c607ac11f80a30ce90c2618484de864f171c134430986121b4a172c0d313d50b8e172890c846b01bc1d78234824b199c75282d281a7034c06286cf024a090e1238242824b049417180d30456088c06286cf00de0c9c1ac837b025e1ba21bdc6f70acd0c4e339854c850f12ec758865e824b034c111822b06f60314367812504860b8c3058313050e0cbc14c8efe86f71b3c06280d3024a0c9c121c22b0446182c18b806f0be6181c121836506c215c40ac80c107790c9e171850e850f3b6430d828685c7034c1158223018a1b3c2088349018a034c36780ab8456088c037824705c60cbc095837b0ace0c9c06080aa85c73b6430d86dd0ace0554171835f0bbe3e542cc82770b1d104609a838986b21ba2189c40f20920f0c1c4422d80de08d47ea822c824b091c069c60b018a0c5c36785f318e626fc30d84110692034c3038279026e04bc35c81250126023c04a86a50b7a120213cc607062e26fc63985f306c61b7c13c844b0b7a0d8c303861b0c160c4c04a8591054a15ec76f444b847a10e422684bf07f5034e1a48411018a26fc30d8617062e1b3c639806f089604dc09786f704fe159c0a9823b042a1b5c06985bf0b7a1bfe1348c8309011b5e37e83090b8e137c77f43138c36182c2408c4900ae208a13fcc73025e04dc0a9831700de134412483130476085413f83af0dad144e7a48512889b185c83e444b8a1e104606289bf0c361b3c639831700de17cc11f813502560404226844b04831b740a98567048208ec10a841109762eea208c6ff01a6104462446ff8c36185c30585c913660e9424246dd805e10447f6456782a6090401b444d847e182c18b806f0be608d411680c10476054c152444b8d9e17cc03780c5062e31cc4df861b047e04d40958101089a00d42b9902d089610da226c6cf0be601bc062831718e626fc30d823f026a04ac13c86a50202112e2db855284f3159c2cc8fbf0dba0d7a080c1d902a609e42f09059089a112c01b823b042a09fc1d7835f1a2e040237ec5c9141a09a237bc0c1214605747ec46e9a0563b6236fc31706c201bc6398ea90dbd110e22185750ccd1b86085853884f309e411d8f7b04291b7e1b286dd9a2e09a2274c61b0c261ae42ba80370bde13a47f646db8fa6137a35cc4070f721ae449a8c4888130d0420446cf86da0312366c6cf0d9905460a885190dab3bcc2c5415182a239da369c7c704a11b3e7558bfe8d9b3aac61e46c9899e01341898cb88d8f16942d389d08813054c20446c58ece32d2350c5a5120d19d625d8e7b217e03c2227c5a7089d040608082688c1b1a2435044df83e215a21d2c82309be102a1cec60d074a0e74578460d95160e6454f44df8822177c12044c7888e3f0c263428786b2115a120c2870481126e6cd8be08893137c2d285a713cd0d268598348888b426c15543898ae20c9a0bec77302f905462d38f490b4a24c44e189b902a227a21bbc5a7181906ae2fa853b049206ac2248d3486b317a4851835a8673183424d40c580de0312193cf93086d0926019853b089a06aa121d0a305490906222853683a716945fa406f86ee31ac03783891d2a097c19c4181952a1422037c24303020ddc03783890492408c0e985250be60a843038317048219b47a842418baa1bcc19341d380de092430381810c5609041e381d2848309240c0862b06ee01bc1c485f3191240e4303831720460e24336824106c909261c4837703020c1c292862b07be17cc2af83890302))))) (q (q (q (ReplayFast.packedGroup 6 0x1d343aa86c10da2192c0a9863d1676110476441538eaa192c3a686d112a6138400781528257030401080d30c42040c0958a2c81a706bc010860b01a60a620d7c0c11b3e040c0d781d30182040c5ed8eed0e9a1d5436086d10c9618f40f0c0c11615074e2a280c114da2a0434b8a2c835f03044a0818989c2003c4b189a7073217dc7138eb30c85054e83a89628257041c54040b5801e133c29d8c851dde0b4c19b812d016a0f0a081c02101822d6a069c00f071d03260698e50818300d406480210b4a054c09580c11172263c081853b16e22c8c5fa8bef03b606bc2888ff5120e2fb40bec119026f41a46608c7c820700842d2812b16e22c8c5fa81db02062fbc2888ff520d62fb2081c5a5164604ac5fe830f1dba3b82064c5a70b3e054c09585a50182008477681030e9a1d2c3a987550d821b440d6863b0c96032411d813702fa186c29d81890c7a2da40d082fd2022315a0c4c5f715e2206440d8b1903b6379c7648b850ab20e7c0ea417d9dda1d54325874d0e461b44360818902fa18f470e8b6902323ffc63b8b6682fb20740be4189868205f476e8e1c82fb3bb43a686630bee2bc458c81db1bce0b840be8511162d05f600782ab056609f404b8199038204740c44137826e28da0a9c15302fa1694332415382fa04ac2d28a5d0a7e17c412181d30c121d343a586c11646054c0d841d38bf631b40078bec82fb16940958eed0e9606b4010817d11362c020beceed0e9a1b043a585f7146e2bc470e8153943e04642bb9019098a310a095c035025504de52c8239145104ae2d28bab02561694776874d0b661b042cf8a5317d2048c4c6412b8b4a2eac2c1812a8247048c19585791d3504ae2d385a50042040c0958b01025f3bb426b874a82572d9451b8e2915e103262d386c7019226c2081ceed0eaa192c3a686c112da257c49e8ea11f3e389c50f80dd0dc5030601080350182169452e8ac716e2263c59185fd061a0e4c62f86ab036a3b82064c63d1385030601085a5073a1d7203fc30d1d860d0c08c907a80430084064834900fe03041be822081930084064834901820df40e9851d0d410326010834901820dc41be8eed0e9a01fc36080350b4a167c081407f804203041be83711b9a40fc03f812b04f60a1c63e8efe81833734599903f060e34fc346829b04d20b2c10581e080ff00846cf807f06fa00845dd80c102ae0d246e68d3f16660b2c0c840c180420df4314844f07160bcc060407f80fe0dc4010812f047d01fe03f8021097a008411f903f04d616943228eed0e9a1b0436880c880ff00d403f412f9b9a0a6c81f407f8042145c45c827905b101b61948a48804301b48118021025e054c03f81370699054e21f823509721b542a94137860e054c1d483911e920c1c72f85ab1d7e09440be834480ff07b41b8813720720a2403f8140825f01b4811802105c6162409742e380da08fc010c30706e218ac148903f071642740b5802107423e9413b84b91b510b662d385a51361030617c838b1b9a008459985ae80db01b481f816707160c1c31582d90b5616f417183db0ad20e4429f8e5f01810b8e0f7821c85b30c1c6d4825109720e842b09020854b13bc19b84ed209204e2124c4d104910a2601984da809b134c0264213806a1cea035c05700d5054618a9056824b0f942e740c98512146c0928ac080db01b42d589170a2501b603683910eba144a036c3070c5201b40a88307019214fc1528629006a172425c85530b0e31da064c3070c5208fc036c37d00da08c40f485c9098603242508213087227aa152c6d5060e18a415282d9054a0b8c2a2850e85c70c1c314806d05b33e342e442a5817e0c1c31485c904a2118c1be85188543238428e8b3a853734fc3468e9901ca0e82110c2210536147426e429b8a3a248a144c8a311b23fe4480428785960ecc810427f8be214a213cd03f04d63bb43a686d10b4a28547058a288487169c4f84241a13e106211fc4490a3622da069c05701a508ee5b6898d17e608e458f4237899e0a6a11ac53f198a062a0f0c1e1032108b61b8868c84570c1c0a942258b16321477783ed07a104be60385a9025d04c6268853b0261088e2a88fc305e9085621f858b204d080e267860702ae3c4a0c3c4cf18ee0cdc0c3418b98f21e9c2678187836614e409c418386e614920a9c1ed046d04de0f68157031d04c62dd8d90825f10bc478400b85f2002a095c62907160c046e6903f04f61c7c2c0412597d6382c58a41118c56344c2b481ef04ed040e529898d158a10ac482410183d609da069c445058e02f414440c58c4e0ce2060cbb90a3623fa055c60b030d01d6379807481030d54693856880eb3a34571407182220e3419882250cf500e602d8e50806b02042f980c504060c5c01a803900e201d4111822b015608b4062831706da0ccc3038247047d02ae309861b09961b740814075818a181c18b836d010217cc63989bf0dbe184c30d823b047a049411a82d90d120bfa038c0c5007200d41b68203010208b41218278807301c401c80c480e300d4062836d040602042f9860b00e201d419782a101560c4a03ac071006a020403780c504060c5c1b685f3137e186c03a812b026204041204075806a03140388203010219cc2a6860d0c3101c630580350102031418b836d040617cc76c8c730c3608ac1d28287098e) (ReplayFast.packedGroup 6 0x946788e0309c6345c6ee424b9c8638e41258f3101390a563e18e4a83db0334677809b100e08aa0d1c4f71bbd005e0718d671c92033402080770c8e194431b8633003639347ac87e909ee039471780e71c86122c03480cd206a12c472585550e3a384c04481c3002e068c72781ed1c81094e00d8e4d019a327c3e5424d9c26148c78a8e028497359c8718e38847b18dc3e5422f8036393406684b0845707646ee420b9c9202fc73842098376259470d41ed8b2a1f1a0eec1b7021903d667e8e1281e7335404e828b051e38e43578e408037006c077c5bd1c9d006e06680f501de03a46ce80f31c5e006c7238d67007644640ee864913f6390c0f68e13036e187404c834f1c820a2c6ee805d04a507b632380f51c860af40778d6700c603a46ce808701e638bc06681ed0caa07140f7cb1d1c0507b624984911c921a8c72541dd8c9227ec7218e3919ea02740ee8ddd08c207660db8e4b021b41dc709401b81ea390c15e80ef1ace018c0748d9d0076021c0798e2f019a33ac6768e731c92124c88c86470c92193c7ac85cb0caa27ec35e8e45038607147098e03003638e40ee829719e5006e08680ef01e602e400d819515f2410c3038357047a0fe200dc10d0172006c27b85070a0210641f084128037043407780f3017220b42ff835d07f21bcc1048e8d003614cc16f41c19eb60f5a08fc11f210906fe1df83668017002c520418b86e231fa0b5c5352059059e2d388b28117022c44a40c184ca35a42be824d1acd01e6291854c805b0c1c016818b07520dc4060838b00f205ac1a240c186e200b40c583a90c5607040b584c103de186c2b4402d818200d4016801d005600bc09c83070efa08bc14a90a3081e00842f490df0f6a20d43b881be8183062c1c88371006a059c0f6820b060e00b400e822f01820a540ec8021106a22443da888718b21fc2105c1ed02ce062c1d4862b06e2082c18380c10ad20d4c23e420b83160c1c0f68371018218ac1d4856909820fea0c5c18b04560dc401a8031012600ac04a815d1fb214da0c5c3710496062c105424b86e2055c0f6824b0325062e01a802d06e218ac84e801d045e00ac0c58771027234f46eb802111210a36301833f1ed63b42136c83304d9048e2d986c1024508ce119828c83af04740eb8ff484672ef45e18b05046604bc5e04233960a0c3c5e1860516aa2f0408b86090f56169c3a6821713b20dc4368838b1e7208cc81f428d806a292a143c64b0c7e190431e42798c123bb413c427d97ca2d841cc8b1084f317e45ef4001800201da13bc5ef1d1a044c1fb427581ca3aea137c1050de6104a01cc0610071094e1028035045d08f628085071d19066e244845b0d35029e0708f8903360a2c22c80a68477010403b900d01ae38c2111c01f0d0504ae1ad84f081e3178409540c18c2a20e2018c031044603041b8862b07520c1c1ef861b1d7a08ea060c22306e207bc11e80c11d2a020c02a801f02ba1a9c86f850e8183088c01883a903de032c11e84b90182129c6d440c1878e0dc413483a903de030429f850e818303c4060850f09e60a9401486a6847b088c0f7823c8063088c18283710062020c00f815d04a60d7a018c223060e18ac1b8909d060a08f41af826902ba00c400f822e847b08f406584a709723afa111c629060e088a128c38b078e090e2cd8530847f0b5415741d38c0e074a11dc0cb09721b0a110c30f0c020684264874f1ffe16ac39287290cde19042b587e6837f023c00e8093005a024444887d5045e0b146e98db5037e0e041e38dd884170c1c3158305046209dc7f941e19e0e29520e9c31f1fb907060658277094211f20c5c035031504ae2f485ed0519027e007809f025506be2b884e681e312dc0658de101e106263f584ec82fb150c66241538c520e2c095409f888e14f4137854902a6120404f83e904ee09d20a9c5c104ea12da09bc2950976189c2a084470256120404f82a704ee1722095c53d088e187c2eb89930b7209dc25b856c82070e2c31585d90285030e329872680f30a446d4868d1a7e16dc0f7807881831d1c8194021806a02d40608a5b004202d40608bfa8043008406080b516d6262c77680d3163502d601a80c1016a030c010813702a6040c4d3817d070a04ac2fd86090e9a1b040d881190e463ffc6428c2682fb030460f41038182040a0a9ceed0e9606b40a9810301a604aa0a9c99904da258a09bcb7f0a222e2a061c0c101862d1c05a82eb018204dc4d38a81183e0c3c2fd8ee10c1204643a68c8518861b443918c27098a17a40d0852b070e10b41358536826f030431740c38bee18243a581ad016a030c44d81e081870304010897316fe28fc57b830f0bf63b84304850d02321d340618b7682572cec2888b2e820729a42888a7281a71d343aa86c10da2192c31e40c38e46310c64284c51ffa2e0a05ac0350206030c05a81af018216844d180d318620f140ed81071685034e63c8c3f023238745a140c3816a030453e40b5820606bc09580c101a6054c0c481d3018630d45a381db026e3fd4613851d016a249a09bc119023a04dc49340c3801e030401085f71dda1d343aa86630d821b44325863d1676030c6f382e10566025c0e0817d0541074e2d489ff0a26076c08382f0831303040c44153818200840a98ae1186a269c0ed844118bd054e06080211dda)) (q (ReplayFast.packedGroup 6 0x209205fc1c7038a391405ec5ff1c0501160718d9d000e178c2f680b919d633b402280431c723774084878c804f00ec7178003000e17ac2f18ceb19da058c0b680271c05021e01d8e2f0006006c72680bf010e380c05e87411c91030e0dd80c2817b13f4212408780e600ec0018007021e05740ca80070006043c0b08317063a1ec4860858b0fa500ee00180070bd6178c6758ced01d6359c043803b1c8e02e405f80bd0746390c1ca8d9d01d6359c00385e30bda006c7268ceb19da238c3238efb01ee116422f8e4b07da05ac7858e130b06054433f81b91bba042402f80370826084471c8c951c81054600380bd05160a5c1478e391c82081c14040f791c619244fd80070bc617b46758ced19aa02741458e3900c2084a01dc0b9017e02f41d18e43072a36740758d67000e178c2f6801b1c9a33ac67684650076384c07b89a919aa06e414582971bba38e402e821281ef03ac059cd670006001c2f585e319d633b4043c163004e05ba01dc0bd017e0e546ce801b1c9a119405c83a31c8603ac6b3803b010e335201fc52302a100ee00385e30bda02f4675828b051e00fa001c01b1c9a13dc01d8e47016603dc6b3900d0c8e3d6479d86530fd239242828e0300061aec7228e131f4e377403385230a6a05466888e4a81ef02cc01d8e4709ee001c00d8e4d019a038c07581511b3a38bc72485051c06155c0e282091bba07a432b8f7d01ed07a600d8e4d0eb606dc0f3caf51c2502ce05980eb1c5e0544724850503bb05b470141518076391c0718d9d008e006c726846509ee1fa437a900113f607b2059c4f70076391c00d8e4d1ace02cc7248041069502ce282816e807f0544720403b8036393401d848b1c9212343988e4e807700ec00380b31ace00fc0bb816f02ea38bc1ab83dd1bb902ce00385e30bda330c0758e2f01c636740768e4300aa13dc00385e30bda006c72680b919d633b41ab810f0a0a3d74724817b1bba06ec02188751c960fb41e1878d04220eac156892e807f00ec27b8007003639346b380b31c5e155c01f8e0306ae043c2828af91c92017c405862d0a3e138c0ecc035028100fe0598e2f00063a44326900a800702cc71781c509ee006c72680cd108619f419d8003075a0ed401f40b389ee001c05f80bd072a367447186471e7602cc70180f78d7603965868e128167001c1ab810f02b607ac0f48346807713dc00385eb0bc617b400d8e4d017e02f405c8ceb19da39140598d9d01ca38bc07583a31ace390c15d803b039607347098e030a0a392404388e30c8e3d6407b8ddf07c2392c0b5827708b2092a043c17515ea377201dcd670076021c066901a81cb39140e780e51ace03b402a823101ca359c0768e43076e0aec0e380b31b3a021c27b80070036393405c855703b2058c0b9816d1bba380c282872b1c920efc03483e104810766043883b0d3903960e380b31b3a021c27b801b1c9a0334031803b0aae05dc01f91190c8e193479d86550bca0e6c37d8cb703de384a059c01b1c9a038c07380e51ace390c71783b7038e0f5201fc55702ee12bc88c4007803639340ec8d9d0166391c0ee800719d633b4246848b0912393c7248e4b09fe140c23887a8800f07646ce80071ace03947178177003639342ab8a0903ba13dc0598e4703b236740728e2f000e359c00d8e4d017233ac6768003007a00fc6ee8e3903ce39242128e030a0e140413741e783ba13dc0ec8d9d01ca38bc0038d67019a141470181c5043d07760ec8d9d000e359c0728e2f02ee402c00d8e4d03ba392424581d91b3a001c6b380e51c5e19443198d8683bb02cc7ab8e468167001c6b381d91b3a03947178177003639342ab80e71c86005c11d864d0ca21794319819b1c9608bc05981e7076a0edc72283b11a42108a0ecc0071ace006c726820b1c8e07640b1816f02ea31a46ee8e490a0a00a20ecc20b1c8e077405c80bf017a076471783a31c86001c6b3801b1c9a238c66a86470ca20a2c14b828f0ca618cc71c8e410de2315472785830b2a200c725420b83ba02e405f80bd03b238bc1d18e43000e359c00d8e4d0416238c66a865105160a5c14786331c7239043788c551c9e1654129822b8912392a105c1dd017202fc05e81d91c5e0e8c0038d67003639346758ced02c605bc0ba8ddd0052041428385010de6104c12541dd8036119c72641d9800e359c01d801b1c9a155c88c81770c92193432889fb0bca18cc37d8e1303ba391c0ec845908be0a520ecc01b1c9a0334677809b0956377424481d883bb001c6b3803b22321944319864913f6006c726855708ca1d6c0cd8cef0455030e0ee8ddc800f006c72680cd01c603ac6ce8e2f0aae001c7238465041606ec0db8ddd1c2607740338e4b0a4612240618d108417038c6ce801b1c9a001c72380ab88ca03ac7178557019a1d6c32d86330965001e10580e31b3a03ac717801b1c9a02e467582991c8e0154003845908be392c1f682b7208241540b585231c2606dc0e182a70f82069c6ee80f901fe02ac701850702f60572153c6850c6620ba003c01b1c9a122c0758e2f01c636742d6870d0e163eb480089fb19de37740f68007083213dc152c4fd1c0605ec01441ed81c636740758e2f19de3774066809b03da0a860db85230537019c709429981d638bc0718d9d0036393423280470b5a1c347d686eb1f72) (ReplayFast.packedGroup 6 0x40c2558d9d08b2026a084ce49054a08ca079c4e31c92122c0088555000e13dc28f871b0cc23d643868ddf1c96151424f902d0f8a11646ce80d5095500fe00388e30ca218cc32685e50c9227ec06780110aaa12ac24684891c9e392c67e809501e6384c72186fb007e38ba081c7951c9a000c16380110aaa036c07f405f80be1c3203dc0110aaa001c03d40ff88b211c411584aa81ef390430e8e4281db071421084fd017a1a42075ce130022155400389a911c6393432685e50df6158471740e58b8e16f47218e4f057a3f1a071c105006a4312066c5c31c8502fe22c84611666367205ecf591e76106400a814c810f037c0038003058e11642388e4b09121e7a03dd00d0ca218cc014869a80bf359c0038712808b06a43f440298006116423280b2802300440148e4700be359c71f8d9f008214645dd8119000e00d403d8d890c8e193c79d86bd008a3e0404380bc808b13dc003815715ea011205ecf6f060e390c2d380d905dd021e18685851d85017e00885191776017c773811680bf0044028803502120502014c02900be00440ec40298022088a013c4f7084d00460088e491982021c6b380271c9a004472480291c06001c7238eef201a191c79d80b909ee02fa043c0271c9a004472480291c06019474a8e2f01be155c0e28863017a391c04383f3009a1a7c72540bd804e39340088e490052380c74a8e2f0aae218c0e280df00ca0fac043c2650f92390c7278267091a0af444b4029802239244088eef1d3900460138e4d0006004405e85571c5e05e40f94011810e00a426784f7004e393420b80031c06142430380cd1ace3a5402880831c5e04d42ab8011149e2f5455b83a7061a0a32066c0071016031e74880bf8d760a6a043c02909ee009c726848b000e000c1a080871c06152406582b5002238bc74a8d6701b6222c0f340879dde017c1a08029004e393400180bd0aae38bc0bc83dd0a9207e404380cb075206fa05ec02909ee009c72684e3000e23e428f817b0c5a202c6b34029804e393408c823309fa13e40148e03026a1ebc7178557149e26040988bc504c22c2205cc4a30a9502ce1638d9c8137001c471864d0ca21794319809b09fa380c3d78e2f0aae1bec2d68e1308be05ac725409b800e238c326862d0c8e3cec018851f1c96155c71787af02d601160228e02805313f40148e02804f009c0018f8c804f009c7248e73013502ae71c80071ace171c721829719a9026e6758ced0ba617842f684cf21e5009e013800708ee11ac6ce8e4b013602746b3803109ee3f0a04ec17b0161026e2358e4b08b2380c27e818d0a4639b2022c6bb1c2500c62bf88e2804f18d47778e82800f000c0b180271c5e07cc0138e2f000e359c0b781751bba1ebc0018163020a07c403782a2805700d4018815e800f001c72681630162009c717802b0aca01142798051006a026a022c0071c9a058c5068ddd006a047a015c0071c9a058c05880271c5e33ac676802b1bba014401a8045013704f409c810b09d9011630d855e8057009c71781691d02380a003c00702c61ad400380271c5e02ac6ee8fdf00ae0b2c6b3804502c6000c015892d1cfe040c0f94045800e009c717800319d633b404d816305963f7c23d8d02805705bc6b340078056001c7238163000605bc6828d66805701140b180271c5e0574015815f000600d401881f0813705d46ee404582c6000c022815b0e56007c6ee81750106359a022c04501360272055c1751acd02766ee80271c5e058c0018ceb19da34a40f88c79001a22bc12c83cd0041026e0e980271c5e01140038e4702c6000c02f81f102720f1c18b8678810f017c67683ef07e21ce47534045800e391c0b180031a0a0112023c0d5095a026a022c0071c8e00d40138e2f1ace09a4030816f02ea3a9c6ee40079b3a119402383fd095201140438007013a0254725847f07ca100401a84e3005600740b187e5027e04846ee409d9ace119406a80271c5e00fc64f8146800f01146b38d9d0c62001a043c0451ace390c6ce823d08ca195c381870d0cee0274409828b051e38e47278e41040a1abc16b82831c96160c7dd40459b3a021c01180531c7211941328e43013a196c31988131c9e1f24022408782c6000c041404598d2392201fc48d079e393a013c02703b900ee232846e804f009c0b98ddc804f05dc6b3816300a2041400dc0350271005e01a813c800f19443e54003800e006c72680cd000600ec71780bf004e391c0228d67016608ec02086470c9219340f289fb0bca00fc70980170eb6031c0f18d9d0aaa039c77e8e430a460edc0d38e4501fe02f200bc0030fa6021c6ce803b1c5e00fc70981b51bba015c0038109004e391c02280b3002e006c6b3823b0c8e194c72680b90a46344472583f306363bbc862403f804e391c00d803b008a02cc6b3823b0c8e194c0038e4d02263bd467e803e810f009c723801b007601140598d670476191c3298e2f000e39340db80c31c26392c0898ef50a463442022c03b1c5e001c0718d9d008a009c723801b1c9a038c0558d9c804f021c6b380e31b3a001c01d8e2f004e01160db80e4804f009c0438d6701c636740038003007638bc05f801b1c9a1d5c34c863301d601141f583ed1c92392c22f85ac81d7006c7268027007638bc0038003017e155c0438d6701c636740768e4302a2))) (q (q (ReplayFast.packedGroup 6 0x36c32483c90bba06d46788e2f1c92340c7fd8190805700fc0148d9d08e2391c2368e4d08b202540088ddd008e392467886e70dd63d643868fb90fd216b470184f71c5e05fc0158e86808f00fc0148d9d008a00446ee84711c8e1394236879308e6018470983f312fa393422c8089002237740018ceb19da06d47178d0302fe380c03281c904ca1f2472181d51c9d01160088ddd0052367401f84711c8e11b4726879308b2018470980fd0006028c0088ddd09ca012c003804f00b2359c71c900d0c92177479b8405199a086c4eb403f8052367400180a90022377401f8e470096018470980fd011200a46ce800700060a2c0228023009e01647858d671c72160c031819d056a09ec72081ff04e61ab431b85b1201a01dc1f18e4d008e3922022c0291b3a000c052403f8052019c6ce402980223774021803f1c5e03440dd80010052384c29a8e671c8e13943358e0302ca15546864029807e38bc0088ddd0376000407e81c30052197420e80451c8e1a4c7338f61017500a634a8028807f02540088ddd000e01446b380cf11c6018470981b9069e017c000803f1c8d0146351801100e2391c028806a80e3392400f8e0309fa00446ee83e300e201ac418849301dd007e0088ddd000e000c0bf8083003e01540ae8e4718fa42e2038c4e500861bd42ee8469080101ae0088ddd000206e470980618a6a3c62023c0471c5e000c675846d1cea127421184c3119e189c062800f0101011e1f980d71cd6359a01dc57f00ed00566b380151c72001c00185c7097616f47218e4f01b20af4837864f0d7a3f1c1748d9d0516331a00ac0110006018425c84bb002a102c08d8747090d005623a84c30a7e102a000ce4d01aa00446ee8043000e000472384e50eb600ec32b8015029100066608e4d01aa00446ee8043012e001c724848b008e116422f8e4b012a0fb40358e2f0a5a05ac15b90551c2613bc29180711ace017c000407187da0832035c48b00223774021804708be392c22c80070aae20bc38785e50df605ac70940678006311202fc0111bba06e407e86470c9207944fd81a7002237740dc80030396391424f83a1072e03da022c0111bba06d407e8007008a1d146b380511c8d00a600183fb092a00446ee8681034a00a472183b9059e16d2014c0111bba03f40e18681034e148c00183fb00be393c00380dd03c615547338e470022377407e8495000e00a43a286691eb2152c74e84f71c92124c418405f800e0b4416e8e43004a3912028c3ed00aa33da022c0111bba070c20f8e4d01ae0d3c7238e670a4605c2014c1c30022377407e8e030052359c06b85cd069e1a0472381a7007f148c7334029839e00440c78e031bba03f400380b11c8e1d143348f3b20c21aec72484f721dd009606e8700802f4034817819a8023000c00880171c8e009472480451c0604140288e4d0052017c68b8d67007e01ec6ce8489011e015c78190c51c9639fc09d850507e6065c6ed405f8a7e13b47778d1e80a30094724849700a2009474b8e4880a30094724801700220fd40a1809a808b011401285931c9101160a280251c92005c0088ceb19da2bd4709804500be359c0288035028214fc2ea84ed0bc217b415f405f9c5e005c72380110aaa001c00180730082064c32685e50df6367404780571e060b1c09d8139009a0c640384045802e391c008800319d633b42b185610aba393401480451ace00fc03d8d9d091a3c0c1638e4f02961d2410e90c5031201aa022c051030a006a020c0412231009600b80110aaa001c02284e30a7e13b408580251c0613f4829871b1eb23cec6ef86bb01ea392a012c011008a14fc00b84ed02163bbc2ea84e31c8e155400380030f5e3c547178e1302ba05ec6b3804101ae01dc324864d0bba179401286fb08b202ca022c05f1b3a01140718e02808b13f411984fd0006017c6ce8f03002e391c008800719d633b42a2800f00ce156c70980451c99017e0088555000e017c72680871c0613f411985450ac2019c717809d1c25021e05e8011002e025c2a08087090502f600b8e47000e000c1638d9d017a392c23080c31c06345c6b3828511c600c432384f70ca61ebc40382a11c5d030e05e8e4b091e000c1638d9d002e391c230800709fa20c40c686f90a46031a05ec003058e367402f8e4d0022155400380871c0613f42b08e2f021a027616086fa810f017c72680171c8e004468b8d670ac219ac71780c301d5017e00b8e4700221554245802901aa01ec2558d670e1a345c7d68fb91c05005e0088555000e005c72687951b3a017c6b388e30c9a17942b08e2f0df6079a02fccc11c92017c725848f002e39343ca8d9d00221554003809d1d2a380c71784fd01a203b411981b70a8a0a6a02fc0171c9a0fb42358e671de6103200bccc11c92001c001848b00be03cc38687090c6e021c72581031b3a238c6b38d17002e06147018e2f09fa071405e410388e20b1a079ccc11c92017c04d848b002215540818d6701b603cc25541039982392402f809b002e061471785ad01e71164206409b806a0802043c0110aaa001c7d686371bbe13dc27e82a51c06359c3d788e31c5e021c6ce405f9c92122c00885550006017c01983ed009a392c6228d9d01aa117c01f84ab1ace1c340848fad0345017e2718e4901e604246b380db00be036c24580110aaa) (ReplayFast.packedGroup 6 0xaf40708c99194a07347208e4509460e8200cc0111bba391c02580291c960024726845b09ca1f34291800500322e7423f84a3059a153a00cce470052392c0048e4d0022377402584e50f9a148c0028c7d055202e2004c0051ce60022006ccb918f21b62004c005092e000471780111bba001c72384e50012380c0bf8e8110561ad415485451b3a229478a81b91c25002672380011c5e33ac676825f1c7200246ce804f190611e448785c4801300446ee80fb00ca00a472583e5009602340068009003100360148e4b07ca11840088ddd09ca012c006840301f6001c10c8129001219c2006c6ef00131af407240058012001472480011c5e00a472580111bba001c0068e4d003e3a046b3803d01b600ea00fc0011c5e00142aa801f001a39340148e4b1c92123c0128d66801b000471785610012000471780050052392c72483e70022377400380031d02359c01e80311b3a377c05787950df21774723862d19e2139422c85211d7602d2004c4f7001a00247e18e4c8013392400280011c5e00347408d670022377401e800303e613e427d84f70052392c1f3848f00d20234003800901b6009472380770a22142c32386491eb227ec79b9051007e058464980f91c26167409482710ade0c446ce85d1202a1c7c35f86cb00fe2b3c8268758807f00140008e2f001a3a046b380070022377401e80db00ee191c32489fb0ca60024723800303e607dc6758ced02aa00fc6ce825500b61ef41e0868c807f39240148e4b00223774138845f1c26403c403400d9c9213dc0008e2f000a00a4725848f19d633b42aa85611c9a00946b3817f02be03c40064025800238bc0148e4b00223774003803d01b6005c03b8e470ca218cc255845908be1c7c6ce400d8022310c0008e2f00523774003800303e2057c821800d1c26429445785271226068422940059c92380c27e8e490052392c70180051bbe00446ee80291c960f9c247800700061bd437c90011d2210f40a786bb1f4e0cec7098e4501220dfc62783ca801300a47258007201a036c3288633206900160028e4d08b2000471780030ac23e32002c4590052392c0008e2f08be116c6ce871f1c8d00060148e4b00223774000848f1c9200146b3803d2232191c79d80091c8e20441f58e03004e386a004c0291c9600042448e4d0922393c0088ddd000a359c01e91190c9217743238efb000613941f2840108b211842188d9d011e08740568e411c86325475d8e38800b073c0148e4b0002123c72484891c9a00440028e470fa200446ee84e5039e00a472580071c06063c07d86b500b23672002c03f016100060208e4f000a39140e380291c9602340088ddd000600046b3803d01ae018410e888c8003010472780051c8a010c00080250576011a000c1cf0052392c0088ddd00ca00240348e031c92014472680011b3a011472384e508b6017a028c0691c92019470185050022377440885971c8e1f6c27288568087037c06e8042804b010472784a7000a39140e380291c96023400186b70caa1af434880251b3a023c02780a30516032c168829d1c85010e72185c31c9900960e380111bba001c0dd8001004a0332020c0051c8a071c0e780291c9602340088ddd000e16ac16480411c8e01446ce804301a206ec00080611ace02c40c788111c9201a41f3829f189a030434880251c850186031806080a3001472282c9038e00a4725808d002237740288d6700c600f406b80619e124462028c0411c8e001472282c9039e00440228e4900d201443ca8e4c80a300a4725808d0006037c2ab8d970c6603fc622404590220212020c0051c8a0b240e380291c9602340088ddd000e13940208d67008a00240348e4900b201446ce405f8052392c1f280111bba012c00384010dce1bb432984550876049c29181b51e2a384a02cc4610f9d01460e780110d6a1f4484440458052392c04680051c8a071c16480411ace011406e804784ca390a022c0291c9602340e382c90082359c1f280111bba13940258fb50dd602fc200404180c6035c7848040800b00a472580111bba000c0228499074239040238e47009613941f280051ace018c06b80410c8e192431b86530bba10042308d9d011e0dfc727808b0d1e070c0e2824c800b00446ee80471c8e13940148e4b000e000c0028e4f1a3a0dfc6ce809108c21f3c07e8e12800b00446ee80471c8e012c001804509320e8472081cf0052392c161800506f202440478e13049e36743b484610d5100160148e4b1c82163472380111bba390c12f8e3903fe325432c86b31b3a07ec00284591665011e02280471ace000c24c83a11c82097c1328e391c8603bc06e8029194a392a023c0d70022377401e8003008a12641d08e41223219244fd87951b3a06ec04c861d052609647214045802237740038e4d0aae01146b3803d141101160148e4b1c9a037c0008d9d008a39240398003011e0dfc02380c120a23eb4386882e808f00046ce80351c9a037c2ab80451c9201a4001808f06fe393c0148e4b011a390c13382bd014e1c4435e82ed05d2097c0e8819f1c710116001808f06fe393c0148e4b09460e8472081251ce2391a01fc811031d00060088ddd03760002015d00100f23442014c0111bba018470980fd00523674003800319d633b401f845908da11c42398e4d1c8e01140158d67201a)) (q (ReplayFast.packedGroup 6 0x3e000803a801b25ac097895c800b002c00389e51312005413c874d006a295c0918bb9000221c42d28bab0866189c00684bb000a400c0808e3c800700543058629005a003c1c580030b4a38fc1078baa8007003c1c5800b002a00b431482790e9a00d430585a50022293c4c08ba30246083c0014011801600ec00585f7001e09e43a581ad00320044016851880230dcc34683910c45003e0058015000e00b413c874d006a26bc4f289dd125e0b6c09185a51c3a275c4ea811d000a05f401d400b822e001c4f18011002a2f940078987006a29545888bc9037a00f45db800b0466088417d400f801e2ea400b827d16c22f9401a8a55000e278c5888bdd1c7a261c2d582870d89005e01a8a55000e278c5888011179221b41c583010306126c13f8bb703c20454113854109760442008c3250606126c013813710da004400b82328023151404f400f8b4a0052006c03504f21d34360800d001e058c08f81b10a362c0a007c163006a08d4008400d806a00340b1806c801b169c0b18035135e00042284009939e27944ee892f04722702003c5a7002900060058009000e006430384cf0be20034007879b00ea175400d80350836097c0fa828b048e096400081df1c6e35846e78e3300960ae200dc25d0011003e303825d004a02da006c00b00de08d4006860f06e2062c83680b6801b002c00480070032181c26785f10f3601d420d80090032003c267845719ca18540c5837105f209d40e0400b800e41a425185f1198a3a5c308880480130034005800902ae001c303800f099e17c463e84ed026618441738445003e32fc1ff400d80920022005c17d0013003c003800d0032133c17e82ab05661ad40048611016e115c1b886b100fa3e2c00540098c0e133c2f8879b197e15d401186f30bea115c052861501d20022006c00d000e006c3cd84e7000e006c00686070be2007a00dc00d0036133c30884ec8037181c2678cc2801b00c400c8eef001a00842a18428801b056400d4007800e007418e8019001e00a401781570c6a0dd481c800d0192010412b823e805f00a418b831f063a006409c832d005e008601086cc805331f4003c31f00520c741e185eb0c0e13d40198029063a0c7c003808f006e101c74f80a4806700a418e831f000e023c01b83eb20d2101c18b8588800f0c7400c8317063e0bdc00784cf0a86001c72890ab07b100a618e8019001e00e200ec019063a00a400e802f801e133c050826300ba394200ec023003a003c01c823718fa0cb406440298bce003c2f88029191200cc01785e7001e00a4107801908ba14bc2ed83a3048500ce2f3800f0052083c00c83712026080c34385db04a24272017d0ad0bce003c3b680298ac6003c01483bf07b20f4c19e40298c52185418e802f033207d200cc03500660c7418f8019007e00a404a803707e641a409c4029806a00cc2f5831d063e006401f84cf0a6e024c01b802907d63f3c09c4029806617ac29b8093086e006430385d5008600a47e84043806a00cc18f8019007e04e2020c25b05c900fe00c8057007d006600c804100b631f2020c019007f003c1144019806617ac8518033063a04ac019831d063e00dc63c85eb00320f0c7e88436806700cc305879b0ae215cc01a8607001e17c463e803f02b20104173803700b608a2020c60b05620fe201fc60b035e1e6a019c607006a182c3cd85730ae20a2417e800f099e17c41ec83ff006500f65e4800514aa2c445e981d7130d00ce1ec860b0366104c1b78138806300d409e84eb030d00ae01e8033002200ac21f9027042a3a24112402b805600c45c08c231dda1d2c0d6889b166100c6008803d0056167c2d18b7f13ee266460f80311dda29a40698b2e805700d42fd860900562d7c5298be3130a034c587403d8c4a1a2a01dc511046500ce0158434806304d40fe80128023001428a8232801b023c1b58b32800b005425a800d11ce01bc00288ff11fa004c77688d70e9a1eac36882170021003647e8031001a23fc77687550c9600ac46b81071d421b94713403191fe00d400287ab11ad00ae2cf8014805304cc0968249077e1022013c29102a500662688018804b014c122401f89b2060200cc0330355005e5e98be51622261c5b081db04d90056585801506422f6c5ec85f70c121eac70e8755042e04644c180211a460a1c08e854316b623ec63b83bb046614445e640118c5240fc135875f0722004200ac03514a100461b8909c801b00d4002c8c9118e059c465800d117e00143ae400d8026232c11683910eb900260738fb6800f01341b44005873222f2001cc11002630440018b75182604bc5934003964e303c60885f90c121d3400186d10d820ddc4f9830f143e085c81f826b07060e441164003806a2982000c0010006391c004800500223774003850509fe064427890b880030004717800d1c9a15847e1400d8052392c0018e470012359c003900d002e19242aa802a800700141f58027001208cc0068005000238bc00880030a0a06440f9400d8aaa00246b3800d1c9a00a472580050e62393c2488024801b00240028003001a00543a8400d800600148478d9d1a2a125c0008e2f00221164006841501560026002801907d60004717800300aa020c0bf8e03004e00446ee80fb0052392c0048e4d09120234003873104be09947278e391c86) (q (ReplayFast.packedGroup 2 0x1c001800504f2002400a85a50eaa00d400784bb001a26bc4e7828705b5003e5238b51050e2c02006c6271c1a002c13c874b035a16ac3bf4009802a002c13c87550c96002400582790eaa00d4006800f149e2d641438b08801f002c13c87550c96004411c800f1f51004600582790e9a00d451a812316a6) (ReplayFast.packedGroup 1 0xa80030016004c01a82790e9a0c2c2cf8a53130a048c5da80010055000e0058013002a001c00180050b4a0024007892f12f612ec006400f8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32848 : (runProg 6 (evenMask 217) (s32848,get4 s32848 0) p32848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h79 h84 h93 h108 h111 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32848 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4332,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5293 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R Z5749 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z3030 57),(R Z7192 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4616 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),(R (R Z5407 u114 114) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1974 u118 118),Z6108,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3445⟩,⟨⟨(R u1 Z404 1),Z4849,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1223 120),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u111 Z2228 111),Z6468,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3663⟩,⟨⟨Z578,(R (R (R Z4995 u36 36) u78 78) u100 100),Z578,Z578⟩,⟨Z1461,Z5621,Z1461,Z1461⟩,⟨(R Z2635 u52 52),Z6895,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4388 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z5325 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R (R Z5809 u115 115) u124 124),Z1791,Z1791⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7343 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z292,(R (R (R Z4739 u36 36) u78 78) u100 100),Z292,Z292⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6200,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501⟩,⟨⟨Z456,(R Z4887 u124 124),Z456,Z456⟩,⟨Z1288,(R (R Z5540 u93 93) u124 124),Z1288,Z1288⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6576,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3733⟩,⟨⟨Z609,(R (R (R Z5042 u78 78) u114 114) u115 115),Z609,Z609⟩,⟨Z1564,(R (R Z5655 u36 36) u100 100),Z1564,Z1564⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6972 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z5348,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1897,Z1897⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4787 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5454,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2076 120),Z6292,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3564⟩,⟨⟨(R Z491 u78 78),(R (R Z4946 u78 78) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1364 u28 28),(R (R Z5570 u93 93) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z6731,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3824⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1635,(R (R (R Z5678 u36 36) u100 100) u124 124),Z1635,Z1635⟩,⟨(R u120 Z2912 120),Z7060,(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R (R Z4208 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4486 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5375,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R (R Z4820 u93 93) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5498 u114 114) u127 127),Z1182,Z1182⟩,⟨Z2131,Z6380,Z2131,Z2131⟩,Z3618⟩,⟨⟨(R Z545 u79 79),(R (R Z4969 u78 78) u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1389,(R (R (R Z5596 u36 36) u100 100) u124 124),Z1389,Z1389⟩,⟨(R u111 Z2489 111),(R Z6783 u28 28),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3882⟩,⟨⟨Z779,(R (R Z5254 u36 36) u100 100),Z779,Z779⟩,⟨Z1659,(R (R (R Z5703 u36 36) u100 100) u124 124),Z1659,Z1659⟩,⟨(R u121 Z2956 121),Z7106,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4362 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R Z5303 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5766 u124 124),Z1756,Z1756⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7296,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u93 93),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1981 7),Z6128,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3452⟩,⟨⟨(R u65 Z421 65),Z4860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2239 u108 108),(R Z6496 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3689⟩,⟨⟨Z586,(R (R (R (R Z5001 u36 36) u78 78) u100 100) u127 127),Z586,Z586⟩,⟨(R u126 Z1539 126),(R Z5631 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2726 54),Z6917,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4400 u93 93) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R Z5329 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5828 u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7356 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4744 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1119,Z5439,Z1119,Z1119⟩,⟨Z2030,Z6232,Z2030,Z2030⟩,Z3517⟩,⟨⟨Z464,(R Z4894 u115 115),Z464,Z464⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5545 u93 93) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6604,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3741⟩,⟨⟨Z625,(R (R Z5047 u78 78) u115 115),Z625,Z625⟩,⟨Z1584,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1584,Z1584⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7041,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),(R (R Z5353 u36 36) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1908,Z5968,Z1908,Z1908⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),(R Z4797 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5465,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6308,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572⟩,⟨⟨Z503,(R Z4953 u78 78),Z503,Z503⟩,⟨Z1370,(R (R Z5577 u93 93) u115 115),Z1370,Z1370⟩,⟨(R u111 Z2438 111),Z6736,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3854⟩,⟨⟨(R u7 Z716 7),(R (R Z5230 u93 93) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R (R (R Z5685 u36 36) u100 100) u124 124),Z1642,Z1642⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7067,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4498 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5384 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1943 54),Z6040,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3412⟩,⟨⟨(R u71 Z364 71),Z4830,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5504 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,Z3633⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1393,Z5600,Z1393,Z1393⟩,⟨(R Z2506 u108 108),(R Z6847 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,(R Z3898 u78 78)⟩,⟨⟨Z801,Z5260,Z801,Z801⟩,⟨(R u1 Z1678 1),Z5713,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2961 121),(R Z7118 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4369 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z5314,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5772 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z3198 126),Z7320,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4688 u114 114) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5424 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1993 7),Z6168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3469⟩,⟨⟨(R u65 Z428 65),(R Z4867 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R (R (R Z5530 u36 36) u93 93) u100 100) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2248 44),Z6516,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3694⟩,⟨⟨(R Z596 u108 108),(R Z5013 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1553,(R (R Z5641 u114 114) u124 124),Z1553,Z1553⟩,⟨Z2757,Z6923,Z2757,Z2757⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5338 u93 93) u124 124),Z917,Z917⟩,⟨Z1874,(R Z5839 u114 114),Z1874,Z1874⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4750 u78 78) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R (R Z5444 u36 36) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6248,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3524⟩,⟨⟨Z480,(R Z4926 u78 78),Z480,Z480⟩,⟨Z1336,(R Z5555 u93 93),Z1336,Z1336⟩,⟨(R u111 Z2332 111),Z6636,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3763⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5197,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5665 u36 36) u100 100),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2839,Z7048,Z2839,Z2839⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4464 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨Z3359,(R Z7633 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4801 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5472 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6328,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3591⟩,⟨⟨Z518,(R Z4958 u78 78),Z518,Z518⟩,⟨Z1376,(R (R Z5587 u36 36) u100 100),Z1376,Z1376⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u127 127),Z6741,(R (R u111 (R Z2452 u79 79) 111) u127 127),(R (R u111 (R Z2452 u79 79) 111) u127 127)⟩,Z3861⟩,⟨⟨Z761,Z5236,Z761,Z761⟩,⟨Z1651,(R (R Z5689 u36 36) u100 100),Z1651,Z1651⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7073,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4240⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4512 u36 36) u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5396 u127 127),Z1044,Z1044⟩,⟨Z1957,Z6056,Z1957,Z1957⟩,Z3418⟩,⟨⟨(R u71 Z368 71),(R (R Z4838 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z5510 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),Z6420,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3641⟩,⟨⟨Z557,(R Z4983 u78 78),Z557,Z557⟩,⟨(R u84 Z1425 84),(R Z5607 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),Z6887,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3976 u78 78)⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z5267 u127 127),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5732 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4377 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,Z5319,Z873,Z873⟩,⟨(R Z1787 u36 36),(R Z5785 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z3206 126),Z7332,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z268,(R (R Z4730 u124 124) u127 127),Z268,Z268⟩,⟨Z1103,(R (R Z5429 u93 93) u124 124),Z1103,Z1103⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6184,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3475⟩,⟨⟨Z440,(R Z4881 u124 124),Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5535 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2255 44),(R Z6548 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3715⟩,⟨⟨Z602,(R (R Z5023 u78 78) u114 114),Z602,Z602⟩,⟨Z1557,(R Z5649 u127 127),Z1557,Z1557⟩,⟨(R Z2767 u118 118),Z6937,(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4420 u93 93) u127 127),Z35,Z35⟩,⟨Z943,Z5342,Z943,Z943⟩,⟨Z1888,(R Z5849 u127 127),Z1888,Z1888⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z318 71),(R Z4778 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2064 120),Z6264,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3547⟩,⟨⟨(R Z487 u78 78),(R Z4939 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1340,(R (R Z5565 u93 93) u127 127),Z1340,Z1340⟩,⟨(R u126 Z2377 126),Z6688,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3786⟩,⟨⟨Z657,Z5211,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5671 u36 36) u100 100) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2855 120),Z7056,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4474 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5366,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,Z3378⟩,⟨⟨(R u7 Z340 7),(R Z4815 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5488 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6356,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3613⟩,⟨⟨Z535,(R (R Z4965 u78 78) u127 127),Z535,Z535⟩,⟨Z1384,(R (R Z5591 u36 36) u100 100),Z1384,Z1384⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6754 u28 28),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3868⟩,⟨⟨Z772,(R (R Z5249 u36 36) u100 100),Z772,Z772⟩,⟨Z1655,(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),Z1655,Z1655⟩,⟨(R u121 Z2952 121),Z7086,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4254⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4568 u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1050,(R Z5402 u127 127),Z1050,Z1050⟩,⟨Z1965,Z6076,Z1965,Z1965⟩,Z3427⟩,⟨⟨Z387,(R (R Z4842 u36 36) u100 100),Z387,Z387⟩,⟨(R u84 Z1219 84),(R (R Z5516 u93 93) u115 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2191 44),Z6448,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3647⟩,⟨⟨Z573,(R (R Z4990 u78 78) u127 127),Z573,Z573⟩,⟨Z1432,Z5613,Z1432,Z1432⟩,⟨(R u54 Z2579 54),(R Z6891 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3987⟩,⟨⟨(R Z809 u79 79),(R Z5287 u115 115),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3020 57),Z7138,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4340,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5299 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1737,Z5753,Z1737,Z1737⟩,⟨(R u57 Z3031 57),(R Z7217 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z189 u100 100),Z4624,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1072,(R Z5414 u127 127),Z1072,Z1072⟩,⟨(R Z1975 u118 118),Z6112,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3446⟩,⟨⟨(R u1 Z405 1),(R Z4853 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 Z1224 120),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u111 Z2232 111),Z6472,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3665⟩,⟨⟨Z580,(R (R (R (R Z4996 u36 36) u78 78) u100 100) u114 114),Z580,Z580⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5626 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2719,Z6896,Z2719,Z2719⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4390 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z5326 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u100 100),(R Z5813 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7344,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4740 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1110,Z5435,Z1110,Z1110⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6208,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3503⟩,⟨⟨Z459,(R Z4890 u114 114),Z459,Z459⟩,⟨Z1296,(R (R Z5541 u93 93) u127 127),Z1296,Z1296⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,Z3735⟩,⟨⟨Z615,(R (R Z5043 u78 78) u114 114),Z615,Z615⟩,⟨Z1565,(R (R Z5656 u36 36) u100 100),Z1565,Z1565⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6992 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R (R Z4074 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z5350 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1902,Z1902⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z326 71),Z4791,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5457,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z6296,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3566⟩,⟨⟨(R Z492 u78 78),(R (R Z4950 u78 78) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z5573 u93 93) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),Z6732,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3833⟩,⟨⟨(R u7 Z707 7),(R Z5224 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1637,Z1637⟩,⟨(R u120 Z2914 120),Z7061,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4487 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5376 u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u54 Z1934 54),Z6030,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R Z4822 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z5499 u115 115),Z1196,Z1196⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,Z3619⟩,⟨⟨Z546,(R (R (R Z4973 u78 78) u93 93) u114 114),Z546,Z546⟩,⟨Z1390,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1390,Z1390⟩,⟨(R u111 Z2490 111),Z6784,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3883⟩,⟨⟨Z780,(R (R (R Z5256 u36 36) u100 100) u124 124),Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R (R Z5704 u36 36) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2957 121),Z7107,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4266 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4364 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z5308 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5767 u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4652 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5420 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6144,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3454⟩,⟨⟨(R u65 Z422 65),(R Z4862 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z1235,Z1235⟩,⟨(R u44 Z2243 44),Z6500,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3690⟩,⟨⟨Z589,(R (R Z5006 u78 78) u114 114),Z589,Z589⟩,⟨(R u126 Z1541 126),(R Z5632 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2729 54),Z6918,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4405 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z5330 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u115 115),(R (R Z5831 u115 115) u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z3306 126),Z7362,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4745 u78 78) u114 114),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1124 u118 118),(R Z5441 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2052 u36 36),Z6236,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3519⟩,⟨⟨Z469,(R (R Z4923 u78 78) u93 93),Z469,Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5549 u93 93) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6612,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5053 u78 78) u127 127),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5662 u36 36) u100 100) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2825,(R Z7043 u28 28),Z2825,Z2825⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4461 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),(R (R Z5354 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,Z5972,Z1911,Z1911⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4798 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1158 71),(R Z5467 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z6312 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3574⟩,⟨⟨Z514,(R (R (R Z4954 u36 36) u78 78) u100 100),Z514,Z514⟩,⟨Z1372,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1372,Z1372⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6737,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3858⟩,⟨⟨(R u7 Z719 7),(R Z5231 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,(R (R (R Z5686 u36 36) u100 100) u127 127),Z1644,Z1644⟩,⟨(R u57 Z2940 57),Z7068,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4506 u36 36) u100 100) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5390,Z1023,Z1023⟩,⟨Z1951,Z6044,Z1951,Z1951⟩,Z3413⟩,⟨⟨(R u71 Z365 71),(R Z4832 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R Z5505 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2180,(R Z6410 u28 28),Z2180,Z2180⟩,Z3635⟩,⟨⟨Z551,(R (R (R Z4979 u36 36) u78 78) u100 100),Z551,Z551⟩,⟨Z1421,(R Z5602 u114 114),Z1421,Z1421⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,(R (R Z3927 u36 36) u100 100)⟩,⟨⟨Z802,(R Z5262 u114 114),Z802,Z802⟩,⟨(R u65 Z1689 65),(R Z5716 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2962 121),Z7119,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4372 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5315 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u114 114),(R Z5773 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z3199 126),(R Z7322 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5425 u93 93) u114 114),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6172,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3470⟩,⟨⟨(R u65 Z430 65),Z4868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2249 44),Z6532,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3696⟩,⟨⟨(R Z597 u108 108),(R (R Z5015 u78 78) u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1554,(R (R Z5642 u114 114) u127 127),Z1554,Z1554⟩,⟨Z2758,Z6932,Z2758,Z2758⟩,(R Z4058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4414 u93 93) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z5339 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1876,(R (R Z5841 u114 114) u124 124),Z1876,Z1876⟩,⟨Z3320,(R Z7434 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z315 7),Z4768,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),(R (R Z5445 u36 36) u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6252,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z3525⟩,⟨⟨Z481,(R (R Z4931 u78 78) u114 114),Z481,Z481⟩,⟨Z1337,(R (R Z5561 u93 93) u115 115),Z1337,Z1337⟩,⟨(R u111 Z2334 111),Z6652,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3764⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5204,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5666 u36 36) u100 100) u114 114),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2842,Z7053,Z2842,Z2842⟩,(R (R Z4114 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4468 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5359 u36 36) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1920,Z5988,Z1920,Z1920⟩,⟨Z3372,(R Z7643 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),(R Z4812 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5484,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6332,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3593⟩,⟨⟨Z519,(R (R Z4960 u78 78) u114 114),Z519,Z519⟩,⟨Z1377,(R (R Z5588 u36 36) u100 100),Z1377,Z1377⟩,⟨(R (R u111 (R Z2453 u79 79) 111) u127 127),Z6742,(R (R u111 (R Z2453 u79 79) 111) u127 127),(R (R u111 (R Z2453 u79 79) 111) u127 127)⟩,Z3863⟩,⟨⟨Z762,Z5243,Z762,Z762⟩,⟨Z1652,(R (R (R Z5691 u36 36) u100 100) u124 124),Z1652,Z1652⟩,⟨(R u121 Z2949 121),Z7083,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4532 u114 114),Z141,Z141⟩,⟨Z1046,(R Z5397 u114 114),Z1046,Z1046⟩,⟨Z1959,Z6060,Z1959,Z1959⟩,Z3422⟩,⟨⟨(R u71 Z369 71),(R (R Z4839 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1212 120),(R Z5511 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z6424,Z2187,Z2187⟩,Z3642⟩,⟨⟨(R u44 Z559 44),(R (R Z4985 u78 78) u114 114),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1426,Z5609,Z1426,Z1426⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3984⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5270,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z5734,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7131 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4379 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5320,Z882,Z882⟩,⟨(R Z1788 u36 36),(R (R Z5788 u124 124) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z3209 126),(R Z7333 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z269,(R (R Z4732 u124 124) u127 127),Z269,Z269⟩,⟨Z1104,(R (R Z5430 u93 93) u127 127),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z6188,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3491⟩,⟨⟨Z450,(R Z4882 u127 127),Z450,Z450⟩,⟨(R u121 Z1271 121),(R (R Z5536 u93 93) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2258 44),(R Z6552 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3725⟩,⟨⟨Z603,(R (R Z5035 u78 78) u127 127),Z603,Z603⟩,⟨Z1558,(R (R Z5652 u124 124) u127 127),Z1558,Z1558⟩,⟨(R Z2769 u118 118),Z6950,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4421 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),Z5344,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,(R (R Z5852 u124 124) u127 127),Z1893,Z1893⟩,⟨Z3324,(R Z7502 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z319 71),Z4780,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5450 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2070 120),Z6268,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3548⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4940 u36 36) u78 78) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1341,(R (R Z5566 u93 93) u114 114),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3787⟩,⟨⟨Z663,Z5218,Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5673 u36 36) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7057,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4478 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z5367 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6004,Z1925,Z1925⟩,Z3380⟩,⟨⟨(R u7 Z341 7),(R Z4816 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5490,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6360,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3614⟩,⟨⟨(R Z540 u79 79),(R (R Z4966 u78 78) u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1385,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1385,Z1385⟩,⟨(R u111 Z2482 111),Z6764,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3875⟩,⟨⟨Z774,(R (R Z5250 u36 36) u100 100),Z774,Z774⟩,⟨Z1656,(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),Z1656,Z1656⟩,⟨(R u121 Z2953 121),Z7095,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4256⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4582 u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1053,(R (R Z5403 u114 114) u115 115),Z1053,Z1053⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,Z3428⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4843 u36 36) u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5517 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2197 44),Z6452,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3649⟩,⟨⟨Z574,(R (R (R Z4991 u36 36) u78 78) u100 100),Z574,Z574⟩,⟨(R u84 Z1434 84),(R Z5615 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6892,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3988⟩,⟨⟨Z811,Z5288,Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5742 u114 114) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4344,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5301 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u36 36),(R Z5755 u114 114),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z3032 57),Z7293,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z194,Z4636,Z194,Z194⟩,⟨(R Z1073 u93 93),(R (R Z5417 u124 124) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1976 u118 118),Z6120,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3449⟩,⟨⟨(R u65 Z415 65),Z4855,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u111 Z2233 111),Z6476,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3668⟩,⟨⟨Z583,(R (R (R Z4998 u36 36) u78 78) u100 100),Z583,Z583⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5627 u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u54 Z2722 54),Z6900,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,(R Z5327 u93 93),Z895,Z895⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5821 u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7353 u28 28),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4741 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R Z5437 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6212,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3505⟩,⟨⟨Z460,(R (R Z4892 u114 114) u124 124),Z460,Z460⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5542 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6584,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3737⟩,⟨⟨Z620,(R (R (R Z5045 u78 78) u114 114) u124 124),Z620,Z620⟩,⟨Z1566,(R (R (R Z5657 u36 36) u100 100) u114 114),Z1566,Z1566⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7037,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R (R Z4076 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4444,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R Z5351 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,Z5956,Z1903,Z1903⟩,⟨Z3341,(R Z7588 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z328 71),Z4792,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6300,Z2083,Z2083⟩,Z3569⟩,⟨⟨Z493,(R (R Z4951 u78 78) u127 127),Z493,Z493⟩,⟨Z1368,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1368,Z1368⟩,⟨(R u111 Z2428 111),Z6733,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3835⟩,⟨⟨(R u7 Z710 7),(R Z5227 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R (R Z5680 u36 36) u100 100),Z1638,Z1638⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7062,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4490 u36 36) u100 100) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5380 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1937,Z6032,Z1937,Z1937⟩,Z3388⟩,⟨⟨(R u71 Z362 71),(R (R Z4825 u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R (R Z5501 u115 115) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2151 44),Z6400,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3620⟩,⟨⟨Z547,(R (R Z4975 u78 78) u93 93),Z547,Z547⟩,⟨Z1391,Z5598,Z1391,Z1391⟩,⟨Z2495,Z6798,Z2495,Z2495⟩,Z3885⟩,⟨⟨Z782,(R (R (R Z5257 u36 36) u100 100) u127 127),Z782,Z782⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5707 u36 36) u100 100) u124 124) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2959 121),(R Z7108 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4366 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5309 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z5768 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7298,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4668 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5421 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3456⟩,⟨⟨(R u65 Z424 65),Z4864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5527 u36 36) u93 93) u100 100) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2245 44),Z6508,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3691⟩,⟨⟨(R Z594 u108 108),(R Z5008 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1544 126),Z5634,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4406 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R (R Z5334 u93 93) u114 114),Z907,Z907⟩,⟨Z1871,(R (R Z5837 u124 124) u127 127),Z1871,Z1871⟩,⟨Z3317,Z7365,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z304 7),(R Z4747 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R Z5442 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6240,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3521⟩,⟨⟨Z470,(R Z4924 u78 78),Z470,Z470⟩,⟨Z1322,(R (R Z5550 u93 93) u127 127),Z1322,Z1322⟩,⟨(R u111 Z2323 111),Z6628,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3759⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z5056 u78 78) u124 124) u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5663 u36 36) u100 100),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2836,Z7044,Z2836,Z2836⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4462 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5355 u36 36) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1914,Z5976,Z1914,Z1914⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z334,(R Z4799 u93 93),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z6316,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3575⟩,⟨⟨Z515,(R Z4955 u78 78),Z515,Z515⟩,⟨Z1373,(R (R Z5583 u93 93) u127 127),Z1373,Z1373⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u127 127),(R Z6738 u28 28),(R (R u111 (R Z2450 u79 79) 111) u127 127),(R (R u111 (R Z2450 u79 79) 111) u127 127)⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R (R Z5234 u93 93) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R (R (R Z5687 u36 36) u100 100) u114 114),Z1646,Z1646⟩,⟨(R u57 Z2941 57),Z7070,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4508 u36 36) u100 100) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5391 u114 114),Z1025,Z1025⟩,⟨Z1954,Z6048,Z1954,Z1954⟩,Z3415⟩,⟨⟨(R u71 Z366 71),Z4834,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5508 u124 124) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2183 u108 108),(R Z6412 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3637⟩,⟨⟨(R u44 Z553 44),(R Z4980 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1422 84),Z5604,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3934⟩,⟨⟨Z803,Z5264,Z803,Z803⟩,⟨(R u65 Z1692 65),(R Z5724 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5316,Z859,Z859⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5775 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z3202 126),Z7323,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4718 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1086 54),(R (R Z5426 u93 93) u115 115),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2007 71),Z6176,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3471⟩,⟨⟨(R u65 Z431 65),(R Z4870 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5532 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2252 44),(R Z6536 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3708⟩,⟨⟨(R Z598 u108 108),(R (R Z5019 u78 78) u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1555,(R (R Z5645 u115 115) u124 124),Z1555,Z1555⟩,⟨Z2761,Z6934,Z2761,Z2761⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4416 u93 93) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R Z5340 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R (R Z5842 u114 114) u127 127),Z1879,Z1879⟩,⟨Z3321,(R Z7444 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4772 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5446 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2058,(R Z6256 u28 28),Z2058,Z2058⟩,Z3545⟩,⟨⟨Z482,(R (R Z4932 u78 78) u115 115),Z482,Z482⟩,⟨Z1338,(R Z5562 u93 93),Z1338,Z1338⟩,⟨(R u111 Z2336 111),Z6656,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3775⟩,⟨⟨Z653,(R Z5208 u93 93),Z653,Z653⟩,⟨Z1606,(R (R Z5668 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2848 u56 56),Z7054,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4116 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4470 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1921,(R Z5992 u28 28),Z1921,Z1921⟩,⟨Z3373,(R Z7736 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z338 7),(R Z4813 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5486 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6348,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3595⟩,⟨⟨Z522,(R Z4962 u78 78),Z522,Z522⟩,⟨Z1378,(R (R Z5589 u36 36) u100 100),Z1378,Z1378⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,Z3864⟩,⟨⟨Z770,(R (R Z5247 u36 36) u100 100),Z770,Z770⟩,⟨Z1653,(R (R (R Z5692 u36 36) u100 100) u127 127),Z1653,Z1653⟩,⟨(R u121 Z2950 121),Z7084,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4560,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1047,(R Z5398 u115 115),Z1047,Z1047⟩,⟨Z1961,(R Z6064 u28 28),Z1961,Z1961⟩,Z3424⟩,⟨⟨(R u71 Z370 71),(R (R Z4840 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R Z5513 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2188 u108 108),Z6428,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3644⟩,⟨⟨(R u44 Z561 44),(R Z4987 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1428 84),Z5610,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6889,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3985⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z5271 u114 114),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5737 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3018,(R Z7132 u28 28),Z3018,Z3018⟩,(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4380 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z5321 u114 114),Z884,Z884⟩,⟨(R Z1789 u36 36),(R Z5796 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7334,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z270,(R (R Z4737 u78 78) u93 93),Z270,Z270⟩,⟨Z1105,(R (R Z5431 u36 36) u100 100),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6192,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498⟩,⟨⟨Z452,(R Z4883 u114 114),Z452,Z452⟩,⟨(R u121 Z1276 121),(R (R Z5537 u93 93) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2261 44),(R Z6568 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3727⟩,⟨⟨Z605,(R (R Z5036 u78 78) u114 114),Z605,Z605⟩,⟨Z1560,(R (R Z5653 u36 36) u100 100),Z1560,Z1560⟩,⟨(R Z2770 u118 118),(R Z6961 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4422 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5345,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,(R (R Z5858 u114 114) u124 124),Z1894,Z1894⟩,⟨Z3325,Z7503,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z321 71),(R Z4785 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5452 u36 36) u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6272,Z2071,Z2071⟩,Z3550⟩,⟨⟨(R Z489 u78 78),(R Z4941 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1358,(R (R Z5567 u93 93) u115 115),Z1358,Z1358⟩,⟨(R u126 Z2382 126),Z6715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3821⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5221 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5674 u36 36) u100 100) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7058 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4482 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5372 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u54 Z1927 54),Z6008,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R Z4817 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5492 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3615⟩,⟨⟨(R Z541 u79 79),(R (R (R (R Z4967 u36 36) u78 78) u93 93) u100 100),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1386,(R (R (R Z5593 u36 36) u100 100) u115 115),Z1386,Z1386⟩,⟨(R u111 Z2484 111),(R Z6769 u28 28),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3880⟩,⟨⟨Z775,(R (R Z5251 u36 36) u100 100),Z775,Z775⟩,⟨Z1657,(R (R (R (R Z5700 u36 36) u100 100) u115 115) u124 124),Z1657,Z1657⟩,⟨(R u121 Z2954 121),(R Z7097 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4584 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1056,(R Z5404 u114 114),Z1056,Z1056⟩,⟨(R Z1971 u118 118),Z6084,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3441⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4847 u36 36) u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5519 u93 93) u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u44 Z2198 44),(R Z6456 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3651⟩,⟨⟨Z575,(R (R (R Z4992 u36 36) u78 78) u100 100),Z575,Z575⟩,⟨(R u84 Z1437 84),(R Z5616 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z3992⟩,⟨⟨(R u1 Z814 1),(R Z5291 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5746 u115 115) u127 127),Z1712,Z1712⟩,⟨(R u57 Z3022 57),Z7176,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4322 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4348 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5302 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5757,Z1743,Z1743⟩,⟨(R u121 Z3060 121),Z7295,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4644 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5418 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,Z3451⟩,⟨⟨(R u65 Z418 65),(R Z4858 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u111 Z2234 111),Z6492,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3670⟩,⟨⟨Z584,(R (R (R (R Z5000 u36 36) u78 78) u100 100) u124 124),Z584,Z584⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5630 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2723 54),Z6901,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4396 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5827 u114 114) u127 127),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7355 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z296,(R Z4742 u78 78),Z296,Z296⟩,⟨Z1116,(R Z5438 u115 115),Z1116,Z1116⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6216,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3506⟩,⟨⟨Z462,(R (R Z4893 u114 114) u127 127),Z462,Z462⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5544 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6600,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3739⟩,⟨⟨Z621,(R (R (R Z5046 u78 78) u114 114) u127 127),Z621,Z621⟩,⟨Z1571,(R (R Z5659 u36 36) u100 100),Z1571,Z1571⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7038,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4455,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5352 u36 36) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1905,Z5964,Z1905,Z1905⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),(R Z4793 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5463 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6304,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3570⟩,⟨⟨Z499,(R (R Z4952 u78 78) u93 93),Z499,Z499⟩,⟨Z1369,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1369,Z1369⟩,⟨(R u111 Z2432 111),Z6735,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3837⟩,⟨⟨(R u7 Z713 7),(R (R Z5229 u93 93) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R (R (R Z5681 u36 36) u100 100) u114 114),Z1640,Z1640⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7063,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4220⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4494 u36 36) u100 100) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5381 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u54 Z1940 54),Z6036,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3390⟩,⟨⟨(R u71 Z363 71),(R (R Z4826 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5502 u115 115) u127 127),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6404,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3632⟩,⟨⟨Z548,(R (R (R Z4977 u78 78) u93 93) u124 124),Z548,Z548⟩,⟨Z1392,Z5599,Z1392,Z1392⟩,⟨Z2500,(R Z6808 u28 28),Z2500,Z2500⟩,Z3886⟩,⟨⟨Z783,Z5258,Z783,Z783⟩,⟨(R u1 Z1672 1),(R Z5711 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2960 121),Z7109,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4368 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5313 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5769 u115 115),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z3195 126),Z7308,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4686 u114 114) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5423 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6152,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3458⟩,⟨⟨(R u65 Z427 65),(R Z4866 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5528 u36 36) u93 93) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2246 44),Z6512,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3692⟩,⟨⟨(R Z595 u108 108),(R (R Z5011 u78 78) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5637 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2738,(R Z6922 u28 28),Z2738,Z2738⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4407 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u114 114),(R (R Z5335 u93 93) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1873,(R (R Z5838 u114 114) u115 115),Z1873,Z1873⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4749 u78 78) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R (R Z5443 u36 36) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2054 u56 56),Z6244,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3522⟩,⟨⟨Z476,(R (R (R Z4925 u36 36) u78 78) u100 100),Z476,Z476⟩,⟨Z1331,(R (R Z5553 u93 93) u114 114),Z1331,Z1331⟩,⟨(R u111 Z2325 111),Z6632,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3762⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z5196 u36 36) u100 100),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5664 u36 36) u100 100),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2837,Z7047,Z2837,Z2837⟩,(R (R Z4100 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4463 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R (R Z5356 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),Z4800,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5471 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6324,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3589⟩,⟨⟨Z517,(R Z4956 u78 78),Z517,Z517⟩,⟨Z1375,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1375,Z1375⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u127 127),Z6739,(R (R u111 (R Z2451 u79 79) 111) u127 127),(R (R u111 (R Z2451 u79 79) 111) u127 127)⟩,Z3860⟩,⟨⟨Z758,(R (R Z5235 u36 36) u100 100),Z758,Z758⟩,⟨Z1649,(R (R (R Z5688 u36 36) u100 100) u115 115),Z1649,Z1649⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z5395 u124 124),Z1041,Z1041⟩,⟨Z1955,Z6052,Z1955,Z1955⟩,Z3417⟩,⟨⟨(R u71 Z367 71),(R Z4837 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R (R Z5509 u36 36) u93 93) u100 100),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2185 u108 108),Z6416,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3639⟩,⟨⟨(R u44 Z555 44),(R Z4981 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1423,(R Z5606 u124 124),Z1423,Z1423⟩,⟨(R u57 Z2522 57),Z6886,(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z3974 u78 78)⟩,⟨⟨Z804,(R Z5266 u124 124),Z804,Z804⟩,⟨(R u65 Z1694 65),(R Z5731 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2964 121),(R Z7129 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5317,Z864,Z864⟩,⟨Z1765,(R (R Z5778 u114 114) u127 127),Z1765,Z1765⟩,⟨(R u126 Z3203 126),Z7324,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z247,(R Z4720 u127 127),Z247,Z247⟩,⟨Z1088,(R Z5427 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6180,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3472⟩,⟨⟨Z436,Z4872,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5533 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2254 44),(R Z6544 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3710⟩,⟨⟨Z599,(R (R Z5020 u78 78) u127 127),Z599,Z599⟩,⟨Z1556,(R Z5648 u124 124),Z1556,Z1556⟩,⟨(R Z2766 u118 118),(R Z6936 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4418 u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z5341,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R (R Z5846 u115 115) u127 127),Z1885,Z1885⟩,⟨Z3322,(R Z7445 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),Z4773,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2059 120),Z6260,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3546⟩,⟨⟨Z486,(R Z4937 u78 78),Z486,Z486⟩,⟨Z1339,(R (R Z5564 u93 93) u124 124),Z1339,Z1339⟩,⟨Z2346,Z6672,Z2346,Z2346⟩,Z3776⟩,⟨⟨Z654,(R (R Z5210 u36 36) u100 100),Z654,Z654⟩,⟨Z1614,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1614,Z1614⟩,⟨(R u120 Z2854 120),Z7055,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4473 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1923,Z5996,Z1923,Z1923⟩,Z3375⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5487 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z6352,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3596⟩,⟨⟨Z529,(R (R Z4964 u78 78) u124 124),Z529,Z529⟩,⟨Z1379,(R (R Z5590 u36 36) u100 100),Z1379,Z1379⟩,⟨(R u44 Z2472 44),Z6747,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3866⟩,⟨⟨Z771,(R (R Z5248 u36 36) u100 100),Z771,Z771⟩,⟨Z1654,(R (R (R Z5694 u36 36) u100 100) u114 114),Z1654,Z1654⟩,⟨(R u121 Z2951 121),(R Z7085 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4564,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1049,(R Z5401 u124 124),Z1049,Z1049⟩,⟨Z1963,Z6068,Z1963,Z1963⟩,Z3425⟩,⟨⟨Z386,(R (R Z4841 u36 36) u100 100),Z386,Z386⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5515 u93 93) u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,Z3645⟩,⟨⟨(R u44 Z564 44),(R (R Z4989 u78 78) u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1431 84),(R Z5611 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u54 Z2567 54),Z6890,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3986⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5279 u114 114),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u65 Z1701 65),(R Z5739 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3019 57),(R Z7136 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4384 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z5323,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1790 u36 36),(R (R Z5806 u114 114) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7335,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z289,(R Z4738 u78 78),Z289,Z289⟩,⟨Z1107,Z5432,Z1107,Z1107⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6196 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3500⟩,⟨⟨Z453,Z4885,Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5538 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6572,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3729⟩,⟨⟨Z606,(R Z5038 u78 78),Z606,Z606⟩,⟨Z1563,(R (R Z5654 u36 36) u100 100),Z1563,Z1563⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6971,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4069 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4428,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u115 115),(R Z5346 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1895,(R (R Z5859 u114 114) u127 127),Z1895,Z1895⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),Z4786,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2072 120),Z6276,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3563⟩,⟨⟨Z490,(R Z4944 u78 78),Z490,Z490⟩,⟨(R Z1363 u28 28),(R Z5568 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z6716,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3823⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5222 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5676 u36 36) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7059,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4484 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5374,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1928,Z6012,Z1928,Z1928⟩,Z3384⟩,⟨⟨(R u7 Z343 7),(R Z4818 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R (R Z5497 u114 114) u124 124),Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z6376,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3616⟩,⟨⟨(R Z544 u79 79),(R (R Z4968 u78 78) u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1388,(R (R Z5594 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u111 Z2488 111),Z6770,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3881⟩,⟨⟨Z777,(R (R (R Z5252 u36 36) u100 100) u114 114),Z777,Z777⟩,⟨Z1658,(R (R (R (R Z5701 u36 36) u100 100) u115 115) u127 127),Z1658,Z1658⟩,⟨(R u121 Z2955 121),Z7098,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4262⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4588 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1062,(R (R Z5406 u114 114) u124 124),Z1062,Z1062⟩,⟨(R Z1973 u118 118),Z6100,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4848 u36 36) u100 100) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z5520 u93 93) u127 127),Z1222,Z1222⟩,⟨(R u111 Z2226 111),Z6460,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3661⟩,⟨⟨Z577,(R (R (R Z4994 u36 36) u78 78) u100 100),Z577,Z577⟩,⟨(R Z1443 u124 124),(R Z5619 u114 114),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2634 u52 52),Z6894,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5292 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5748 u124 124),Z1729,Z1729⟩,⟨(R u57 Z3029 57),Z7180,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4324 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32848 ok32848)
