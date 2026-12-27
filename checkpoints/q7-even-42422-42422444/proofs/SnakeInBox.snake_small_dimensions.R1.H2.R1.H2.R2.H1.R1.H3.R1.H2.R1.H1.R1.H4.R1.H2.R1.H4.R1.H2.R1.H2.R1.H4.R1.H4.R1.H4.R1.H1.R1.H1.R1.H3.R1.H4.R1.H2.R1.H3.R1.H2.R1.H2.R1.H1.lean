import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s36232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 10847144912193109417990) (lf 105565330604086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 138002265882656) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 936849888703545382) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 1117021358502264890) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 1130517867491098672) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090799) (lf 972891881472720976) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 1053962168901124186) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 131956697071716) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 103364428988556) (lf 9150449846254446313516) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926222913568) (lf 1103496267042521096) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973726) (lf 972881982512627724) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211535))) (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 131953610063926) (lf 1368201) (lf 1368201)) (node (lf 14027399365) (lf 1130512369127571492) (lf 14027399365) (lf 14027399365)) (node (lf 1974501) (lf 972881984525893674) (lf 1974501) (lf 1974501))) (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 8486484164185122619456) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 134705074077790) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17248952559)) (node (node (lf 12147925125) (lf 8855256894083166552088) (lf 12147925125) (lf 12147925125)) (node (lf 12819292339) (lf 8855491115348650704982) (lf 12819292339) (lf 12819292339)) (node (lf 136903762043081) (lf 104465953783816) (lf 136903762043081) (lf 136903762043081)) (lf 2056381)) (node (node (lf 10625612834976808763408) (lf 8634058105779951190060) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033746499) (lf 1103478675124649996) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490649) (lf 7453223280784909303834) (lf 141302345490649) (lf 141302345490649)) (lf 3244321))) (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (node (lf 58827831861283) (lf 1035933474257109050) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698537163) (lf 1103492970520854566) (lf 14698537163) (lf 14698537163)) (node (lf 131407411765419) (lf 114361961480272) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433739) (lf 100064886734902) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 131954818023496) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906933904) (lf 1103490773510832196) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2007251)) (node (node (lf 48930482233365) (lf 8412679151501408124952) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288703129) (lf 8634112177562782056544) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586587) (lf 7969876220142187741192) (lf 6107586587) (lf 6107586587)) (lf 17248952513)) (node (node (lf 15235080355) (lf 864790088797077556) (lf 15235080355) (lf 15235080355)) (node (lf 13490495683) (lf 1103478675661520916) (lf 13490495683) (lf 13490495683)) (node (lf 15369789603) (lf 936839987327189024) (lf 15369789603) (lf 15369789603)) (lf 3309867))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1008923970718318650) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756332376260) (lf 1130514568553513002) (lf 129756332376260) (lf 129756332376260)) (node (lf 1957999) (lf 1071967774337515594) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 15301959780) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 128657222615126) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 1130525565549002822) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2023543)) (node (node (lf 1269787) (lf 8412535047308448284716) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 137997836353544) (lf 1581245) (lf 1581245)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (lf 3514795)) (node (node (lf 125906229436579) (lf 125356405981236) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 1130517866014703642) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808365639) (lf 882806693040783396) (lf 61029808365639) (lf 61029808365639)) (lf 3522869)))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 8633941017687197483062) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 134705073340448) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 909831589474156582) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 8633977051981774651456) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1103512762401538096) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913796782) (lf 7969885260326791331908) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013756563) (lf 1117015860944044039) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 136354877866086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 828747002958528520) (lf 66526426882121) (lf 66526426882121)) (lf 25233924214)) (node (node (lf 6375612447) (lf 8633977040986658373676) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 1103503963624030216) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 828752501322055700) (lf 1843297) (lf 1843297)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 9150548930943806783542) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 1130534359360454692) (lf 13490495625) (lf 13490495625)) (node (lf 1974473) (lf 909828291610361904) (lf 1974473) (lf 1974473))) (node (node (lf 253969) (lf 900814488306286599) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8855464081656258527296) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 134703329296452) (lf 15101206735) (lf 15101206735)) (lf 132507191877809)) (node (node (lf 12282224793) (lf 8633941001194523066392) (lf 12282224793) (lf 12282224793)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622395033) (lf 936849886690279432) (lf 123709622395033) (lf 123709622395033)) (lf 2007277)) (node (node (lf 87046201075363972919787536) (lf 9150611975841031946284) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 1103489670241091596) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 891813891624452122) (lf 123709958062288) (lf 123709958062288)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1035937872303685690) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772377291) (lf 1103500667102363686) (lf 15772377291) (lf 15772377291)) (node (lf 9224435015574619766954) (lf 909834889216999492) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695919) (lf 1080963973643681799) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 8486466154184659615816) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 1130517868833275972) (lf 5839151123) (lf 5839151123)) (lf 2023635)) (node (node (lf 1261056275853246472) (lf 8634112137980363456536) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953526425) (lf 9150621013826612281444) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066955) (lf 7969930263337716285448) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 1351717) (lf 1035926877187293236) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1130534358286712852) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 118759604551712) (lf 15772442819) (lf 15772442819)) (lf 3457325))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 1053962166686400570) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129756332327052) (lf 1130522265135022122) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856897071) (lf 999917876880851032) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456905) (lf 16107044871) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1103500669518282826) (lf 135804653084887) (lf 135804653084887)) (lf 8121147447)) (node (node (lf 10404369013426501148682) (lf 900814488306401324) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691372719) (lf 1103475376321282056) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376054863) (lf 7453178237092054122508) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 12148056197) (lf 136351522422836) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 134701180551200) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219110) (lf 909831589339938852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473719)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 8633977046484216512566) (lf 12416508069) (lf 12416508069)) (node (lf 13490512069) (lf 1103473179177041956) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 104465954062378) (lf 1892581) (lf 1892581))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 125357211287616) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 134703329247300) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 8781650096957661364312) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29138736029701) (lf 1117021359777448042) (lf 29138736029701) (lf 29138736029701)) (node (lf 1396180759362289702) (lf 8412697199984778100822) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332287234073) (lf 6272631650169745866760) (lf 53332287234073) (lf 53332287234073)) (lf 16712130745)) (node (node (lf 14966579355) (lf 125355869110316) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151800) (lf 1103463281961631756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018385) (lf 882806691967041556) (lf 53332690018385) (lf 53332690018385)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3195219) (lf 1089541) (lf 1089541)) (node (lf 1515697) (lf 9150611981338590085174) (lf 1515697) (lf 1515697)) (node (lf 14564270217) (lf 134702523793446) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 909831590145245232) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 981879282806915079) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 9150639008433912496192) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948553) (lf 138002266832970) (lf 16174948553) (lf 16174948553)) (lf 9445818464107209818288)) (node (node (lf 14429905055) (lf 117657945423896) (lf 14429905055) (lf 14429905055)) (node (lf 136901614297269) (lf 9150612001129799385178) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570648) (lf 882809989696618504) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 210014640652382)) (node (node (lf 2885984291) (lf 8855491092258906521644) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1103496267310956556) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 909831588668850202) (lf 1859683) (lf 1859683)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 129204361715875) (lf 14630469690) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027415749) (lf 1103512761730449446) (lf 14027415749) (lf 14027415749)) (node (lf 1941739) (lf 909835988728627270) (lf 1941739) (lf 1941739))) (node (node (lf 2214731789) (lf 136348770959418) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 9150566955237920948296) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1130525565414785092) (lf 14430134419) (lf 14430134419)) (lf 2056371)) (node (node (lf 14563877013) (lf 98967589650476) (lf 14563877013) (lf 14563877013)) (node (lf 9150449853405433594008) (lf 9150639029324633423974) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1126021967331868874) (lf 6124985642184786214924) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3252619)) (node (node (lf 55528357404677) (lf 8043645206227906461748) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630151028807) (lf 1130496975293464602) (lf 56630151028807) (lf 56630151028807)) (node (lf 55531981545509) (lf 936859778536783904) (lf 55531981545509) (lf 55531981545509)) (lf 3244337))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059301) (lf 1117015860944044090) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 138001058758704) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 936856487383924804) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 136354072559706) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577667287) (lf 1103500669920936016) (lf 16577667287) (lf 16577667287)) (lf 7986798679)) (node (node (lf 981871590588432522) (lf 1053936877918699564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550622) (lf 134702523547656) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195727) (lf 828753600296828940) (lf 123710025195727) (lf 123710025195727)) (lf 3326217)) (node (node (lf 125905692565637) (lf 8855419039062914973748) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575865450695) (lf 138000520839200) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15504007335) (lf 7674755351953225105444) (lf 15504007335) (lf 15504007335)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 123157516910646) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614601) (lf 134702523777060) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040039) (lf 936849888971980842) (lf 2040039) (lf 2040039))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 138002266783818) (lf 62127843434569) (lf 62127843434569)) (lf 202317723713584)) (node (node (lf 12147925139) (lf 8633850929201975492632) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 8855446079352376918102) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438467608) (lf 7453232278088559411208) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2056427)) (node (node (lf 35736342749209) (lf 136350985551916) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 1130493675819008012) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 972878684514615316) (lf 6510288929) (lf 6510288929)) (lf 3293467))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 1103489671985922086) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630361895557480490) (lf 8781623053369664536624) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 123158724870216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16174948497) (lf 138003206357080) (lf 16174948497) (lf 16174948497)) (lf 679987)) (node (node (lf 117659959279768) (lf 128653061865496) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416639129) (lf 9150639022727563657306) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 972881982244192264) (lf 1794139) (lf 1794139)) (lf 17249018097)) (node (node (lf 12013838499) (lf 7379517383576880857140) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 8781559990880253329434) (lf 7181492323) (lf 7181492323)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 15704342586) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513093) (lf 138001058709546) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 1071965575314260038) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 1008916274136809479) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 119861129461846) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 1130514570432561222) (lf 1761367) (lf 1761367)) (lf 9224480056518695862450)) (node (node (lf 119307280490633) (lf 7379517379178834346028) (lf 119307280490633) (lf 119307280490633)) (node (lf 172627285327898) (lf 1103463281693196296) (lf 172627285327898) (lf 172627285327898)) (node (lf 9224371956382669815962) (lf 855765302456254476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 11611185315) (lf 8486403092794760036404) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 138001461231642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 828753601907441700) (lf 15369789637) (lf 15369789637)) (lf 3375413))) (node (node (node (lf 13490069641) (lf 3359091) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 1053968763756265530) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1103490772168654896) (lf 7449731147) (lf 7449731147)) (node (lf 7449927727) (lf 972886383914582086) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 1008926172627337306) (lf 5570256915) (lf 5570256915)) (node (lf 169328347856916) (lf 131956428636256) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038151) (lf 1103503968992739416) (lf 14967038151) (lf 14967038151)) (lf 16712130775)) (node (node (lf 12684796045) (lf 105564659515436) (lf 12684796045) (lf 12684796045)) (node (lf 1581121) (lf 1103489669972656136) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 909828289194442764) (lf 122610245099727) (lf 122610245099727)) (lf 3260685)) (node (node (lf 56628540137507) (lf 9150639001836842729524) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 134703328296992) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 104465954029606) (lf 16577781959) (lf 16577781959)) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 7896071254737473241142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 134704133701664) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 972878685722574886) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 1117024657037197370) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 1103500667773452336) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 999917877283504216) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269907) (lf 1026943867054456839) (lf 1269907) (lf 1269907)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 6272523563778688778248) (lf 53332287348809) (lf 53332287348809)) (lf 1117028512710705334)) (node (node (lf 12617678988) (lf 109962706092076) (lf 12617678988) (lf 12617678988)) (node (lf 106115691421873) (lf 1130517864806744072) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 7969885229540465754124) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 136351656640566) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 1130514568150859812) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 1071961176328224810) (lf 2040037) (lf 2040037))) (node (node (lf 11610988677) (lf 1026904287253135384) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 8634058116775067467840) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 138003608961118) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16175194321)) (node (node (lf 810731505810817156) (lf 10201022488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388647) (lf 8412724223781565628506) (lf 12282388647) (lf 12282388647)) (node (lf 119311441666201) (lf 882806691161735176) (lf 119311441666201) (lf 119311441666201)) (lf 2105589)) (node (node (lf 10625756950164884619280) (lf 8855419034664868462636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5570617411) (lf 1130500272888872972) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490641) (lf 828753601236353050) (lf 141302345490641) (lf 141302345490641)) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3195229) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1116998268757737530) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772278987) (lf 1130514568285077542) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234498250) (lf 118760007991384) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695883) (lf 12214255623) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 136352864600136) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 1103492972534120516) (lf 1728595) (lf 1728595)) (lf 2007219)) (node (node (lf 48929945329673) (lf 8634040080386325397528) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184565) (lf 8855473106447699329120) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107521051) (lf 7674737322161552801800) (lf 6107521051) (lf 6107521051)) (lf 17248821441)) (node (node (lf 12013887651) (lf 900818886352912436) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 1130500273425743892) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 108863999754272) (lf 15772475619) (lf 15772475619)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1008926169741606970) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766885004) (lf 1103496269324222506) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856929895) (lf 972891881070067792) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 15435874311) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 131955757547606) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1130534361642156102) (lf 119311441748167) (lf 119311441748167)) (lf 991351)) (node (node (lf 50031738740763) (lf 8486322023603420708908) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 1103472077786349576) (lf 12685058221) (lf 12685058221)) (node (lf 6510338139) (lf 7969660049559096819724) (lf 6510338139) (lf 6510338139)) (lf 3547567)) (node (node (lf 12148121765) (lf 126455917625396) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497987) (lf 1130522264061280282) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808365607) (lf 909828290805055524) (lf 61029808365607) (lf 61029808365607)) (lf 3359031)))) (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 9150449851752004452406) (lf 15503646887) (lf 15503646887)) (node (lf 12101460473106039078920) (lf 138003608223776) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805189808295) (lf 972881984257458214) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1130534360165761072) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 7969930296323065118788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 1053968763756265479) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 131957099724906) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 101164196823048) (lf 48934106505241) (lf 48934106505241)) (lf 206716307161176)) (node (node (lf 6375596059) (lf 117659287601196) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 1130525561388253192) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338137) (lf 828753600833699860) (lf 6510338137) (lf 6510338137)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 1515685) (lf 9150566945342316298294) (lf 1515685) (lf 1515685)) (node (lf 14564335817) (lf 1130496976098770982) (lf 14564335817) (lf 14564335817)) (node (lf 2040009) (lf 936849889374634032) (lf 2040009) (lf 2040009))) (node (node (lf 385041) (lf 900814492802809900) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 9150611986836148224064) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948559) (lf 138001864179780) (lf 16174948559) (lf 16174948559)) (lf 16175177937)) (node (node (lf 14429708441) (lf 109961363914776) (lf 14429708441) (lf 14429708441)) (node (lf 106115288719541) (lf 8486529214475047567450) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930329) (lf 972878683709308936) (lf 136904298930329) (lf 136904298930329)) (lf 2007229)) (node (node (lf 10625756967207516176400) (lf 8634112148975479734316) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15235326147) (lf 1103490769752735756) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668568) (lf 909828290133966874) (lf 140752589668568) (lf 140752589668568)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 1053952271081603130) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314800843) (lf 1130522264866586662) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444022773874507946) (lf 936856486981271620) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 927837191354318986) (lf 1080963973643681803) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953460909) (lf 8634040106774604464200) (lf 12953460909) (lf 12953460909)) (node (lf 12470404365078690807826) (lf 1103500669115629636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2023603)) (node (node (lf 1261056276323049480) (lf 8855491081263790243864) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 16711688377) (lf 9150639028225121796196) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (lf 3195139)) (node (node (lf 55528357404707) (lf 1116991671687921716) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 137999044313114) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772442787) (lf 130854232637472) (lf 15772442787) (lf 15772442787)) (lf 3522861))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351104630041640972) (lf 1080983764853276730) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 1130525563669954602) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1071975470918910040) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 16107044875) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 14967054551) (lf 1130522267282505802) (lf 14967054551) (lf 14967054551)) (lf 974951)) (node (node (lf 10671579283) (lf 11543199788) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 1130496974085505032) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376054815) (lf 101164465258508) (lf 6376054815) (lf 6376054815)) (lf 3227913)) (node (node (lf 15369412773) (lf 8486466143189543338036) (lf 15369412773) (lf 15369412773)) (node (lf 963883583378350274) (lf 134701314785312) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13208400238163494748198) (lf 972881984123240484) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 8855337975369133785142) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712081639) (lf 882806693443436586) (lf 16712081639) (lf 16712081639))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 134703463465030) (lf 16040845519) (lf 16040845519)) (lf 1974385)) (node (node (lf 1243006692703223812) (lf 1117024658312331376) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 170432221601842) (lf 8855419057754612645974) (lf 170432221601842) (lf 170432221601842)) (node (lf 66526963769369) (lf 6493992579054663139336) (lf 66526963769369) (lf 66526963769369)) (lf 17249018073)) (node (node (lf 1564831) (lf 126455380754476) (lf 1564831) (lf 1564831)) (node (lf 1153027620231151792) (lf 1130484879725854732) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332690018337) (lf 891813891221798932) (lf 53332690018337) (lf 53332690018337)) (lf 3195163))) (node (node (node (lf 872488965) (lf 3277139) (lf 872488965) (lf 872488965)) (node (lf 1450121) (lf 8855473083357955145782) (lf 1450121) (lf 1450121)) (node (lf 7969930299079227113608) (lf 138001058676774) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1630363545429098570) (lf 972881984928546864) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 1035922481624170540) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 9150666030031676768320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027399313) (lf 134704134602832) (lf 14027399313) (lf 14027399313)) (lf 974947)) (node (node (lf 100066162573458) (lf 123155503644696) (lf 100066162573458) (lf 100066162573458)) (node (lf 12953526455) (lf 8634112174264247173210) (lf 12953526455) (lf 12953526455)) (node (lf 1117012018962432152) (lf 891817188951375880) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 25636552814)) (node (node (lf 2886000675) (lf 9150638997438796218412) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1130517865075179532) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7969885237237047148570) (lf 6913040483) (lf 6913040483)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 15033172026) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027415693) (lf 1130534359494672422) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 936857586492899398) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473613) (lf 12886040640) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8634112164368642523208) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1103512763743715396) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 12416393353) (lf 8043591158634331406380) (lf 12416393353) (lf 12416393353)) (node (lf 32439015923739) (lf 9150666050922397696102) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868826) (lf 6272559594774731063308) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260675)) (node (node (lf 55528894275589) (lf 8265006135112823734324) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 1130500273828397082) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542276) (lf 972888576092618784) (lf 195719848542276) (lf 195719848542276)) (lf 3260721))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 95119232770189) (lf 1053967664244621370) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 134702926528560) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 972885284402954308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1103503968455868496) (lf 122609976631495) (lf 122609976631495)) (lf 7986798647)) (node (node (lf 10403094669) (lf 1080958476085575724) (lf 10403094669) (lf 10403094669)) (node (lf 105565935485086) (lf 138001058430984) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 828755799320117260) (lf 123710025195679) (lf 123710025195679)) (lf 3178765)) (node (node (lf 125906229436549) (lf 8412724202890844700724) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575865442498) (lf 16443179040) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577847527) (lf 828755801064947750) (lf 16577847527) (lf 16577847527)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 1450151) (lf 125356540198966) (lf 1450151) (lf 1450151)) (node (lf 14564270279) (lf 138001461313572) (lf 14564270279) (lf 14564270279)) (node (lf 1892553) (lf 972878685991010346) (lf 1892553) (lf 1892553))) (node (node (lf 1187981) (lf 3408255) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 8486466149786613104704) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 134704134553680) (lf 62128917192783) (lf 62128917192783)) (lf 1657386792661942320)) (node (node (lf 10268876933) (lf 98966247473176) (lf 10268876933) (lf 10268876933)) (node (lf 12819308727) (lf 9150593984532266614870) (lf 12819308727) (lf 12819308727)) (node (lf 123709622509769) (lf 6494019600652427411464) (lf 123709622509769) (lf 123709622509769)) (lf 2056411)) (node (node (lf 53330676293663) (lf 8634040091381441675308) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 1103473177566429196) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 1071957876316946452) (lf 6510223393) (lf 6510223393)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 900825483422728250) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519692063694858) (lf 1130511269750145062) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407546245347) (lf 107764891713604) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433745) (lf 98965375107124) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 125357748158536) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353737) (lf 138003609010270) (lf 132506252353737) (lf 132506252353737)) (lf 1666396739890462770)) (node (node (lf 117659959279762) (lf 131951596797976) (lf 117659959279762) (lf 117659959279762)) (node (lf 16711622839) (lf 9150666044325327929434) (lf 16711622839) (lf 16711622839)) (node (lf 6376087627) (lf 1071961174046523400) (lf 6376087627) (lf 6376087627)) (lf 17249018081)) (node (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 1103472078591655956) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024035) (lf 909817289648668704) (lf 6913024035) (lf 6913024035)) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053937981793255562) (lf 16107044922) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027366541) (lf 138001461362730) (lf 14027366541) (lf 14027366541)) (node (lf 1941733) (lf 936859785516154954) (lf 1941733) (lf 1941733))) (node (node (lf 5435957257) (lf 1026930675532202056) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 123159664394326) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 1103496271203270726) (lf 52232775721031) (lf 52232775721031)) (lf 2040053)) (node (node (lf 119309428007061) (lf 100067101294636) (lf 119309428007061) (lf 119309428007061)) (node (lf 1414162721943142426) (lf 1103466580228128776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 7231790286609372577804) (lf 794715) (lf 794715)) (lf 3350935)) (node (node (lf 12148056227) (lf 117659824472116) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 1130511268944838682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 828755800930730020) (lf 15369543845) (lf 15369543845)) (lf 3391797))) (node (node (node (lf 13490135177) (lf 3391859) (lf 13490135177) (lf 13490135177)) (node (lf 6936768500368374268044) (lf 1080990361923141690) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1130512369932877872) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 936859785918808138) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220755) (lf 1026940571136852058) (lf 1220755) (lf 1220755)) (node (lf 1387137825643986964) (lf 136354475212896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 1103512765085892696) (lf 16577716439) (lf 16577716439)) (lf 16712130743)) (node (node (lf 10335977612) (lf 7896071249239915102252) (lf 10335977612) (lf 10335977612)) (node (lf 21475369008) (lf 1103490769484300296) (lf 21475369008) (lf 21475369008)) (node (lf 122610245099679) (lf 936849886958714892) (lf 122610245099679) (lf 122610245099679)) (lf 3293453)) (node (node (lf 56628540203047) (lf 12214288438) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 134703462531104) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 882806693175001126) (lf 16577781927) (lf 16577781927)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 8265006136212335362102) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 138002668584992) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 999900283486847014) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 109964048269376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 1130522265537675312) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 1071975471321563224) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1466515) (lf 1035951068926492768) (lf 1466515) (lf 1466515)) (node (lf 9002857885867424759972) (lf 128658296356966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 6493884492663606050824) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 1302559) (lf 7896107278036934131756) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1103500665089097736) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 8191327223218675843084) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 8486466144289054965814) (lf 11879620745) (lf 11879620745)) (node (lf 14564270277) (lf 1103496268921569316) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 8191327239711350259754) (lf 1876169) (lf 1876169))) (node (node (lf 1417357) (lf 1053925885017407512) (lf 1417357) (lf 1417357)) (node (lf 16040452263) (lf 8486511185782886891584) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 134706147819630) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16175194289)) (node (node (lf 12282175635) (lf 963853888912834584) (lf 12282175635) (lf 12282175635)) (node (lf 12819292327) (lf 8634085152666482901082) (lf 12819292327) (lf 12819292327)) (node (lf 136903762043033) (lf 891813890416492552) (lf 136903762043033) (lf 136903762043033)) (lf 2105581)) (node (node (lf 10625756967207516225560) (lf 8412724198492798189612) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13356277955) (lf 134702523580428) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 7453232287984164061210) (lf 141302345441489) (lf 141302345441489)) (lf 3326241))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 13422362682) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698504387) (lf 1103496269055787046) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023324234498218) (lf 130854635896942) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1433759) (lf 12214255627) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8265105225299742343240) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1130514570298343492) (lf 6107619411) (lf 6107619411)) (lf 2056439)) (node (node (lf 48930482233353) (lf 8634085116382599184408) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 8855491120846208843872) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 7969885227341442498568) (lf 52232909905947) (lf 52232909905947)) (lf 1157561459784024256)) (node (node (lf 15235113123) (lf 12080070708) (lf 15235113123) (lf 15235113123)) (node (lf 15369576645) (lf 134702523645972) (lf 15369576645) (lf 15369576645)) (node (lf 15504007363) (lf 111063023042592) (lf 15504007363) (lf 15504007363)) (lf 3375405))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1026940568519524410) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376204) (lf 1130517867088445482) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584211051) (lf 999913478834339920) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 14564384979) (lf 1103496271471706186) (lf 14564384979) (lf 14564384979)) (lf 8121147495)) (node (node (lf 50031738707987) (lf 8633895976193365557292) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548469) (lf 1103473177297993736) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 8191020978444014092300) (lf 6510338135) (lf 6510338135)) (lf 3383707)) (node (node (lf 11611185285) (lf 128654940913716) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520195) (lf 1130525562596212762) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 936849888569327652) (lf 61029808136231) (lf 61029808136231)) (lf 3408183)))) (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 109963377180726) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 134706147213344) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 1071961176059789350) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 16443228344) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913600174) (lf 7969930297422576746566) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1220629) (lf 1080992560946429959) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 136355146301546) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 909801896485847048) (lf 66526426882073) (lf 66526426882073)) (lf 25233924184)) (node (node (lf 1302683) (lf 119858310889516) (lf 1302683) (lf 1302683)) (node (lf 869299194305118384) (lf 1103512759717183496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338129) (lf 7453232284685629177876) (lf 6510338129) (lf 6510338129)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 1351817) (lf 9150593966940080570422) (lf 1351817) (lf 1351817)) (node (lf 119311039013001) (lf 1103478676869480486) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664420122824) (lf 972878686393663536) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 647185) (lf 11543085063) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 8634112159970596012096) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 134703463514182) (lf 123709085573321) (lf 123709085573321)) (lf 17248952529)) (node (node (lf 14429905049) (lf 7896107267041817853976) (lf 14429905049) (lf 14429905049)) (node (lf 12416639157) (lf 8634103167064992415834) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454570696) (lf 999900281473581064) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1941693)) (node (node (lf 1335331) (lf 8855473077860397006892) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1130512367516958732) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668560) (lf 936849887898239002) (lf 140752589668560) (lf 140752589668560)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 1117002666804314170) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 1103503965637296166) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177963) (lf 972885284000301124) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 475147) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 8855401035659521736776) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1130522266879852612) (lf 14698602707) (lf 14698602707)) (lf 2056419)) (node (node (lf 10268876937) (lf 810742494819418156) (lf 10268876937) (lf 10268876937)) (node (lf 136902151184537) (lf 9150666049822886068324) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 666609712812425228) (lf 122610245001371) (lf 122610245001371)) (lf 3219847)) (node (node (lf 55528894275619) (lf 7379562419573154644020) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1130493676758532122) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 111063425695776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178801))) (node (node (node (lf 9740205143287027277830) (lf 3375473) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 1026943867054456890) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1130534359763107882) (lf 5436465227) (lf 5436465227)) (node (lf 7584210991) (lf 891820491110137924) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 16107266160) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 128657491050586) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 1130525565817438282) (lf 135804250415303) (lf 135804250415303)) (lf 974935)) (node (node (lf 14698143899) (lf 981879282807029804) (lf 14698143899) (lf 14698143899)) (node (lf 864796144030826654) (lf 1103478674856214536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 909804095509102604) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260681)) (node (node (lf 15369281669) (lf 8412697181293080428596) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177416278210) (lf 137999849668640) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16040911075) (lf 1071961175925571620) (lf 16040911075) (lf 16040911075)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 1368229) (lf 117659958689846) (lf 1368229) (lf 1368229)) (node (lf 119311039013063) (lf 1103478676735262756) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175128777) (lf 891813892698193962) (lf 16175128777) (lf 16175128777))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 128655746220096) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 138001998348358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856716849)) (node (node (lf 10268876947) (lf 94568200896536) (lf 10268876947) (lf 10268876947)) (node (lf 1396180759362289702) (lf 9150566962934502342742) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526426767385) (lf 828752500516749320) (lf 66526426767385) (lf 66526426767385)) (lf 16711884985)) (node (node (lf 1826975) (lf 128654404042796) (lf 1826975) (lf 1826975)) (node (lf 1153027620231119024) (lf 137998104789004) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332689952801) (lf 909828289731313684) (lf 53332689952801) (lf 53332689952801)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 1515657) (lf 9150620988537844842550) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 134702926446630) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 1071961176730878000) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 1053936880133685292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678124) (lf 117661166649416) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16175079633) (lf 138002669486160) (lf 16175079633) (lf 16175079633)) (lf 974899)) (node (node (lf 117658348617874) (lf 125354526933016) (lf 117658348617874) (lf 117658348617874)) (node (lf 106115288719513) (lf 8855473103149164445786) (lf 106115288719513) (lf 106115288719513)) (node (lf 9150593986187843141784) (lf 909831587460890632) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 25636552798)) (node (node (lf 6644097059) (lf 9150666019036560490540) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1103500665357533196) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 7674755346455666966554) (lf 7181475939) (lf 7181475939)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 15301640250) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 1130500274902138922) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 972886383511928902) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 963880277192015879) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 8855473093253559795784) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1130534361507938372) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 14563877001) (lf 8486313016404165951532) (lf 14563877001) (lf 14563877001)) (node (lf 172627285393450) (lf 9150666053121420951658) (lf 172627285393450) (lf 172627285393450)) (node (lf 1126021967331803290) (lf 6493920523659648335884) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3285391)) (node (node (lf 10773132750418740527108) (lf 109963242962996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 134702523695130) (lf 56630687948871) (lf 56630687948871)) (node (lf 195719848542244) (lf 999910174259494944) (lf 195719848542244) (lf 195719848542244)) (lf 3309873))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 103915460059277) (lf 1080989262411497530) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 138001461411888) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 909835989131280454) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 1026938372113596502) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038163) (lf 1130525566220091472) (lf 14967038163) (lf 14967038163)) (lf 7986667575)) (node (node (lf 12684845205) (lf 1116987273641410604) (lf 12684845205) (lf 12684845205)) (node (lf 864796144030826654) (lf 134702926200840) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 828759097855049740) (lf 123710025162959) (lf 123710025162959)) (lf 3195149)) (node (node (lf 8412526040113556504708) (lf 8855464075059188760628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 16845832224) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 828759099599880230) (lf 16040911047) (lf 16040911047)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 126456051843126) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125705) (lf 1103489671851704356) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712081637) (lf 1071957877793341482) (lf 16712081637) (lf 16712081637))) (node (node (lf 11611021453) (lf 3441023) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 8855401031261475225664) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 138002669437008) (lf 62128917192777) (lf 62128917192777)) (lf 202317723467824)) (node (node (lf 12147957909) (lf 100065759117336) (lf 12147957909) (lf 12147957909)) (node (lf 12416639143) (lf 8634103164865969160278) (lf 12416639143) (lf 12416639143)) (node (lf 136904298930391) (lf 828759097586614280) (lf 136904298930391) (lf 136904298930391)) (lf 2105595)) (node (node (lf 35736342700049) (lf 8412697176895033917484) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 1130494775330652172) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 909831588266197012) (lf 53332287299617) (lf 53332287299617)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3227993) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488291) (lf 12885426234) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291233317385788735498) (lf 1103490771497566246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 108864403341382) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 900818886352863239) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333661712) (lf 126457259802696) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085524113) (lf 134706147868782) (lf 123709085524113) (lf 123709085524113)) (lf 2023669)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 8634103170363527299168) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087579) (lf 7305793433487435923464) (lf 6376087579) (lf 6376087579)) (lf 17249018049)) (node (node (lf 11476983971) (lf 8486322028001467220020) (lf 11476983971) (lf 11476983971)) (node (lf 1459205866317692932) (lf 1103473178103300116) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15772459235) (lf 101166210138144) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 16643981370) (lf 1417261) (lf 1417261)) (node (lf 15906513037) (lf 1130511270018580522) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 972888582535184458) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 1053952273296474184) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007269)) (node (node (lf 119309428007049) (lf 7896026213243641315372) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559221) (lf 1130488177992351752) (lf 12953559221) (lf 12953559221)) (node (lf 23354671194) (lf 7305577262904345001996) (lf 23354671194) (lf 23354671194)) (lf 3449251)) (node (node (lf 15369281699) (lf 119858847760436) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 1130512368456482842) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 828759099465662500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565))) (node (node (node (lf 900803498022609028) (lf 3424627) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488486564) (lf 1117019159478976570) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1130514568956166192) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 972888582937837642) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 1035947770391609434) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 126459138850916) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577650887) (lf 1130534363252768862) (lf 16577650887) (lf 16577650887)) (lf 16577781975)) (node (node (lf 12617728148) (lf 8043645201829859950636) (lf 12617728148) (lf 12617728148)) (node (lf 21475368992) (lf 1103492968507588616) (lf 21475368992) (lf 21475368992)) (node (lf 1008928926708973774) (lf 972878683977744396) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326221)) (node (node (lf 10846928735012479320070) (lf 1026920777309962294) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 138001997414432) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 891813892429758502) (lf 15503777959) (lf 15503777959)) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8486367065097252634678) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 134704670638112) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 1071957877524906022) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 7896107289032050409536) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 1130525564072607792) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317913796814) (lf 7674737355146901635140) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1728659) (lf 1080987063388209159) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759956) (lf 131956831289446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 828743704423596040) (lf 53332287348761) (lf 53332287348761)) (lf 206716307161176)) (node (node (lf 2214846491) (lf 8486403088396713525292) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1130522262853320712) (lf 141300197744817) (lf 141300197744817)) (node (lf 1004422578034032798) (lf 909808493555613716) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 1450149) (lf 8855401025763917086774) (lf 1450149) (lf 1450149)) (node (lf 119310502109321) (lf 1103500666968145956) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040049) (lf 104465954111536) (lf 2040049) (lf 2040049))) (node (node (lf 139271) (lf 810742500255236140) (lf 139271) (lf 139271)) (node (lf 16040583343) (lf 8634085138372831739968) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 138004682702958) (lf 14027448521) (lf 14027448521)) (lf 141303419363537)) (node (node (lf 14429659283) (lf 105563317338136) (lf 14429659283) (lf 14429659283)) (node (lf 16577454263) (lf 8855446081551400173658) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930377) (lf 909828288926007304) (lf 136904298930377) (lf 136904298930377)) (lf 2105533)) (node (node (lf 10625756967207516225552) (lf 9150593961442522431532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 138001461116940) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 882806692369694746) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 963880277192015930) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15772246211) (lf 1130517866820010022) (lf 15772246211) (lf 15772246211)) (node (lf 9224444023324234301610) (lf 891820490707484740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695903) (lf 12214951990) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 8412679177889687191624) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 1103496271069052996) (lf 5839151171) (lf 5839151171)) (lf 2023651)) (node (node (lf 1261056276323049492) (lf 8634103130781108699160) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 16711622837) (lf 9150639026026098540640) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 7674755336560062316552) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 8338730055520019054755) (lf 981883680853540916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495621) (lf 138001058529300) (lf 13490495621) (lf 13490495621)) (node (lf 15504007331) (lf 114361557975072) (lf 15504007331) (lf 15504007331)) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 1035947767908483130) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129755929673868) (lf 1103500667370799146) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211047) (lf 1071971072872398928) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 15436177510) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 123159932829786) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1130517869235929162) (lf 122610110881991) (lf 122610110881991)) (lf 8121147479)) (node (node (lf 10404368998033136959498) (lf 9150404810258172526636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548461) (lf 1130494775062216712) (lf 1548461) (lf 1548461)) (node (lf 6376087639) (lf 8781316788803793485836) (lf 6376087639) (lf 6376087639)) (lf 3178761)) (node (node (lf 15369347237) (lf 131953475846196) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 1130534358689366042) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 972878685588357156) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 8486403093894271664182) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 138004682096672) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504023753) (lf 828759099868315690) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 123158187999296) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 16845881528) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317645164718) (lf 8191327257303536304202) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029715) (lf 1080992562758418538) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 936823494652723208) (lf 66526963769417) (lf 66526963769417)) (lf 16712130777)) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 1130534357481406472) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338081) (lf 828759098391920660) (lf 6510338081) (lf 6510338081)) (lf 3277077))) (node (node (node (lf 873787397950750852) (lf 3162451) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12416589961) (lf 8855464076158700388406) (lf 12416589961) (lf 12416589961)) (node (lf 14027399305) (lf 1130500274633703462) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 891817191635730480) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 11543085067) (lf 385055) (lf 385055)) (node (lf 62125695672337) (lf 9150620994035402981440) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 138001998397510) (lf 15101206729) (lf 15101206729)) (lf 16174948529)) (node (node (lf 14429905043) (lf 8265042148516679974936) (lf 14429905043) (lf 14429905043)) (node (lf 101717107974297) (lf 8855464095949909688410) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1071957875511640072) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153058959936815292)) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1130514566540247052) (lf 14161600707) (lf 14161600707)) (node (lf 140752589619408) (lf 972878684917268506) (lf 140752589619408) (lf 140752589619408)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 14362001466) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 1130525563401519142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726117) (lf 999906881764573252) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 131950724382778) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 9150548940839411433544) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 1103503967650562116) (lf 14430134467) (lf 14430134467)) (lf 2056403)) (node (node (lf 12416393365) (lf 7379508371979579588652) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 8855491124144743727206) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 6051198665889813790732) (lf 120410684874907) (lf 120410684874907)) (lf 3227907)) (node (node (lf 55528894341157) (lf 105565196386356) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 1130494776270176282) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 909835981346619424) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 1053965465221333050) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 134702523875376) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 909834889619652676) (lf 7449960551) (lf 7449960551))) (node (node (lf 936845489248239752) (lf 16643981319) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 131956025983066) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 1130534361910591562) (lf 14564384967) (lf 14564384967)) (lf 974903)) (node (node (lf 14698111123) (lf 1035922479140782124) (lf 14698111123) (lf 14698111123)) (node (lf 105565935550638) (lf 1130500272620437512) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195735) (lf 828752500785184780) (lf 123710025195735) (lf 123710025195735)) (lf 3293449)) (node (node (lf 125906229502117) (lf 8486484157588052852788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 138000118136864) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15504007367) (lf 7453376408669798318116) (lf 15504007367) (lf 15504007367)) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 119858981978166) (lf 12416589991) (lf 12416589991)) (node (lf 14027399367) (lf 1130500274499485732) (lf 14027399367) (lf 14027399367)) (node (lf 1974503) (lf 909828291207708714) (lf 1974503) (lf 1974503))) (node (node (lf 1206988890464952330) (lf 3359103) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 134703731900490) (lf 1712209) (lf 1712209)) (lf 202317723713616)) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639155) (lf 8412724221582542372950) (lf 12416639155) (lf 12416639155)) (node (lf 12691900407449987498056) (lf 828753600028393480) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 9445854497302812229816)) (node (node (lf 14966841503) (lf 131952938975276) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620096901296) (lf 1103472078054785036) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510288977) (lf 936849887495585812) (lf 6510288977) (lf 6510288977)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 9150639002936354357302) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500754599946) (lf 138001461329958) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545428901930) (lf 8191327243009885143088) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 1080958477897957420) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 119860189937736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206673) (lf 134704671473752) (lf 15101206673) (lf 15101206673)) (lf 811059)) (node (node (lf 117659959230610) (lf 126454038577176) (lf 117659959230610) (lf 117659959230610)) (node (lf 136902151184567) (lf 8855491117547673960538) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454455960) (lf 936853185225162760) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 25636487262)) (node (node (lf 11476967587) (lf 7084369478396991160372) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1130525561656688652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 8191264180520473935898) (lf 6778806339) (lf 6778806339)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 15435874362) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906463885) (lf 134702523826218) (lf 15906463885) (lf 15906463885)) (node (lf 1974509) (lf 999907981276201030) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 963880277192015883) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 8855491107652069310536) (lf 16174817457) (lf 16174817457)) (node (lf 981902380672499858) (lf 1103492972668338246) (lf 981902380672499858) (lf 981902380672499858)) (lf 1728691)) (node (node (lf 14564139161) (lf 9150395803058917769260) (lf 14564139161) (lf 14564139161)) (node (lf 172627285393434) (lf 1103458883646619656) (lf 172627285393434) (lf 172627285393434)) (node (lf 1126020317460381850) (lf 828743704692031500) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443)) (node (node (lf 10773348923200854310916) (lf 7896107282434980642868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 138001058578458) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848296484) (lf 1071967769371164704) (lf 195719848296484) (lf 195719848296484)) (lf 3326257))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 1117018059967332410) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1103489672657010736) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 936857586895552582) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 1035945571368353878) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856932) (lf 128657893703776) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134471) (lf 1130534362313244752) (lf 14430134471) (lf 14430134471)) (lf 16712130791)) (node (node (lf 12684845197) (lf 7379562415175108132908) (lf 12684845197) (lf 12684845197)) (node (lf 105015575691422) (lf 138001461084168) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162911) (lf 104465953816588) (lf 123710025162911) (lf 123710025162911)) (lf 3244301)) (node (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 16845881376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 855780697364103206) (lf 16040911015) (lf 16040911015)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 128655075131446) (lf 1515687) (lf 1515687)) (node (lf 13490512009) (lf 1103490771363348516) (lf 13490512009) (lf 13490512009)) (node (lf 16175112393) (lf 909831589742592042) (lf 16175112393) (lf 16175112393))) (node (node (lf 11610988677) (lf 3473791) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 8412697187890150195264) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 134704671424600) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16175194349)) (node (node (lf 99516071190661) (lf 7896026202248525037592) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577405111) (lf 9150621006130030886998) (lf 16577405111) (lf 16577405111)) (node (lf 123709622509721) (lf 855780695350837256) (lf 123709622509721) (lf 123709622509721)) (lf 2056429)) (node (node (lf 53330676293657) (lf 8486484153190006341676) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570601027) (lf 1130496974353940492) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179345) (lf 972881983049498644) (lf 123710025179345) (lf 123710025179345)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 981890277923356730) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198019) (lf 1130512369261789222) (lf 13893198019) (lf 13893198019)) (node (lf 131407411962027) (lf 111063426596938) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302667) (lf 12080021515) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 128656283091016) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 138004682752110) (lf 132506252353681) (lf 132506252353681)) (lf 2007267)) (node (node (lf 18143619751945) (lf 8265105198911463276568) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 9150612004428334268512) (lf 12953526453) (lf 12953526453)) (node (lf 6107586635) (lf 7674728314962298044424) (lf 6107586635) (lf 6107586635)) (lf 17248952545)) (node (node (lf 12013854883) (lf 9150404814656219037748) (lf 12013854883) (lf 12013854883)) (node (lf 1459221259480481796) (lf 1130494775867523092) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15369789635) (lf 909818389160312864) (lf 15369789635) (lf 15369789635)) (lf 3244331))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 981902372551442490) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906414733) (lf 1130512369530224682) (lf 15906414733) (lf 15906414733)) (node (lf 1941677) (lf 999910180299456586) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 15301640203) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 1103500669249847366) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2007221)) (node (node (lf 972878684850651272) (lf 8043600165833586163756) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 134699301470216) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 125905692565667) (lf 123157382692916) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1130514567479771162) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 104465954013220) (lf 1892455) (lf 1892455)) (lf 3473717))) (node (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 1080992560946430010) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 1103496269726875696) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 999910180702109770) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1053962166686400519) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 128658162139236) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 5460866824533992112136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781943)) (node (node (lf 12617728140) (lf 8486367059599694495788) (lf 12617728140) (lf 12617728140)) (node (lf 175926222913568) (lf 1130514566271811592) (lf 175926222913568) (lf 175926222913568)) (node (lf 8265145767599913156766) (lf 909831587729326092) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162383)) (node (node (lf 10847144907794593103878) (lf 1116992771199549494) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 134703730999328) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 909828290939273254) (lf 131407143526599) (lf 131407143526599)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p36232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179463d8edd18fa18c41228263182e08ac6384f7b9ef62e8a7bfc04d00f93dde7a28c2f1eba3ce462a81b31746069c7bc829300be0c3c0fe87b30ea21e0c7bb8f7d80fe06147be4f77985e3d7479c8c5503660a4c02f830f03fa1ecc3a88783174601fc7bc8f771efb02d47bdc0d117e13de638d871908f211f463e8edd18f53dde7ba8bd3030e2fc27bac08902e13dce1d08438935b1c644d6866f13613dc676e8ce085730ae405a4f6f81220acc7b6c7751ed7224c3e74f69811a12040654f6391021e0a15cc78505721f563ac87d49eaf001c1ec4f4b8102020c5e84b8381c203645c14f4585461c8438e819306e60ddc18c83969e6f207421c4f2980ca322e05a8f290ecd1e5e434879684ef1c8438e80b91e41069e390871f0e32069c7a5808704ee30a41518c8b04fa06f412d4c8b9852329c636c38506320dba614cf371851314e76c82b29853069c6148c8b03260a641658372985309dc6148c53035e3d2c04381a704ba1c8438f8719055209f414f825b00521f4c5f3808118da2e3c06e8c0e98db0a7c7a580871eae11ac79280cb032e33f25c7c28b00be02d4797878306f21d441b787b3061e07f213bc19304ed0f46187836e86e33d143d74277981e09dc7b48b8e84ef3d2c0d3827318da3d8c1518c53036609dc645828901060dc41b7837907a13da61148ca69ecf0acc76c81fc9ecb22443d74f639e96069c13b8f618e421c747a4c3771e920dca7afc8930f253d2e0d38f5d05323d2c0c983729e97069c7a58f5d8e421c7c38c8f5b85020a14045829f1eb13d5e0d387210e3e1c6405b80b901760dcc1688f5705020a147acc1b704b53d5e04e81a69eab22444064f5388de01840c580b50efe1e0c3a487511046204424f856107ad3d464498780834f069c6534f4f8f3a068a7a3c7af11221e7279ac37705320e5a67bc38506360dba0d3c1a719ab064c5e4c31b06ed1f4e0c78f1c834f069c79c8c6d0106031414382a30532314c64581b304be30a418d836f06f2303c1e88229171d0f461e8813d027e2f243aac0fb02650f4606e8f3500be06843ce87a10f461d243a887550efe1ebc3b587d3016a07fc03680650576177c1e884990072338c67b8eb919a93d1644887669e771e7c449878a834f064c79d83791e7231b438d81a712da1c644d0823f11623cdc0418f451e8d069e79c81a718d93d160648f449e9b226443c4f4b870a329a7a4c333072d3ce638c8bb981163ce20d3cf3b06f2064c79b8083177233f47a480c9050e0a8c14c8c531916017c0d34f4981060ddc187831b064a314c02f81b3051e07f43d987510f063d2479b82d5181e3d2c065846b090a02d406f8cf69e971c84793c087011205fa5dcc0831e760de40c98f371e4a3c9c1bb830f064a314c02f81b3051e07f43d987510f0602d40668c0f01a2037c5dc8cf7010e05c40658be70902151c6774f498e421c741cb4f279e4a030414382a3053205c46298c8b17ce017c79785471e4e034c6778cf708a62ee27a3c3770666329a7a2c299034e322a7a1c7590f6d3d0644d8861912a218279fc0df03413cf63db80b50eb21e1279dc37106dd05c638d81709e730a7c12b4f37981e3cd60c2871b030e2f9c799c08902e13cc60d981fc82e3040c0b841a7834e303a797c2b31e5b02d4795c7cd1e5322443bf4f278e361c6407082b30f9a1d243bf80b508da11bc79141a78e36037415987cd0fa61d243aa877f0f4602d47928cfd0b0616240d34f258e361c6423d84771e47338c76e8cee90e702e405d83768ebf1d7c4394f21872e0dca78fc6e30eca1cca78ec71b1e3702240b84ea18dc63a821b8c31b194d0dbe1b880c506dd1fae38c82a70d22031c1b947638ec61faa77dcefb0fd907060df81c10db13bc61b08ef09e333c043b2c765112d3c5e04d84689e2b0ee42344f138dc61cd277ccef90fd93c4617c8f0f910a1f6e44a87da9e171b7c785475d910e1d743fe837a8ecb1d94441870a9e1b0d9439744dd8de20f4c26e4f0b85ce0c1a784c6fb0db61cf419b87169e0f1b8c3854f05837600ba781c7650ff13c0637787349dff1fe43f1c8990fc53bf644b8efb91321f6243ec2df05f11e4643e86ba8ec31d843c84ef99132220a77bc75d0fce0c4a41ac89910691f7644487dc85930b6416480ca8d3f1a7c3974ef5805200ac2e64ef3838a0a8412a4ef1813605fa777c6cd0d7e3aa2776c29f04a53bae158819d07013ba614e82549dcf0ef400c880511221d1a772c65108921182771c7310d2e3b8644b889910d93b7e37783109dbb023424483ad089d3b6e36f833f06ba0c1276cc7af1daf22443e64ed5891e065427c857e9da70fb437e83ea9da30fb4767c5ef0bf21b62766c0c3005d06ee0dc81bb0db13b2e24483ea9d93124c0654ec788da128a762c48509813b0e1eb8ec1893e3afe4068ebd9122208a75dc29b0d1d168e2d1872e97172dfc2a38b8a9d73120c2068581874a0fb22bec581018e15f2759c4831d653ade24285829d6b03ac211807c9d6710642604eb183e607840174eaf8cbe1b3c3608ead86ce1cba755c6cf0d823aa61b0872e9d4f0a8412b4ea5837a094a751c7090baa213644284bd912a2132256c4ad097a032a750c7090e66220c74fc899112d3a7657c850515c53a6e374870a9d330ab434e4e9785ca0d5274ac1bd053a083a749c2ad04cd) (ReplayFast.packedGroup 6 0x1e0c3a88c330f66333233ac0d916e5108e04181930cd61c6438d8edd1eea2f7c6218ced031606cc23f8fa0855f020c33587190e363b747ba828d04be09842118695055a0abc33a8bdf188633b40c5805f199a11fc79e47599ec61eca33ac71b0e3211e4318875910ce017c33a88fe90cf11e4318875901061c8438e871b0e32219c3a887b3199a2f3c609854704560e5c55148678f0602d40c5818917951d660418bb7189e33d402f8ccd08b61ec4668874d073a3cda211c66b1eea0a3421184790c6219ec43387510f661d64627890b80be33323acc71b0e32243430b890b0eb22cca486c71b0e32243459b8759999a19d62a38bce8847020c33587190e363b747ba828d17be310c676805f199a11fc0c587b30ea21e0c05a80e10846339a335c48f1f15108e38c871b1dba3dd45ef828d09063e2c676847f03163e6405a424183263dd40d38171051a3d1438f871d0d9a1b1430684230eb23174120825f0cd619d43588453135a18c411d8cd9184629241168b7f08b60fec66249ad9f3e3e3c38d8719166619ec43387510f6633345e78543188519ae12f80831f1e0a34390871d0e361c6434a8c69055a0abc11d8aad166626b43358453169e02d40b18bcd04560e5a5a7c0831f1e1e043c1874d0ea220743d98ccd187e3dcc62149ad81063e3c6238cdd17c2333423e8f7b0f6519d638c8ba3169d090612080a518b9090662e875901063d1436286cd0c1a064c7ba8171034e1c7c38e871b0e32267c4b789ab135a090431886750d62114c6218bdf02c63e865c78f9981ba300262ec1931eea1c840bf49ad8e3226ac33289ac8eb33d147c781931eea069c0b8828d0eb23e0462f8b6b08fa036462e8b9f00662e7c5e88f4b17de3e560c380b501263e463bf88910ee531763ac8f451f022dac62f8f9907fe0fec632845b18b93e0638c808b053e095c7ca8f5c8eb3064c390871d1f02108c0c98f750eb203ac5b04f8981a6099415b4c698e32199453c4b618e422d8403e814d02f92d863908047009206023acc1a718be11f40c98f751e96108c7a28f8f0d8a1b343068171051a1c7c38e871b0d6231940708695166a29ec56a8f8907fa0fdc05d8c6918ba05547bf442383263dd4390817f07ea3d1436286cd0c1a064c7ba8171034e108c7ca8f4b1f321d645c18f908eb3114c1468f9f0eb2037406c8b609f3f11e423e8cd88eb33e3c38d87190eb230fc5ee8cd9199a18c43d98a7916663dee3a881631f351d667cf8ccd0f6e3d5c3ac8b7f102a3dea7cfc71b0e322f3c6218631074229e459983d902c63e7640b80b50eb61e1a7abc7af0f6e1d243ac8767102a3d5a7cccf451f2a3e3c36286cd0c1a064c7ba81a702e20a346158c5f16d611f406c8f9908a631841d083d9101a20543a487590ece1edc034800503fd3e6e3c180b49f331c7c38e86b11f093e5604381930e320a7c12b837704e60c6c11b4f8597060a3438d8f4b17a2317c6328b6b08fa1a5459a8a7b02c602d43bf87830e921d443b388111eaf3d5c0344423810e3d1436286cd0c1a064c7ba81a702e21c7c38e80e300f6108c7ca842f0d623e145834f97910220427c4c1931eea0dcc1bb8379061e0aec3e687490efe1ebc05a82011f113e161fa8f8f03260a3438c86cf0d8a1a5466e8c6508fa0a7c2188f8504b613fc01481349f2b0fd42178f909f271edc42388149f23020c7c786c50d9a1834146871f0e3a1ac47c38f91199a1ebc3d987490ea21f343c18f930d2a33745f08cf508fa062c05a4f938e322d3c53d823b056d3e46041828d0e32311c5e78c4f08e61a540c58b4f14f602d411d87850faa0ada7c7c05f00c230fa7c3c083051a1c6c38c8f8708e61a545a78b3514f608ec15b87cd0e921dfc3d780b5199a3e260b18bce9f0f1c6c6238cdd199a11f47c4442381c6021c1fa8f450326069c0b8828d0e36029c05680dd01c2108c7c3842f188e33746668f898f6e1d6440a83d907ba0e8426c8ce70916161a7c3c1931f0a1214065829f17dd3e160c98c65188e337414f837701960c3c245820119ce1edc1d08759102a0f62211c0e1014e021c14687191f0a3e1c211842f18ca311c14f81ff035a096a7c3c42f19e93e1606e8c0b01ba029c146842317da33360d981fe8847038406e80ad014e1edc3ac881517fa0fd41ec83dd0736136c6028423085a33327bdc3a107b12f4e217807c82e305c45e98b6f1ef3035c5f84bd3846a31c25d1c23b14f505c60c98ba3010e3d1461781a71ef63e1c62a8f89019206cc7bc829300be1c6c38c8f7517a605c40ff85df0bca31ec76e8f8518fa02d431887810e9a20747c58c870a8e10f43338399166e3e3631483ec9f171c6c7c141719ef20a4c02f87b30ea21e0c0b880b49f133d1461781a717463e1c62a81b3010e3dec7bc829300be1c6c38c86cd0d8a0dcc1bb8333061e09dc0fe80cb1eea1ecc5e987510f0602d40c58c87091e122c3068c7b18fa17943188a7902c62cca7c3c7210e3a3e0614f8f489efb17941ec4f7b8e3202040418bd318aa3c7414f802904b53dde02f871903fa3cc40d68c55053e096a5d1c1a71ef23d14617829300be3d745d18f3900fe31547bb8f7b1f023df405a8377018205c65f8818702e22f4a7c2c71b1eea2f4c0c58c871f0713e42c34f81836601fc149805f0e361c643c087830e9a1d443de87b303fe)) (q (ReplayFast.packedGroup 6 0xe40494ff980ba3fde2f28ccc9efb02fc063871b0e32064c23f818500ba020405a878111261e4c40e8ff3089e0e6476e8783110220447fb8bed180a2ff41ff8f7c9fef1c6438d819308fe061402e8081016a1e044498793103a3fcc76e877f1122208c65a8caf0b2a0ffc24f4ff3810211fc0c28cb10a8e18c47f94ff58326035c5fb4f3d9e7a07fa7f9c43d002a059a76cced904013fc63188c5a9db33b6415d4fef8cc205c243dc89510f61aea7f1c05d1fc53fb65a287d09e6f031405f8719035a06cc79b4feb874a0faa7f4c0d71fcf01740364fe589b216242be4fe3806e01927f0c03301213f7e2ef86909fbb02445ce4fdb851231d27ecc6090d213f5e2ca84a49fab17dc3484f2588fe3c923acc75904013f4e12e8091174d3d6614c8f728f83211c3e04c178e32305c62a808b1eb109b60db826c9fa306542758134901322044044fcf81f62f927e6c7f7102d3f2e043871904de095a7e4c29b0d4a1a327c8cf9101693f1e3c080b49f8b02d475ecebd093d3f0e05a84a51d7b3af43bf4fc181163eb2136c719011609b412c4fbf969e06827decb450eed3eee14c83729f73020c1214fb781fa060a7dac29504b53eb638c8fac9f67226c3f7c8950fdd3ec641687f70ef93ebe44387fc9f5b06f414e825a9f571aa434648879112221a7d4c78501692f5e7a58bd69f4f0b8417c4ed79e963b5a7d2c23516ed3e8e10f8c8e9e6f096c62d4ed79e6e2f623ddc7bb1dae0aca7a8c0a505093cde7a88f369e0708c419447ed86f63c0c3f64f519e963d427d0cf0f05ed3e6625a86b09f1f1a4c3444f379e923cdc66a8bd69e6f3d240c78f37179231c27c5c6ed0aca1cd27c0c2e105ed3dee6588479197d3dd67a48f73831e0dda7b1c1ad04b13d7637187089ea308c45eb4f4d97b23d2e0c68f749e930a9c14c81709e6f063c390871d055205c41538f489e5b0b941ab4f218e320a9c2438b8b8d461a3244bc899112e3c4a5aecb8b16b9317662e82a902e20a9c390871d03263c82788c5f50d21337638c8c2299b3121c0654cc585120a2c61547d381fa1f4a62ecc21054e1c645e480c718471a4430b868c97cb064c5f242b98e321a24348869308d60ae2610c2a902e12f9618d813296730b8459c4be3830a2fbc0c38f7517a12f6e12280b51ea21ef25e6c8910f752e3e045829f0e32095c12d825d035a2e3a3a6c74d174700cc0494b83816a2dae3ac8f3096cf22043d94b4f8f422d16440876a856b017c15a4b3985ee3bec1ab4b2191321fb2556c33306ed1d6e1d38468812b01fc13280948ea3031c1bb474d8e361c6476e8b388e933c3c38446758f7a3dac15b42b5806a0192157cf110e1105c67a2867502e1090662185e519b105c612081931eea069c7a28f4b055e1d6c55682b5188619bc0b8442391261dd2123cf2d056d05c67a281710846069c3338246884703840698c4708a62e72123c1a71e8a1c6438d8edd187e11f47c78171051a1c7c38e8423056e1f343a4824713422cdc7ae84530d61108e12f8c13045630ca15ac1a71e8a064c7ba82410eb62ab41578f4b02e21c6c38c82b51dba108c12f8c230456326215ac1a70bca06cc02f8171051a33643a88b21048a1eec3de87490e9a1f343d88f31061e0dbc1bc82b505661a540698b3999ba114c5d64b218cde069a3a8c1a70bca05c4146871f0e3a097c1308c21175a08b422986b119ba2e0c23986950cde06cc02f871b0e322cdc53f8c5d02c61d2405a87cd0f060aec3a883790f660dbc1878f30955b1c6c38c8bcf17be179476e8bdc8eb70abc0c98f751e9609042ef81711e8a069c38f871d0e361c6423c8631155a2f3c02f85e517ba19ac5f28b3904be2f341168b5d01b2199c3ad86b1166e159c2b18b21168a13bc2d3475b882e120c75c83ed07e22f6c1cc84ef00722f8c21c8407104201a43ad8770967306cc02f8b6a955b069c1578193048205c47a28b4f0c622ab4627866b187e178431885430e421c7c38d87191672072412f827d1341091e3bf87bb048a091c0d88163182602d411680d916cd2d3e0d382af0c62064c7ba8f4b048205c42f18b4f1746097c2a18b3898bb1dfc3dd80b502c6092259cc71b0e32199c59b86270c422ce459685d51e262f8674f884a979733743358cf4974706cc02f863116d70a3412287bb0f7a1d243a687cd0f623cc4187836f06f2199c15a4b618baa1aec7a6884a969f069c1578631155b151c38d871915d90abe0c98f751e9609040d38171051a3d1438d871918562f4402f85e518be3b743358b4f18c231ac23c818b0a8e02d43bf87810f061d243a687510f9a20743d982af03fa0c3c1b783790cce0aea157c7190e36179462f8edd18c211e44d6424183263dd40d38171051a3d1438d871904823b7433582af0cea30ac6358bd118c211fc5564b4f81ba2fba556c1930cd631ac2a3818b010a017c7ba8aad016a033407080d918ca2dac20c8b60955b021402f87810f061d343a8881d0f6607fc4d6c017086d19d638c808b053e095c7c081930e421c7c38e822d046a09f414f8f20855f064c120866b1eea069c0b8828d1e8a0abc2118631121a2f3c33a8c4e921b020c02f81b3199a091447fc7b110cf224c3de4675834e3d140b8824103260abc211863108f208e4041828d0e421c7c38d87190316151c47f89a104fa08ac1168675016a) (q (ReplayFast.packedGroup 6 0x1c7438f826d0d620ffc5db848b091e11ac06480c302c21b3436287190c1a1dd412b825d1732058c53d8be38bca40846174a7b98d229ea5cccb9d010201745cc8c7d0d2a091a5cec28d052630ba3bac05d00c6315461585e51f0909b61368fc118da316a136c16509262edc245848f090a11ac06480c301021d3402e86cd0d8a18343ba8b9d18c209b47e58c2b052631945f18f9c84db09b40c38b9498c31c7c0478464973b1c6463082411962095c634837305a629ea3bac16508d60324040874d02c63f743ba826d1f96316c1b9838518b109b60b28493176e11ac5cf826d17393f760b28493176e122c2358c61188609b6149826c8eeb00cc1d080930eee1dd44408893102220947ee4c0f879a1b3436287190f0a18346008c0f17da18c47fe4bef97de3f2c5ca4f118e3211cc7888f22a057101424f4fd9854a3f62814c06d169e06a2813c7191e21409602e901299d710041ff8ceb0b3e339a811c6950941404602e8ff3800e01a27f2c58909493f7602e871b07fe0f5c7f2849e9897114c0bf4bb3827a04ca5d6c4d917652e66040805d016a1e0c44088110e9a1c6c1d08b99175a03242c3858309b20f5c20083ff177f312c2cf8c46975b022c3c088930e961dfc44887a70ece020402e871904ae096c12e801f005206b40db8c13006e006403281d501e604f41798123177d2e661d0808b00ba02d43c1888110221d3438d87190bca0f7c26c85870192096c0d68f3c84db022c040805d016a05943a68719052a09b47e5825704b609740d68b99175a3f2638d871d091e161c2c180cb09ce03b42d74bad8efe22443b980811fc22eb25ccc08100ba02d43bf88910ee62e6401b8fdd00ba408a5ccc77f11221dcc0408fe1173131963a6805d0e360e842f283df1ea6136463284850b0d3eb6242859f0b053c461528fd499fb1c641508f108f0b1c647e441658e361c640b2853d1fe63b746708785202232ec6058cfd1f5a0a4423e808100ba06cc811c5e51e79404606780db2021408638e871f0e32125c34a86b10cde29fa5d9c13d02711e160b2853d19fa1c6438d8ff31dba338423e8c6b17661e1465d4bb38a7a31ac7f980d917660a546434ffd8bca29e27e5c2951f953eb66278ffd1e89328e3a6829919460dca3c2c0810e9a017438c808b1f5a0a7c627825b06ee0a4c0d6830f03fa1edc4238785016a302e0c38c0aa03f09847f0501b99ea301280bccaf06e60e1464a500f8e9a32fe61b8cbf06e54016187837699eb02342408cd181da032a65fc38518652ede0d38cbe976702343a680cd01b2033c06d900f019612046408fcb1765090e02e8f3082cb02043a6805d0e361c640b2853d1fe6023476e848d202a113c6708c6b07320e9c668803907f6401467a8453176e033c80b828705360a946438c4f04c206cc121806920332d143df5017891a1c6411e868ca00b40141538cbaa00b11bc06d87190d1a1a4434985df09423afc7c84ff38a7a150c6764f5388da01741d08f529f2301747a9c3ff07b11ebe79887af1eae0b6644885df0f9a0b643444ca3870a328a3a7c13d02690b6634982ba84ef3e44048423d811a406a0b2c16519760a9c66a8ca282cb059480282a70e9a0dcc66a85470e32405c046848d01961a3416c827682cb151c0b281630102017438d871908f640647a98497090e3c847f98cb1019e00cc046844f0732024c3bb87751102224c3a78781003208f405a4f538a8e1c6c38f8719202e0234246844f07320e9c234808f203e0a1c1538f531fe5407e38f87190a8e405c046871b091a113c1d384690e9a407604d80caa02f32c41539016a0331d3438c9019090e2e2c6308c5b011a0a9c346901b8972032a80cc74d0e361c7c38c9019011a123480a844f18b60e9c1538cd508d2032c0728276a0333184658829f202f335464c501581161c64150825b005a1c6c246844ea027177c79e4b8b890e1c641508b8a9ea7020406d83ff1ea53fe605a80371ff140465db845319e93fce65d8cb5174e151c7f9500f98d62e7c632854708a63182636cc6d18b1403676e8cb1201718c421d50098f0e02d2803cfc118b53c8e38d87191e45401638d8719195e32ec76e85471961400e62d8291197d400605a8ff98efe22443b380688e9b1d3410d8ff89fff18c421e4fc38b2a3f0a7fecc6d19453fee5a288269fb31c647ec4ff98e9a3e8e7a28fa29f3f3e7c671847519dd3fd63bf80b49fe7114c6584f379fb6316a3a6c1930e9a30da795cf2b05753b5e2fa8c7a8e9b3b5c06380c50e321d3434885df032606540c2805d1e9a2fdc79b8cbb0102035c79e8f7d8e361c6423b847b19623dc676e8cae9daf031c38c80c50e9a1a340c980bf1ee20a2c1478c5b1dae31d27b8c193186d3b5e16782568e9b064c3a68c3b997e0a4c61b474d832632fc0c981950e9a32ea5eccf7119d91d367fa819318761d345ec8c371dae064c79b4ed788fe061402e8081016a1dfc44887cd03263cf406280bf0e32316c63a825704ba199c15b4bd983263d323a6c1931e961d345ec4c3b9dae11fc7fa818500ba020405a874d0efe22443b981930102031405f871918b6095c7e5825d1fc22e9a3a6c47f1fea061402e8081016a1e0c44087b30f02224c40e87930efe22443b98193018e02fc38d87191fe6113c7be83a7092e114c61d8ff90e9930ee0408c3b173a) (ReplayFast.packedGroup 6 0x1c6c38c818b1972332461d8bb7016a1e04449881d058632bc76e8cb119ba032c14a8c6899bb1c6c38c808b1fe22402161cbb7186e1c6c36686c50e320f342f2860d11fa2ccc53380cb0cca0a5459a8c5b058608ec4cf4cc98e320a6c7d54cb9848232d461b81650e361b3436287190906121c657860d176e179459986650d5e2cd2607c1450345080e38c8202848332e461b8c0f02ca1d3438d8cc90b0e160c3c284d90b122edc136871b0d9a1b1438c83cd07fe09042f2860d101a2ccc448866510461292664c1650102123c249848b195e2edc65885e507422f8c7a94cbf9126207265cc46b08de11cc23687851e45318604582950195090602e83ff0481303e0b2808100ba1c6c38c8c0f18c22f6465d8c37195e062c76e8cb10f0a30ec05a877f0f0222444498767103a10dc1cc801720220fd465c4bd98e361c64238846d17b132e680983ec98db017405a877f11221d9c03480051e79318660781650102017438d8719018603242358cbb195e062c76e8491196230ec5db80b50efe1e0444888930ee6207421b800718c231a68058c5a98c31c647e58fd304ad303e0b2808100ba1c6c36686c50e320f3423783ff181e1e1461d860d197630dc5db818b0bca02d4599877f0f061994448888110462044252856504830f341eb83dd07320e84634824119dd303e1ff846f079a0594040805d0e361b343628719197630dc0c58c0f176e30ec30685e5016a2ccc3bf87830cca22444408823102212942b283dc981f0324237816501021c642468cb107422f8c1018f5297c7203c5cac893103a10da3ebc14f02f9080e2ef86a50d1105963a681650406033406b80d9019e036c5fb8bf1172a0a640438c05047b121406542038fae08f47f7823d02ca1d3410181610e421dd414c80ed14f7032c40bc08702fd1f5e1018bb70f0a08f45db8787854e1d347b047758e36160c2c3871d09d616ba227c74d00ba1c64153837306ee1a343488379061e1a4c2ef85f51dae3b6461f423d847a05943a6826d8cd632ba11ec1650e361d34101858709b2160c040805d04da1e1c11e9027176e3d1423e8c7517c62fdc1468401030e051405a877f0f06224444087671022019c00383d6847b1e1c136820302ca020402e823d176e11f43ba8b9d102222043c180b5030e05c45fb423d8f0e09b438d81650e9a080c2c1871914f6205c23a87d708020fec6758be3011a113c15383a70d1a08f466447d7840609b43c38a7b102e11d40b2871b0e9a161c26c81610e421f5c1538cb51803312c65847d794f61d3402e87190d1a1a4434985df0d4632d46408c0106e60f6c1bc87d694f71c64143868d0d46311c1458c80902f1e1c13681650e361d34101858709b2160c02e871914f610045f182a706e61a3434883790d26177c3518c0119020f7c3ebc81705761fdc3eb4c0187320e846348ce697c732d42cf8cb894f7059438d874d0406161c26c808100ba29ec5d1c0b50efe1e0c44888810ece20447f983d694f7061c66e82a717ed1e1e136871b02ca1d3410185830b12161c26c808100ba11bc1ff8a7b1f822e8c5db8f4518b631d41488695094a209c41688810fee20443c383dd016a058c8104ba3854a2e8a53dc3ff08de09b438d81650e9a080c2c185890b0e1364040805d0f6e2edc5ce8be302c629ec05a4be38d8a0f34366860d17c631823dbc3ff08de01745d18287054e0a8462d8c3703661edc1eb8399074231a465847b78e32203440a8891108e208c3db84a503fe1a4c2ef868684db086c1364bbf864a0dda5d1c46f0e321a3434886931733177c5cc426d84060594040874d00ba1e145db847d04da2efc3ba881111021e0c05a8187174630045fb829920352e8e1018785176e11f4040874d04da2efc02e81650eea20444408783016a058c0c3880d11221dcc21a8c0f17462fba3bac47d079a1c6c3a6858709b2160c02e877507320e84634824119d60f72634c71b0e323196046844e977f0a1c14882931856311c0458cd08eeb11f438d874d0b0e13642c1805d07ae0f7c20085e5177d09b61018785176e11f438d81650e9a160c2c4808100ba0ffc3ba8a7b04da17946328291016a061c5f6426d80ba080c0b2871b0e9a161c26c85830b120f343c28bb707fe29ec23e86c50d9a1834040826d18c131961e6871b0e3209042f2808d089e30ac0168fb498c311f46348b9987ba3afc2524a7b88fa3af23bac3ff04061e145db847d0e3605943a685830b12161c26c805d07423b0a2a1c823093d09b60b180b5050e0a4c807420382ca123c2498203195e05c43a680c902ca123c80b820382ca124c2428203196a05c43a680c902ca12141018cb506e60e1464e420382ca122c101826d1e8a150c658426d82ca124c242871d0e3e080c3588bb704da0a441ff848b091e11ac040816100ba1b3436287190c1a2e643188775016a058c53d866714fd2e663a6805d18fa09047c347758f062204408877f1122208c1ff805d0e360e847a983d70bca1364617857d0d2a3f92101c21b02ca09b424580c90e9a080c3ba8cb106e60e1464c477582ca124c362848f0d9a18345db80c90e9a1c643188a790bca32fa101c16509262edc1368291091611ac06480810e9a01740b180b50f06220440887b3201e06cc2f28f5304064014658426d84da1dd47e08f4518b51dd60b28493090a)))) (q (q (ReplayFast.packedGroup 6 0x1d3438d82430c263e0c161461382d230ec15e849704061c7438f86b104820594040805d0e322edc61b87850d2a184c04585df048e3cf412e8f6285730af424b82030e3a1c7c0b486b10482059415c87939f821e1638d8719176e32bc62d86951dba203215cc2bd092e080c38e871f02d21ac412081650486123c16187190e3605941208169092e080c38e871f0d620af41218edd18760324061808100ba2edc6588695166e091c318825d04ae316a121c6cd0d8a338c306861282d309043a68169054e0ddc12190270632297a121c20304860ae42278cc5051633f461f42b98e9a0a9c1bb830f010201742498491187e3384145818b171e02d45b58c5e848731ec2488cfd1fb2113c15c8c5482d309040b48243204d05a6120874d0e36090c0b482c305b33e0c657416984820af412181650102017438d8719195e30dc76e8cfd051632c462d80b503661e0481288930d0e1e4c40e8693048e10ec11d8168848712446574241892e080c0b2871b0d9a1b1438e871f0e320f3412086b104863d14614860d0c261e1461785e50cca2cca121c49704061c7438f82410d62090c1ff81650e9a017438d8c7505b20b0c5db85870b061a5430984d90b122e6216cc2410f5e3f04801820305b231d23d7c49704061c7438f82410d620f340b286cd0d8a18345db8c750c271a543c2424184860ffc0b2871b0e32198412082a70d1a1a4430a86131d422b42120c243204e1d3438d82410586161c2c184d90b121eda120c3ff040602043a6805d04823f6c05a877f0f062244440876710221ecc61b8f3100d201b41878007027a0f5c26c813884830af4120828b186d0906121808100ba1c6405a8c5b202a0a847ef8240857b080c63a4243892e080c0b2871b0e3a1c7c38c82431f820af47a286b118ea1ebc1618bb718b6122c34a880d996218c459b47af8406090c7e082bd1e8a31d480182d987fe020402e80b50efe22444119023176d0af612180c90e9a124c15e8bbf05850af612180c90e9a2efc24680c907fe080c040805d0e32298c8038242842f0e8410b424387fe0f3424b820302ca1b34362871d0e3e090c358860d057a2edc3c2869505b231d23c2c71b0e322cdc3378b3485b301746178b950bca3d5a15ecc3b173a30a2121c0c907fe080c3a6805d0e32124c12180af03160b0c6278c8706e60ddc1bc830f057a1ebc63542bd8192030c38c825b04ae06b412e8f668487124c064820301021d3402e8b2506ee0c3c1218c4f190e0a2c05a8b6b1795090e10182bd0472090c66282b9851e30ba121c2bd0e9a03245928377061e0dcc1bc848d0406020402e80b50f0622043d982d90572090c62142b98102017405a8783110220443c08893103a1dfc448882307fe059438c83a11ea610f41eb85df09b21a2415c8693047612942c4878485b3032466a8c70857b03243a68b2506e60de424680c307fe080c040805d0e320b6412d8257005206b40db825d17962f0c1458c43182600dc03487670ed62244440880d0fa23d4c15e85df1f1d2f0e064820301021d3402e8c7d182e0e8401b80690ece2244406874707ae006426c84db01e632145e1815102692f2e38c80c901860ffc3a6837306f20b6412b825d00ba02d43c188810f663cbc5cac74d01920ddc18780c31eee30ba16cc05d0e323154615828b016a31b416c877e964b032406183ff0406020402e8719164a316c12d81b7186e31d460d828b1ff12c9624680c907fe080c040805d0e32298e7ed80b50efe090444885df10461a2434984a0842f02d45ca87808407080c14b874d177e085a52fc491192923f61d08ffe8f0b1c6c531856514bd1dd6657900d176d0b0e0c58cba842f323c10b820284831e0c44088111ea632c2101c74d0482080c23582c30f0a0a640d38f2508fa11e45e58cf51f3e19ac67642c388d6125c237877517b1080e12082990e9a059438d871904060b0c47e8c4701da33d466480cb1886069c04589010c6230aa47ec24102ca080c1618b25034e0a643a68373070a1c6c38c88fd192a327476e80ed1932032c04589010c623162592c2990e9a0dcc1c28cc9193923f6161820304820a643a68373070a059438d86cd0d8a0f343c281a70c1a179464e88fd19a10b0e101824105321d341b981650e361c7438c84970eea16b41618bed189e165459288f905921a345938665034d0b0e16182990e9a0dcc38c8c69176e0b5c346420384062f8c0c382c3090a30125f1c20304820a643a68373070a2f8c64a84831939080e061824105321d346058203030e0b0c7e48bfc8407302c1208203034e030c14c874d06e60e1461982990e9a0dcc1c28c691f923252634cbf5092e1d3414c8377061e1c742d68c6919452fd63a6829906e60e145fa4c698102017414981650e361c642ca8b250cde1d62605c2410e9a0a641b9838517c6061c5fa4be3840609040d382990e9a0dcc1c28c330e9a090414c8377061e020402e82930bca1d62101c74d04820a641b98385090e080c64e47598eb202d2101c24109220a643a68373070a080c64a42c38316302a136c28f1e61080e120848d05321d341b98385040632641d08f5302ca02045f1424182ca1d3438d8719048232d4076826d08d633247bd82c31ee109b61208cb501da05943a68c691976121466482c304d931a61208cb501da0594040874d00ba) (ReplayFast.packedGroup 6 0x242036ce0900da02d418781b30516224c12282611afd01b67188e1f1c120a2c531805f016a0c3c04181b31a6a36c46e680d9030e0ad41368d9d0f623d0c433876f1f520914235825f1bd2225409e812d02a23f9c0368e7d080239d244ac04f1c7e03ec5c548938f7e2d9c0fe4891840222267c983d8910303844d6481d80be207243fc05d172919ae144866a90f301fc7b7427780fe09da43ac05f1e791d6602f875882d311d40b4486b80c23d5a434c0db205521962388fd690bf11bc7c8485b80fe3f8242cc28f121905960b28b5c80d30174034406580ba0192035c05d00d5019e02e806683fb017c0fe4245810609120b3c08102cd0f6e03083da87b301841ec409180fe024221cc08508710f5e03083d687bf01841ef43dd80c20f72100c05f040110de04284368877021421d409380fe024a04bc07f012d09260418248887b021421e479191121e42427c88910b11f9e44487e69093222442747c7912a1f1a41ec88110791eae44087aa8f1b22043c6482f912220ba40dc8911fe91d1e44887469007224440d4801900620023fac8030fe91f8640187e08f97200c3e54837909220da42ac87510c9214643a885a903321d440c484790ea2142419c8991065210e44c885e905b226442a47f78fee20b2405c7f710152106423886a8f5b211c3d644cb90d2132a41fc869107d1e8e43487a29063224c418475791261d5a3a5c8930e95201e44988068f53224c3d446bb90fe1aea419c8790d751576420855c9063210c2ae44cb9066132a417c82f09951d5e41884ca80331d5c00c47538ea600623a5c74b00311d1e3a380188eff035c02e877e84db017c1364bc99e922f225e5c08b1de52f0e0458ee8977f022c7764b9d81d63aca184c6df06110c2e36f830a8c8b1c64322425b8116096a129c08b04a50956045825484af022c12b4b8781163a9212cc08b04b1154e38d85528c931c6432445558e3615522abc71b0aad154638d85508bbb1b742ee46478e32191a325c7190c95190e38c8642860f1b7c183430d8dbe0c32182c6df06091c5e36d87168ab31c6c2ac4b7f829e3f3a5bbc3ad1d952dce0b28b8696df05945bf47bd82ca2dba3ddc16516ed1e0622e872e8ed70a9c66c40b59c1238c46e68db1030e387c0408a631a6a0ad46ce80b5029e38fa335c7bb048902d607d80dd026604dc0ca8e7f016a097c6f48b9d1c7d02d60d9828b00be091448687bf0f7a177c44088930ed61e0405a866b08f639ec73a8eb909de39bc5b98e7c856b0374079813f006a0ad43c5c76911261e2c0894ba78cb61cba5cec30300aa2e6607d81228eff3efc03243cf88f602d479e877f0f02224444987670e9601a41e78018972b16742049028971f172401747c990ea1f225c5c30302452dce01c840700d12dae1af827c964b0d8c32f827c95a33dac3de4a63846a38fa52fc2351bfd01b6032806d00720fd47f58e6e935b19ac23885950efe22443ce882303520ab425143958b0616142668556871b0e54393838c90431fdc41048fd846621de3d98cf70f0d2076798823b18a520462438464901b01fc0698265007a02423dbc089032208f23d9c16516e51ebe1d283ca8f27022c753478f809a3ad23c3cc8f0f0b05947d24783816a1a547954775891e18323a6cf9303ff017c0ff466b81c211c405a461381a23e52227c5290b5d0dfe0768483019508f6076823c858f0b1406542bd84620e420b2c165057a0b1c0b842d990d21e3a163c2bd0f0e059615e81650e9a0a641b9838517ad0af60b28f4c84870b3406542039eaa1d9a0b4c05d010a3e747a9416582d2035c06c8bf102ca05a406b8bf482cb05a406c80d717e2086c121874d02ca05a406c80cf01b6080c65a80d7019a1c6c38c8ba7176e021c2298cb10c620af424180cb057e0b1c16289a1166e2a8c1bf8801100621dc74c42bd986e2edc38d86cd0d8a1c643068caf0bca2cca15cc877100620041c0424382d203647bc8169019e035c5f7420382d203641018487199231d2101c16901b603646408231193905a6101824302e205a4121871908d60a9c611424382d211ac3a6871b04863df416c8cba8487090c0b481610e4211d4600424186720ca20b4c20302d205c40b482030f0d05a610181650102017438d8719057a0ae47e08f37016a1e04449881d089e184c3ba8613089e05a415e808100ba090410182b91f823cdc05a8781112620743bf88910ee6059465a8bb711fa32c4229901f174d184e80382b8889f05a415c8719054a32d42438fd485870c3c5d942b9858605a415e808100ba0ae461d80b50f02224c40e81650e361c6465a8caf186e3b74658844f1d7232ac1ce8436889f02d43c08893103a177c4d68f3c85870af4040805d057230ec05a878311021ecc1618c371fee2eda161c6c505721b341e6860d18760af412081650102017438d8719186e316c5db808b0bca2ccc79e81ad0cca096412e824685730ae415ec18717ed0ae615c824304063f6c040805d016a30dc3c188810f66121c02e8719199a177c35186868573090c5c58c5a848705a465a424184060af40b882bd02d2080c7908c8082d3080c0b4846b016611bc239846d1e463c44227846f17b21d34335846f195d05a6101816902e2125c101871d0e3e05a4358824102ca0af43c982b9057a125c101871d0e3e05a4358824102ca)) (q (ReplayFast.packedGroup 6 0x343224ccce319a20a3c02f8083044604f40368d951b9a36e407d8b7f032604cc09a8e5f1b8a36dc18784ef031212626e6c06d046238fa6dfc0a502fd36ee01b8068971f172c5c74db9827a03ec5bf8fd11b6f37140a28e5c8c0b17fc30286d89b2b08c46ca4db58ca232ea6cacd95027e37126d8cd951b8a050472e4da585320b6a670cce11a4d36861d883af0db136767e683d69b0f0d941824d798462385a111c22319c601b46b6c0d7046237126b4c48307d933de20a83f099d735e40688dc4999b371406f8e5a98b308c46934c2b8466349a111c223199a385a5f6c1af1fc60dc40fe438585ce0c121a9c41d00f9088e668806d19c60d4c62c82231ad200cc14781b300ca1d9c5e68cf6844731646d580e505320a3c1c282231b423f8c5f68767030a30aa5f6c299051e020c02f8bed1fc609743b382db103630ac67581971b6d316662c8187030a0a646c38d6d006601943b38f65200a09b26c6c48f07e5361e62c80e5010e062c0c380b1030a0a641478dd519fa126c11e848f1bae37446e785e507fe21ac4854d7f88220fb268cc471103533d6019809298b333d43b3876d0f463d94136830f046231646e24cfd8326032a67acfe30462089c6f1435386a633d40364cf7848a098c6d082231b5533d61188daa87130e243974cef80661014673c89300cd33763fb84a48eff0654099435399ba01b46688ce31c7e3734154877f06a6339a676c6510c910d4e14781b31fc61d9c7b28bcd04da242c12486f306a60c4c77f837a8eff1dfc11180371bd1339e1118de899c701b46738ce299d711fc2388db90d5236d2673c23319ee349a60bc28f0366020c02f8f9b16ce305a671cd3519c308cc0364cdd830e373266ac0cf00660192668cdff199b08c4036423d8532065c11e4cc98cae1cba662c1970935298e0d8824514c6075a65dc68f0d1a32e62e18648996b167424f4c5587360f5a33fc67f019501b662a806d1c5132c607d813a8ed7064c3b54caf8bbe0fb2655c13500560faa63ac1a317fb024c5b7c4230f3d01b662a806d1c2d220648c83ca90ff124c62f4837864e0c8436c449b854e3b221e7c5bd0c910ad63c6877680db20dc0d9828b00da098412287c10ef6034c04b406d98aa01b46d542799ff6127a036cc551af20f3c0c380dd010620dc145805f18aa01b413c8b6f1a4e0ad409e813f028a39746ca819301f604cc09a8fd1061e13bc72f849984da2ff472842b5830e0ad406e828b032603ec24c80bb01ce396c43f849b1cba3f9c0a883ff026a13bc72844998326325c06e81b301060a2c02f84991cb605e422d8e4900721dfc03283790ece1db440d8c2b0f4611ac15381a31cc21624355847d0982105c728449981f6037404184991102397c63a8e5d02a23f42651c5db1809126e06e80830516017c24d43d1891e0faa15ac2b51b2909e604383cf030e037441b828b18aa01b4071804704f204f403e83d10106017c0c980fb02660c3c1368f431f5211ac06582a71cc211cc23e8e5b0832394213cc3cf106e315413c8c5507a109e6071814d04f1252e06e803b129532664498064992b0b841aa494b84c2252a647c48307d5321e17b8c858fb61fec1bd4c818b3a068a355c6ad0d561cba63ec5570b0d31ee05d80b906e5126e3b3876d0ede206c61587a30faa0de424d487f90fe10241bc8fe718561d9a63ac4090b3a3f9c62dc76d18271e8c0d14a5f9dee1fc224cc2890106091433a87bf10ce2d147e384991fcd20de52f8da484f3011c03e81870366017c217804700fa0fd441b825d04be09e46098c5a84f305e40438c7508c21c941cb827898eb0f041e28c6b024631c601481f498d704640ed802e982737c4237841f1bdd20de06e8289010609144338fc71cb611bc20f8e5087a3297c0368c13106e06cc14482450f7e2d9c1e881fc98d3206c7a74c5580da2dfc62a4c5f854e1a3a62dc0dd0512020c7d4881b0f821e7441182450342097c15684a11be131660d0837906dd315618d817d06c20dba629c4eb0271313e08982d985b21d4a623c6490b7a172c0fa4c43874a0fca61fc0d904c2216a615c1b31eca305e0fe830f06d90f3e60b80d914be06cc144808300da30ac1e78d8716fe37125fecf4317f90f3e09e805f01e600d40a18dc51ba60c6c0c9813909de13ac6e78dd503160f3a615cc171b8a30ac1158dba987706ec0fa4c37968a01a2617c4910b0130ae06c828904be2fb2614c6df0db60d42611c39b07b1306e329827c84ff064c3aa427b84fe1cb413d4c17982e343233ac2890cea091260bc2351b89304e1b0817c98170a9c1b94c05874a10441e54c018ca21cba41bc25f106d2ff623d8fa897ef00a4082830703e920de1168de28d7720dc35d4be386f20db252fcdbf00da297c68c8be31bfd126e0d4849b05752fd65a28fe697e32d140324bef830e00d43bf4be397c62dfc6c64bed836200dc122901900c92f8e06e813f01e600d43c580648cd70984144808310f200143354bd98ca60a025ebd01900d1252e12287c10ef60242494c80106f924661d583a90db109e613c894b0ca224641568928972b062c40d494b8cae19444a54b8b854e0dd25aec7e30fb1298e3d587be80db38c40368e1e935b0a2c486c0d3007a099443c48998606225602a812291271da42118092816b034c145803d035e09940fe87b10846) (q (ReplayFast.packedGroup 6 0x16b429b438b91161c321c4c38b071142be0d781fca15b08ec74b50ab8cce179a854c6671f95429e3a185aaa14b0ffc73150a38812394a850ccdb080a330284fc1b310e9242e147890a912f225c7ae509d8f521f3a84dc6590e5d426637490978e9221f284ac8970e0d424e44287db10f9316e62d8fe2a123116c0c1508f8c220f2a846c707211720cc44146138102184a844c3fb1c95421e3718730a10b112432150838a9a160a840c65f014a11a2835c1af20d541fe1d08436a0fb16cc2e95019a0321c3215ac093056a044a83dce471a4935b600b80051ad9391e1ff84051c8d321e16f8c869a1b0e6c6864ec99d923cf283ccfed056d41de40383bca0eb1bac3338ee28f2f1e5c0b350739e0241c61bd906f90022282836c3671ead3b0e7618304a0d70a2c43a486b90d607fa834c18d20cf13bc0aa8134a0cb0e6c1fc83d6a0c706bc830c29303fd30de24f8c37104d011e02380e300f9417e2368437077a202440f505d89220fb282dc0bd01761a422a5c54b1e3541662679057876a1b6282ac44119c5414e0cf8dd59baa1c32828c36702fe060c07e8f1aa09f058421a8554a09b026c232504b896e16b2824c73f208f12d42d75045826a008c0655043910a12f42e950418e021b6281fc5b50ba50cbe1978f62a07b1c640d382a70d1140ee2248466a0731c0427f4eb59d6a0be281bc6651db316d476c8632a06b198c2dc863285030d9c32f80a5050132e6046808b197140ce3338e44a063345c6fd83fb1bf940be6f98dff0c62381a816c84910e140ae2da85d51d933b244295029810e022c32e81ef0505409e1ae83049ae709946b95025811a02242aa48f98ace159447c50218a3a3f8280fce9f0e65405e046808b0446021c013801b0ca2405a325c6490c961934347501b8cc21cca80cc8850fb63e9a7ffc6571ffd405e2338465095e0f2a809c6e91d4540462ea88470fbd403e4428708a01b021c0448180a0170d847935007818602fc0468089118216142aa5003910a1f6c7c04fff811a021c25a84649ffb08ec31a46f58dea0c4a2f6c5ed0db13fe61a78fe09fef21543f94e7b862639ec3844ff58b6a17527f9c6e91fe53bde77b889c9fe70c4c3858e7b8ec6223a6efc6df1cf535de26084649183023404488bb899a155a453c8bb004602fc099808701123fcc6ef8d771fea23044534ff5817e0304043808906da3c361b0817e914f229c708c361072135de043808911a71cb40bf48a78f0e229c463c6df1e19229e45383671e4d229e46388d30dd20b94043808b011238446bb83130fca1f9c0bd87db0ffa04341bd82f904c2229a7efc4af0b5d377e01180bf02663fcc7ef88bb02760304793872d0e4e0d9c1b0836506da377a7f9c0870112053c0bd4ddf811a021c00d808b1fc222e47088d770476098c4888c471bbd22ee01180bf026604ec04380891fbe3f940a788bb11a23f84460c72702fd22ee01180bf02663f9408e88bb11821ba416f810d05f23fc63ec8fef8fc60c4a7f2c087011205ea7f0c6f90e2d3f7e043808902a205ea797c35f1e5d3f760e181c50db13f6e04182891f513f6602f81af0e8d35fe1d28d7e9faf17941ee4fd59e4231927e9c08508ee206a7e7c1af03a93f2e37587329f9312441f84fbf836e094a025c04b00f9225e44b88829f7b21343844fb580b222026e6cdcd0c693eae34c8fa58ebe222a7cfcdd51d353e762a384369f2b18c421c47978f2e1de40494f9181aa1a547b6c03d1ed93e3e7de80909f0f010c0894f8581160a7c0654f839dba3df632886449ef70364032478b880e1e2c033410982123c6a42dc0650ed2108c42d4f7980b200ba7bbc5c50dfe1b62568c28905662b447dc4f73851206c412f82449edb09940488f6d056d3dc634a82ba9edf0634081813a9ed7139c7b3c48f07e13ba62448ee89ec70b9c1b283069ec308ec3328e229eaf02940c14f4f85320dda7a2cf45072d3d362498eba9e8b08f42d74f3d8b66175279bc5e91e6320b44254b618b662d82797c2cb072d3cae08e83069e4b078c1824f238e7a1cba790c4cd0aa53c46332873299931b6c39c8cc89de719343974eed89261a3a774c3ad07d93b662e98ed79092218a765c7390e5d3b263f082f69d871b542ee4ebf8892126275ec8851eb93ad635b85d29d671cfc3974ea780f6057a752c73f097616ba73fc2df062539ee1ae872e9ceb0b9c1844e6f86ba0c1a72fc4490aad38c62af85529c5302742324e1f8b7a190a70bc3650e860e42704c4490aa137c63a082d7072d37be14f83729bd31b745d34de38e821cba6ebc3b90ba516fe2e085bf005d37567d7837c9ba70b841ad4dd1836e09526e7c085010636e26e6c88710c53716165838e9b7316d431c4db7853e3dca008c05f102a3e5c7a18f9b002207fa53dcef106c229ea6d8c72d08c136561d2840f07d51d6e3ad8c649af3108c4074d6d87b2351e10180689a6b170c3214d0d80720fec1ec8ceb8406019a671c57919c313342a84cd18cbe119a666c5290b512dbe0488b6f0345316619c813a893313342b7855087a304cc09d84eb02bd0f3e1d284f907a108be06a803f0121088e32783ce80db01b46bc806d093235b424c822300da333462c8ce1045e2dfc69a4c5998b208bc668842d1b613346066813d00fa011c6754ccd893201b46668cd1045e037c6a34cd1845e) (ReplayFast.packedGroup 6 0xae615c869c9d330ab474c91dda3ba0dea8f3c48b0afd44fe253913ea3cb00a401684d71fb9478e0be817f0a0f013c09145038a062ad4283892aa2431b9c89051e1817a16128efc511158547763af87fea3b7041c09b51d9868a2f728ebc34117b9475626786d8a3a719948ca51d1886a0ee423045038a06144449851cf8cca44e28e6c6eb1591472e1568698a39319941569194a38f08e431a51c5911621442f451c382c205f28e0c34902bd46fe0cf8380a37b199434b51bb878617726e6cdcd0e1146e637486e5143946de2dc866f0c6946d62ad8ab6a367089c1c650d78dde435a8d8c6651d4146b68d68a8ea35f27a44ef850f13a946b62878a84a357122c2c24d77810e023405b80c31aed46864ef89dd8ab62772890c5b90cc645ca562d1a122422b128d4c55b15dd469e8d0892d127a469686a8ae4a3473dbc0be51a195b62bec2848ab8958b2b942818ac2927f16e43318634925b144c282850f125924be497850d0a2a2b12497c92f0a1224fa501c6e90dce280a8cfc46701ce13028cec2ad06f5466e14a8254a333199484342418dfe09028cbd0710e6546567d58f5ca327199c34b519184be1a628c7c6650c661acc399518d95ee156c5764ee3893a1bac33385651dc5462e0e791698dc645a2643c2ad039e321a8b4d1691eb946263e38884967f073c4cf45c78dfe171c36c4b319662156c59f4b1b8ace158c58d420d8da61b24106860ca30f2134383518581ba41aa8c1d1830b32162c1be906f1e01460e74d8f9f1106163c74f8f00a30319bc8af8f411f95285e50b855b14311d763ae8708a2ff198415486b0a2833ef481f4a8da2822a328becaf10ab62bea8bdcae90ab62bca8bcc4b5223545de02c83ca8e6319bc3758730a11b0b7c84644b1896242028b9c3d30a1245ca443c88722c945ce8b9870aa2eb20b44415173911621442f35171839e16cc808d01122c145be0e7916d8b661b94751516b85be1bcc4195169910a1f6c17b86b71d45432e2da90caa2cf41c489c4fa19f423a6a871c2d721c509061058240a2cb1b943845163839e458616f82f6a0af0ecc82b515f8b7219bc319515d83923a8a8adc47f048d4566154827ca2af0ed42e651558cde3f2a8a9c92911413e8616f8fa0a2a31204260514f9f4e0be416f89fca29b1bf4306511386be444a8a5c0c706e945261af8f22a28f00a4015825b01923192899c0c5018e44ca8a2c1611ba5450e0158021024545062ad8a8e85f70b7c17d513f8966032a89ec6db0e761cba89dc4cf005d44e63778732a26f04340b08180a11716e4372908a9df73bec64a51359eba3be464a4f0f9f4e3c3c7ae513384b600b463250e1a1c22272898c51f09fd44be36986c709fd44b6430912b90de1a5a894c6eb0cce1cc2893cb0b0cce2c1256ac6650cde2b525a1c6650cde2d0a892c6650cde2c1a891c5630aca2b62890c5050a1e2ad2860d0c10701447e26886d8a23b3ebc3844ecb8db63b2a88dc73f0b59446616882849e471b6c79151179ba63bec7c0511587a6179a3b2c6650ec9444e165828495af216c56b51119d3e42a2887c6651e3d443602c8468a2170f1c2345093a1263a6a884c855113e1cca87ec3c903e21772870c8871eb9432e3718ea2a15714144985083859a0a12834cf2d18133ecc3994c07980e16442ce8c08a0bf199c7504cf985421a32603cc070b2a33e261bc0db186d414e28990529e331bbc78c4b6f81a22dba1e8c19507a131ae0f48c6a97ef03ec5fb487981a621e2814c0d12195405637590aa9faf0e7482f4f7181c23dc2607c0d7181d252e144894a8cd7034c335416981b605a224dc08709353f3e01b8fce9f8311f47eb4f2b81aa024a677c0d519dd2fbe09f8bee90cb037c4324be788da43825efc19121052f761b28f2a97a3040c8344b8b832e2e2a5e7c0810e321c6c0428bdf1dba2f740418bd11f822f3c80a8be70d9a1b1487e4e1f8c9e387a085c191021540861b1902897971cec810432f823a0cba5c3c63f17950a7614e8b86a20f01440fa4f8d8c2e3e32882c5e510d5440e04080831ba5440624990ff8542032a87ec5e50c1a239287dc48f09ce365287cc55f112d43de00e802b079543d634e8fa50e1943ce06c886aa1e30e6c1ed50ef827232c40af4d6d891a0a84320868a90d735b443550ed904e408a875c493032e160a42dc6670cca2b4a2a5c03310b5042e085854a8937038c24d50e982aa10b402350e78b8e00ba3b2c6e30ec943961d28c8ea1c71d0435850e1873a10da5e9c5f520b92f0e0758bd2837b06f45e1485b819e216a86fc10b0a9e3c6a86ec31b1b6d420e2459082a1b7040c5f250d98ca217242238642a1370d9c39f909a9ef700d47bd468983260dd2343c68701921a2286bc6670e6622743f3884f06221adc2f44f378b663cf43338f36a1ab141c2868afaa1a70134214807ca0871b942d990430e11422e8458708a0c3179483050d18e4e060a867c18918e943362a98c648ecb1d9439850cb807631d2864c7b103f9431e2d2872e9fb73ee43e08fdaa18b0a3440d50c38f42068a860cfaf0e19243629e8166812b09940d7828b121a02541bc87770f562d9c7e781fd05e60c3c1a850bf855a0e0285ec54d08c942ee086818297e32fc43d050b98076034404950b78f1a1e5285ac03b01a20ad23c0c5a50f0142ce3b38064a163))))) (q (q (q (ReplayFast.packedGroup 6 0x4cde02c81f4a66b03fc0915333a4ea00bc08b8306a0e7157c8394ecb8e363b2a998c915265f144c4c7532da482266295ec6df25793d7e2b681671ebe2112995c7190ca23c8a994c66522563fd2993c697205a174a992c23919294c8e1b5838ca223174c888884aa643214444f52f186ba4bc298fc35d03d64bc2226c44d0aa12f868548be11e794c7619a838c9e170cac78552f186560e12896c5b5108e215497885d48c6744b4319531b80b24a7a98cd299235e2d763778b5ca62f151c6d150f3851643ca98ac6ef1dee3c02811c0e12045400602e9000a62700d407980d702ce4b24033531188f64192987c47507420f5a986c40d079d4c2e079818702cd4c2612b8253038a190a607c5930312303a3c5c0350f154c1e1cd83f907794c163208cf8a60716f4322530181b201a297fc7fb06f94bf626484de83f707ec2f452fb839e3cf21abc2e106ad2d3e06b81a1169e019a97cc1c91e793e967d28708a5ef0b8441952f59a2e179469252f388de30da978d1ed039208e413e4f378dd63cda7b8c28d1ee133460528cd0a4c70d94931523186ba48c287ec7430b5940ee32f90fc8937065c24d481d8ca240ea19ec6fb0e760cf49704095819e025211fc23f1039316e06b8c5a911317944449060a5df101401c8066a5db1ed43b68065000a07fa975c15125490b4616882c101954ba61b08392a5cf14cc64f52e5809201f2792c3631e494b8e1b1872ea5c314ac38b4ead8cbe3ab296fcabf0a1e2bda88cc09922314b76029805702f54b6e06280c70d194b66322829d0c1926b67168de71afa26b470152d7810e023423352d5811202342ab51b5a36a2ae288fd26d223d4b4e1b08df0a5a33dbc0bd52cf8b82077410282ed038d4b362e081dd259708140e352c99ebe1da258fc6e3163d181e30386d8a58f0d840c152c58abe16aa671c5510aae338c0c880caa5334a6451152c3830605fc07e8894a583015c0914b2982de04540c04b1b85de3c6a58acb1b162a2ca28eac4cf076d3ac638091d483e707cc7584ffd8b723ff295fc365030605fc08c8ddaa57b0b9c7bb52bb84760d62133c23b04cd317662e87bca573097c1bd4e0f84be32526edc089005d35ce7078d731bb5386e70d8e2d04c235f294fc08d253d4ade11c8358a56b1ef462e8786a56722ec2aa92b1890a1612870c16f21c141062669040a55f0a5414d8644a55b0a5412952ab84760d52954c18d02693cae01f8f2aa54f06dc12c52a5831a040c09952a3831e3c6a950c17f03061f4c3c3529f874e00ba94ed28114a53fbe3718f5d253227e644182df1fdd255e4fc8956a5370ca40c98134a53328642878a0ca4bf1cd4780925ea42f02e490b45458fde21ec2a28356963f1bb458f4eb186ca3ac294bc3650daa1b1c5ee830709fe065408c8132a35746ac2ab529582e6057a348c2a70d214a4e24783eca52305ac0be528f8dde39fa946c44508c1484e9098af096bb45845ae8e7ea51705b42a952898476494a758ceb124ea4a1e08c8306a50b00d40335283908618d2497c3a524e924b6496892ea503143c522527f9c6637ac12f8e20a4fb041c36c527ba4da0ca24fcc9cb047627e288fc701223d49e6324868104a549de08c802ea4eb0ba4175802ea4db0bb49365273862e1b62938c12702563c6a937c4f109ca1b62936c2ef005d0e560b98394a4bb24ac2898ab8962b159458a5123a24649728efc93d23be2bea935c16f0aad492e2be858502da05f226ed24b1531134638084d105de1b62262c4c50ace1372934c55f210d499e0528464a4cb34ac2a58d7ca4c7047418652618dae0ca28d6d1ad1531497e3758a34a4bb2b6c2b38ae6a4b705b42ab5259949e159c52852578fce227207fc0ff02021b6292ac19102fd494e77d8f80a4a3400c7ae524f81fa05fa828c0cb01324142870c4d50aa5421e8709086857b0af41c9524d8a1a24ea925ca8b0a1a249a3adc75b08c9492648d851513a9491e4c185151229491655f85151271490e28a8930a447008c91152419316143448a523f931614244c14ad9950a14245454ab795b2142455b523d95ca24f42858ac28eff1dfc27f5239847248e291dc2650a952c7e3758b1ea47310d431c5237817602e41ba5235874a0fba919c5b50c6548a62b39228a4630cfc6f8522f855a48aa916d205060948ae3328fab1e0d48a626284de9d4b14a475252278a363f7a912c45d0b59488e00d8123201944563319114a4433ec4251512b897a44aa90fc73f0b5d487615691968eb7122c3ad521b86860e42837d06f0e65486665f8824a42f02f42c35215895e113a909c4c515c9484625b84a90195483e2828adc85931d041648396a41b1bf436c90e78b8a439a905c5c7005d48268709198a12b1b8c84a438b87161752903c505131548160ed81e9005d480e0e48edaa4030d246f851ff87d218328fec4cf1eed47ee3378b088f971f2c74951f981c22b428fbc8030ee50e2e423838aa03f407c3864fdb85123f6a846c6e9211947d6383901f909a3fd2436d01f10d947ce3329166a0e30ab483851f18142060a8f7c665221131c602a8c70a37f2f847fa4f41a3da3d0439b4ff98a4a3fe285fc2ad237d2c4e3fd90be8ac7158c2b28b12931b156c4c65109a21247b226bc02d0052135a8f6c5b50c691f2e3e58ff4a3d702840bf47cb8f96214a8f4c1cf2055) (ReplayFast.packedGroup 6 0x1b74316822d044208cc60c85d10dba1cac39486df15ba276c0e78f511315174602085df0a0232441fc84031926326c6188c6f173a017c0d7828b273207fc3d88f43084620345d28453192e1264042839d003203cc7998bd4813301ac04c823519210266035878b1fde04f436e86db0dbe2ad456189d5157645a40e685d105ea08d431682210466177c618812d18de283414586e903fe1c243d887b5110a20fc43d85190ab603dc1cf875680d704f43eb8fef0f161d344538b5b013206d4035876d107e0ce436e872b0db61ca436f822b158627545428abb141a146437487092316221444789830fde20048ac9280836b101c2048cc681331e2c3eb88a716b63fbc09e86dd0db62ffc04c84070c5a17f42fa822b0462177c61c8cd3183a31dc83183711ef5026609e87d71fde1e2c3a6806b0eda20fc3b38f6517fe120c45386dd0e561b6c394862d0bfa17d411582310bbe06d46168ac1150a14641568589013106d636e86db199e07fc10081b5035e2b0c8098aba999f0a4c1458c8897ff1e2c3eb88a716b63fbc3a6813d0dba1b6c98a806b0ece3d547b2862d043e08ac11885df17fe30f460f8c79198706bc62dc28b03fd2ffe87883dd07b630e4059801703fd2d6e5ff8b5a980f1da421190b897ff1cac22d90ba96b704f46038b5b08124e7422a92f317fd2d6e09e8fef0e9a0ee46038b5b0ed2108c66d8401045608c46128c7f1a1e20345d84c07821a1cac9c98c0580a6060a5fdc46f093d2d6e0358065081210040678cdb1982116c5d548a7821a14040af47d78f1620143eb8b7116f22d8c7f786dd0db618b42ef874d027a140419c821f04622d945b6805f051606bc0ff87b10f6a1ee4211883f1f9a229c5fd840317022d6c4068b5696b7120c39180e70982114c5be8085073a1d2c0798b5b271a3dba5fdc6dd0db618b42fa8b8d16da1cac39486df15822ad456189d51576146434a83e9231616245c080999306026426048a796f22dec98a90f08faf20145b18fef0f161b7436d862d0bbe2dc410f823116ca2db414581af03fe1ec43dc84231f9a20345ab80530fae30145bd480584562dc23ebc7d707f20ff45bc845b17011f5e36e90f107b62de41cc83ca8e9b1b7436d8031000a00d401d804300822de45ab8b630c5a301422a8215044e177c22d8b7b16fa2d945b68b8108ea0a2c1fe874d07b91e2e03d8501027a04340af8339114e4e7410f822b04621e2c30d87d7100a10cc1fa8d0e97f3073476448058a021c8c2d78411273e4e6c5fc8c1d199e20140c48c5a8faf1b6c28087230b5e04340af86df077210cc9cf880514322bec4ef91b90fae294a402c501180e33cc601478b87ea039c20b8421100a010c3c5480596f22fe461c8c771982035c145910519a61dac654478b900a2dec5fd806b01ae1da43c58807002a0ef2402c39b08a60ef4661880500d63d549878b7c99871d9c3b48f55100e4c1c660930f19854c1e98383bd073a335a687cbff08aa4bcc5b68b8116fa2dec687859d08de3b0498752f3806a01ac3b38f5525e64c3c66d859d08da30da979ccd719ca16749794bff97f62d7c01a806b0ece3d54987845517fd4e7e36084f91daa3dbc9a2855699e7164c2ce8cf2a73b1cac85d539b88222de2977c0db25dd44462d99110a7331c8c2bb85aaa6331c8c0cb85aaa62b4c546608c91080208d45bc531587f2101c649823516f53fbe7f785010e46411a7f7c6290db62b1428086bd0e461ca436f86c1025a4e6c7f7931509fe120c24886b1059e4e6498c53158abe4c527f7c6db158a04b436f8fef235d4e6e30b939b1afe3ba436d8ac5025a1b7c8d7872908ce4c647f780a527314c5636d9314a7371b0436d8ac50d7a140427f855f025a4c5694c86db0dbe46bc16f9314a7331b7c36d91af0dba26640e78b02a72f143c5795395809a1eba9c9c6dd0f5d4e4639185ab0b5e15dc256538f95ea144c49b47d785be1cac3eb831302c21f943f78356a71b13e42d5538b821a1cac806538980864c1a3c1c0e10f054e1e170823b06b546fe8df8f10a70b194c9c1c5c30c8937362dc86631b994e061a58dc4a2b33a5c1bd823922b1026604c8284a25b0aa489647cb84761f2a9bfc4e716ed0ece1d9854918c94df607f802ea6f70d941c2537981b23f8a88fd11f005d4276249848b1a69343e06c80dd01c2343a0eac0d9051206c401b825f056642740ea4fed9fda3f8a9bbc71b0e5d4dd63328634a6e72b448f6536389264d8a352c6a51ad94dc62399022a6df1ec4211880ca6db03f40808552a6d70cb41c2467d8cfa34d29b4c72b02f949863649260a20b11f48825367819e01a29b2c48307e11fb63f68e96911306cc23e88889f4b3e9434e5363854e1a329b0cfdd04a52fc65f881aaa6bf3f745df4fed9fda0aca9aec40d21c94d6e1d0847507b14d660198066a6af041c09d5355886a15429a9c19502714d46192831d07191e0e146878295a306c412f8ad08cd718c4335534f8bbe06bc0ff480b90161df29a6c3670ca644f29a5c73b0b5d3ade0ca8eb69903037c64052a982064aa29a4c04902454d1e09c81370172007403e534589120eb41f9534380220f649a0c013002e21d265ac3fd19694c0e3279302862b017c18a533f808e08da5b5c65916d54cf607d8136a677064c09c507981b241e4034520186c2480299cc46d0941)) (q (ReplayFast.packedGroup 6 0x35dc67f815f063a0c7c18b8d51015a35746d08371882e323a056c0ad016611ac200847508fa357c6b3808d01960a846a981b303fa0dc47f3407788d60234237847108e635746b28d67075a0fac03b8cc49ef324647bc509f832a04d20aec28b08de018407080bd092612346b28d5f010a35340c485951036208c5fd83f707fa356c6b1815d21a541be0aa8d62a0a3036c034503784be0ada811c31d1aad404e0aa878e8767122c1d94fff8106427a7f7c18503123594242859f09d616127e0c2010eb23d9400190b29f273d4478a4f7b8bca11f47cb8b6707b23d5e00b906082bb05746ab4f5181c20a4c1ff910490b3097c42c4f3788a2356a78accff045308a46ab4ef986da355a75dcd55051a03841ff91051aa23aec1088d569d7735541ff846f01c2353c01b80690ee21fdc8114e8b843e355a6efc19319d604e409984eb003a358c1fe84011ac22f0c67f4ceb9aae22260a9815719fe10046b1436d9a9a06140c381891a9635946ac92a511123544151834906d922267b784f921ba354c6ae92a502a633fc0ab8d630802136409e88891ace0a9c1bb488991123f040038cea9b8b08d46ab4d7782a6355a6a4c0e108e61a5425145ed8be617b26a0c41117a5346e68d8d4107fe3a2a68dc3f707f63522689d1df24ba145428789328f6b144c57944ed8cb20b3c3da44e389da138c36c467581c219d2688d3311331343e27e86d89a0b13347044d0382ae2dc21d1c3a319e1340699c8631104a32fc21c4cf381b610242528ffb00cd3186029939298b30e9c1e545838b06401c0654bff81d64b925fcc6ed23992f5600f8b9d805a0f2a5adc05717312bee62c815e95cb3a6c77c8e96920b170c67647c581c22b42133c26704764a0c3e248f79976191a2b2c8f70aca2412498c65b1aee0f1496b48ef91de24c4680825f1a0924c613082631a25243e3a08dde908b243c422464b81860304046808b0c95243e65f8436919f0d7c6e248b7916e243c11d88ce91df340c68882651a3523a67ff8cba91cb3ba46b4846491c700b401582f0914f078c931483b850631841424833a30e40fa088c367022120b62348465077210d481b47d7888215c42a842238116023411147b586c6078c13e478ba0de0df23abc7230a3e16ba3a6c6dd0d7e1af436d862d043618323a4c6db161d1ade1ff8c1e8ba31b7436d820b0c59145e306862c8a2312342a843a387fe337a1c0c0db01b231fa17ac6e905c71d248b042038d6e0bda088c2d10725043e101930e80d701ac28086dd0db61b7c087891b13b627a44f0851513aa18a430d89e70222278a087c2f5021e01ac36e872b0db61ca41c08935127a143c495861b126e462c8b682e312290e0608781410286144c5f986db0dba2c0c17a872b0e5208d41158b63039e3d444cc42f5821e01ac36e86db0e520aa417a83a3028214442898ac316062c3c30d8b090b66145c4cc82cb15320e0415c87fb092e12f42e980a51e29145e0e78f3d097a21bc2cb869c874701ac08782f50dba1b6c49a893d1276143c495861b126e0aa48c59165122a222c44782cb0ebe2004493869d0b3a0e0217ac6dd0db60b3c17a8935127a462c48a42f58db6144428986291585043e03586dd0db6043c4998afb15e6050428a925d0c362bd417a82a922ca221444784bd10020e0454782cb25f64cc217ac10f00d61b6c57d89330dba2bcc8c5932f021a1cac39480a505020604142823902c2072488b8a52821f01ac086810f05ea1b6c49e86dd126a1cac8c58f5712290bd6035810d0282050c17a804716bd0bd6395818105ea0c3c95242f58e56060417a823521b62dd217acb71174a08cc116822118de306405a8c3085c707247a8410f80d6140436e86db0c52043c4988935127a24ec30d8937022316cc2e88f5c821f050408781110c362b7a088c06b0db62b9436e8add231649048b2888f1002044415482cb07021372088c6dd15ba1b6c572916d039201ac8c592410e561ca47a8410f8c3618a41fa82e305ea1b8c7ae88830fc6043c73f8a1c821f3d744418e9f0a021b74391810f16024b14894410f9eba044408785010b66174447488eb0f150bd6088810f0dba1b6c4788b03161e145c5848a2311de20e417a8747039a07e479b42f58b661bac33382f50ba6212c416916b0746179a171c6290db6186c088810f07ea1b743a688f116062c3c28b8b0911de20ec171874b22220bd62d986eb07360e7c80a8857097a21ec17a8f3c85c71b6c36e8b0305c62fe23a6c5010c3618a436e86bd0e461b047ae88831d3e1d3457e8b012252157c27f84170b4d1d36280938b0c52186c088810f07ea1afc395872923161d34472899311c61e2c2da8b0522d207243ab864504fa19242468eba8f173d7444284bd11061b8c2e98ea305ea0734419839f1dcd1d367ae888b10a21b8c35f87290b6617444cb874d079a179c3309125161619143abc24d27211d367ae88831d3e1afc35e87290d8213fc098855f0aea15bc84387310cc22c2c322824d20a117464418e9f1116214435e86c1202a44a41e6855f09fd02660e78ec880d701ac1a4872b0e46026411983968133140408691c080d701ac3c5806f01324e4c36e83cb074e08d41cc8fef0db618b411682210466177c60c8c3118de324c64b81af051611d40ff8f9307bd026603582350db61e2c7f7806b0132) (q (ReplayFast.packedGroup 6 0xde41878b8b1ab1054e6ab927b1f8635546ab8d4d25061a8c997805f051608d41158cff1a9e06bc5c18d63028a2fb47f1830f0ece3d940ff81530bbe356443f8be31aca354c3058d6d1abd2e0e1458d4d25061a8c243842b0982017c083932f17262e440ab8133026a2e0c18b84e51aa617b41508c529a1f16640d44cd9880e10046ad8d5d0bea35fa63ec5df08a243c25c1c083020e4cbc7e881331aca0c3c3028189170531b61d28d4098a71a2c80b80ca975b194c14246919e36352a305c1891fa5181623d8d5d082e4c1a301c0ed19b118062ef92ec84531794008c01126820f7a10bc21700d108769808217800a07f2083c217020e359c0a9c2a71ab1041e10b81071aaa0a646ac4107820e354410b82a31ab1041e941821d042e03240818d4b010200ac1148d6508fe041c67f86011aba054c2ef841f07d9054e94181528c034a0c2f28153a0d6054a083c21d00be040c6a5808123be3e6c7cb8fa91e864cbc0838d5d0bca41843ac8017000a0c3c1ef8bad1e51041e10e81031a9602048ef82170192041c082802b17262e441f983f51da10fce63690010bbe00e49c54229805608a4239847d1ac2357427c837084534a0c940821d00be040c6a5808123be3e6c10b80c900564cbc1148d5d0bca3dec3ac8401061e355c6b1888918a508a627c83f307d6177c1fa8c6c843b040c9d08d4a842f35341148d670c02040c6a581870102477c011932f042e032c066821d1aa2017c80487f70c0a35743018d5f0452359c015860b0bbe199c9a283ed09f20fd420b8d6510ca3582305c21d1aa2040c6a5808123be008c9978217019603346878d588c0b08a46b38023265e085c06580cd1ab208746a881031a9602048ef85e508fa35340c38d0e8c074cbc6ac8603025e0dda301c6031aba08a46b38479086a008c9978217019603346ac821d1aa2040c6a5810723be00ac1f985df1d7631f46b246038452359c10e8d510bca377a114c023265e085c06580cd1ab208746a8805f0206352c0408107020a477c0158b9317221a443178f571abe181411486030db218fc1bb8d53061e04bc0d9826d0f622d9c4338cbf1f3609240b1860a84534cbc1148d588c0b2e445c9932f020a041c6ac86911eae357c2ef86051bbe35727abc63d04521b62348c2171ab2041c0828b93172217b43484ddf80464cbc10b80cb019a356410e8d510206352c8ef84751d7635949d080810eb24d0c1878dde9d7702040c58d0fa00a1d62305c62f0b8610f48e683a11ab90db631e90cc84530c9c1bb4217843a35441b682291aa611ac02f81031a9602048ef82171aba123c24484911aca357c6b3818b0a8e18c480488210c15085e6878d61043a35441b682291aa611ac02f81031a9602048ef8ebb1ace124c2468d651abe062c2a382169d7706cc23581031a96477c00e90610bca1ee47ff8fcd03163aec6b283a10916357a687c36d0452354c23580bd1ab208746a881031a96477c01184830ed612146ae8d671aca17940c58ffe86db371467f80d91fd908a66ac82291aae0c6c1b6422988d608746a8805f0206352c04091df003a3ea47cd90091e863e5c41082291ace343c24484811aba35842f28f571d7711ac05e83d910be0fd41fe8cff20de01f2687c1031a9608746a8802904b6357c235808123be017c80488210c5e182c2a38d65091e35741d084388c1711ac21d422988d600a42488493091a35746b28d5f0a8e0e84114460397262e443018d6508f611dc6ae8d5f239a4e6c68746038c0635742378d6109721a3a301c4f9239918060158023265e11fc239847d1aca35846ae913f09f2323a10ed023020e04140148b931722083c10e8d5d0c06182c36c421d97222e4c08381050052083c3008d670206352c8ef9241043a33fc85990dd031635942428d6104363aea114c229087943765c88b930c02087467f8d6708fa0184040939d21b949069208023265e032c0668b911726041c0828029041e18046b3847d00c2040c6a5808123be4e749d090dda1ba3ca29d0c1871a994e765c88b93265e04f409c86fd0be21b628efc28723be359c014939d274217dc10745498b0e15242a68e5ea743408c9ce51dfa3be4e729cfc6511a69181e1ff92808c031804303539d9aa20a3c6a98d590526359c1438029265e2e4c5c8837704b60bbc31f832724f94e6e246863d1fa94e6618e836c986f1dc43fb88688d4b062435245c7807230da106c2ed041a171a65ac46f1969336614d8cd8a727035c0a280669b2b13bc6ca5391804201f29c6c0db25014e2e6bf8d5aa6630fdc62a530788f64c1c6ae532f83263562983c47f08ee359c6af83ad17a54bee35484c0a5e73f7412d528381b24a02878d0f11ab54a066e28cfea4f7087c6a8525d89de14ca920c21d19fd42ce06c90b2a3bf0a3485951cd89220fca8b5c1930275437601b8608a17711b41ce8438a167086c6aa421d843a355a7f6cd551f8708c46ab4d77820a49f25f1c28904be2f8c7f64afb89b204ea352c4711f8518266ab82111a9d08a6317825a82a708a46a740ad9ada1a9435180ee80e301c418f807782ae355a038c15500e202b46b0407182a604b4237846d08e635746af8d67011a0eb49a28b7700ee1bfc304807124f50c7e0af831d86363562056c12d024a04a405680eb15f502b60968129027a0c3c6b18b931722) (ReplayFast.packedGroup 6 0x183c57944b187b61bf43088b1687b71b8480783530dfa0f6c25844f1877210d466844b1931e0d9c2589123112d12c656d87ef0fb61b2452984b1126613c44ef8fa706ae04340b085530aae122c92544f18d964762258c2e50a1a3fca1edc7ef0fb60d4c37e916313be0f6c18f8af7087742b452943db95b61b2c57383f30a1a0f6a1f9c6e11e0e220c41a922887b7476449943719e5a0584718909486a71bfc50c4323877212c218fc6510dfa1b2472f8e0902da42742c2431d832e161218cc44919d90c5e32f926684cf198c2dc826684930d846f1421d81ba13c2108c04906a5070614d86a905b5041e06f8d1880ef0d747854071873a3e5200bc6870d1e1234324401388864e7a008c07100220b540388c7b1ab1004603b80111aba13bc6b18d55038235441458dc519fe01c40668017081235840098d4d063a1e8c0a28600802f371467f8d550382354410e87a1002701dc0088d5d09f235942778d631b8a33fc03880cd1a9a05140c485930352355c1bc8d59063648da008cd5503823544145807709b200443b38f551eca004c0838be303fe005c1ed41079b8a03bc038401380221d9c6aa81c11aa20a2c03b84d91b8a33fc1ff84011ac2358c5f184eb00263592008cdc519fe01c40668107265e0044099813d19d63f9a008cdc519fe35540e08d5100ee136403880cd016e041c5c98b910e0200446b284f509d6358c200832300d23f9c6a78039062e06ec7bc8d5a80230a2c23d831900e203346e28cff00ba00445f18d6107fe08420e0c107265e0704811813284232e8c00187ac838301dc03880bb17262e4409682111aba13dc27e81c10bfa083a108c13d00e203346e28cff04221d9c7f18608842301dc09e8d5509b201c46e28cff1eaa355c44480ef261e357c63e8210802711ec7aa8071019a371467f805d07be004c18c881a80ef041c997813500ee041c997813b026a371418f42298a0a2a2a058c2a901dd01c67f69283170601c2056c827093d01c60388d53265e02b47c28d58815b371467f805d1fda4a0c7458d51051602c46ae84891abe123c6b28fd30f9a02b46b084911ace1a5415d837900e2354c9978def1ab101c60568d6100e202c46ae8fed1d1635441458dc519fe4a0c02e932f01063ffc7cd85df168a058c6ad83a5045241741f68d6701921e0c1bc8c171ab108a66e28cff1fda3a2c6a883f50439058e01c840520a102b605680b11aba120c6e28cff1fda3a2c6a89283265e35647c28d5302c6177c75c8d5b007208a440f8b4516ce0194435826c84531d3c0588d5d0906058c2ef83ed07320dc46af8d67265e35647c28d530c6201c421c416386e2357c6b380b11aba120c99782291ab23e146a986311d1635440d980711fda0a2c083890b0f62219c65f8249087614e40b1869084530dc46af80850eb23fb47458d5105164a0c1b88d5f010a371467f80710162357424183f30e9e177c9b2831d04511d660388fed1d1635441458dc519fe4a0c02e8107265e21d43ac8005061e2ecc794474f8162105c6ae437186e2356218bc107265e04f409983171aad0dc60588d5d075a120c6e28cff1fda3a2c6a8932f1f0a354c20b83711dd2177c228890b1ab63d9401c87672602101c114c4ef1ac505762fa8fc880e302c46ae8107265e01c40ae813480e302c46ae8107265e01c409d815d89f23594238847f0e9e3582058c107265e0574058822909b204d4038813a90d70c3c083932f176505767458d5102ba35845f18dc519fe3fb41458bed250621ac2008d631fde35325f6ce8b1aa205746b08be31fda0a2c6e28cff2506041c997822909b204ec09a830f027a3f025f1c5e50e9d08a6114847517c6357a114c15d1ac23fb47458d5105164a0c114874e97c705746b08dc519fe2f8c1fd8f3697c705746b08fed1d1635441458dc519fe4a0c882874f815a359a0aec3cd1fda3a2c6a88dc519fe4cbc7a8815d1ace1d3c6a9808b21fd1d3e7458d510366020c2378dc519fe0ffc7f6828b25060174083932f17c6206c5d1876709b21d3c7f34be388de371467f83ff1fda3a2c6a8828b2506041c9978be303fa1ee47b2876726023f9c003813d026a13646ce4be39fda4a0c1878ef897074e646ab4afb851240da3d6c3ff20a1181e3d6876e8c0b032c01383ec89e30a347cd421788de0fdc611415d9aba354410b8d4f02ba359c7a89280842f0a2c030938d08d6041c9978f931ace12342498d5f1aca02141d0860706323ea440d8f9b1e861d9c7cb83d715f60c3c10b8f1482bb0a2c2468d5f092635943038085271a11ac0ae8cff006e400418cc1891a9908466ac80bb0422353c066932f06323a545f18d52864700dc161c0cd00d106fe0df8323041d08761459283020e4cbc5a28b671fce0b0c10e431d8802101c6ae8eb91ab5054e2de85dc815b121c3518fc31aaa4a0c6ab8d4d02a602ec0758cff00ba087c6a8828b0456353c18e8d63028a33643028fe70d161d9c3178bcd1ee6354c6ac80ad10fe357c3058d64863b03ac67f8d4f01761a8c2438107265e2e4c5c8842b0e2a0c742ef868b0c5a16f40ab8135026613942789272863b06bc1459283020e4cbc0ff8f650ece3f8c18e8bb28c0b17d46ae85df02a603ac67f8fc31aaa121c6ab821f1aa20a2c6a69283028a33647f392ed21e61d9c3d180b10c0a3d946878d650402)))) (q (q (ReplayFast.packedGroup 6 0x1e0e5738782a4371354269802ea43311cc34a84a4a417437455a41a7834e1e1a568c6e50cc645946e6916d1e92222c568875f01c21a5a6e6c6e51b993a763728f48851f3a7458741b383660a3c12251e7a6164b248c3440f881e3ba28efc6530b96093c3224d79853a2ee4194422fa08235e41175101811644025cac0811729477605c80c70981400e8018706a39b0cd484f51c380924df28d2c9a9136a2f844d7519387824a328c3c03501ae04fc032515381060a247cd513b81da130210bce6b1bce398c72a82171c053d8e1968f62a257454c8545129849e172c965511980ea08da87fc449273d43ce6a9860ca1e3172c0e34d9d9b3a0df2876c72711364b1478950e58dd20b941574faf86fa3ebc7ae50dd8d0a34d2651c059194543560ec81e5005d26de4e08f2d136d42f63f7835aa167390471386951c8942ae170902aa10f0cec7f0508583922ce283fc6cb0d861b4436b92f2a0f704148b54d43830e350a6afc1871abd41be1af9380921b062c486506b86c24462825c47520fd3f0e35f8fc29de703b4779504188de4cc2108c1590421070607681c0914f0d1445350378e324d325b5c0cf26b10b4e1698b6aa04700cc9b3501b891a4c12807c4db262119f6326867c9e670634799500981ba43b2671c4cd19c54016789925e85df0bbc93e4fff8c9a49e27fbc6e722e53db60698f6c9fdf1c849504bf7803a2fda7f6c71b20813c16285923c9d131d0c8254e8796ee43942324e4d8c86192424890fe903f153440f4d4980aa3c126a1c0d1034534fe23b859517ce486443448758b5e217e3928460842f217c10b8d7c90bf06bc8308f650ece00f43d68d2b26de08cc7164217835e41843dc8fcd0bca085c726885f08aa397242fc1af20c21ee42f28d3f16ce1f443fb829308fa0e8442f8e2d01c23dc46a488750336372269fc1af20c21ee47e685e500fe02146be8e5d08a6398c10b84551c99217e2f290630f723f3442f82331a5534f60c78f849a370e0c1c3872e91230a4c448474f8e9e346c20083fd07f234fa3a7c74f1a7a101c2018d429a7b3a1c2048d3c8e9f1d3c7444fd3a0f6394a7e1c6c70daa1b3468c4dc58e7a37127e0c42f085242027dbc2ab0cd21a627d5c2a90d3b125c34e4fa982ee11927cecfb725453e561b087d29f270cdc3ac4f8f85ca1bd27abc135067a04ea7a2c74306c23d143ac4f51895e11827a4cfab0e113cee249868c9e6f04348e14f2986661d62746c3f71d193c5696182849e17199c375886c9d1b16cc2f3474f8e9e3a325cec059173a07d277fc3cb00a6119277ecefd16a619bc5aa4efd8cca199c5a84ef98cb611141e184669de7121c97d489188fa17944484ebb99c6112c0658e8b8af64a2a718c10505e1384629884bb0a652b6e2d991292642405255cc665225640fa55ac6490c8624ce150868e90db21b434b450b8a161424921450b9256143455a45038a062ae4499850b15b52f6e0418bda9bdf015c1e54de391c636826efc0fb0efd37569b380cf1f1d0e16151820e86630cc41c24dc586ba0d0c18286cb0e2d367677f83109aff199c8ca41538c9e054a443c2e510f51b8637089830c56266430d89930cce221c2c89086910f464c44388708dc3143c24e89990c32188c4c989910b66199c34b86e110e20fe442790148b17225c2c5858f1ba9359e23784a0901700fc1de880b0125080e0e784bd0fb6080c2ea4d658b621acc80d86449ac70c643698e5e92533c1c84a888f0b1e24a2556d0031e0d1d5e2928fe08d3f13ac95442c989260a9c0cb8d631ace0d8434f8089155a0b2234fc69f0e461ca436f8d65054e065c6b18d6706c2060c07e8089092635fc3ab8bdf1976119c2328db7258203b419a83968eaf1b7439187290dbe484491387571aae11a26bfc089032e0c7490b921121791a7e15381970d3e0dda3e9c2d5072d1a7e15381971ac6359c1b081830fa635fc3a0869e9aff0a9c0cb8d631ace0d840c1810b0fa621fc19085ec9acf0a9c0cb83729acb065c1538cc50112358e78683729ac305047c34d5f827e4c4a6aec4eb26a5356e39e835d243501c623c80709ab30d9489e4d5780ae450c1e54d55811e09846b94d539b420faa6a8c1210232439a6a7c0571101353602988809a9719948f6456d88ee164c2b64c818282320479d8f869a8b11dc7ce4d4180ba0a2c794493f847624fa080c101227518d631a8ff706a916fe17392bd24150f6e2df81ef07b534666d083ee9a1f1cfc5f14cff8c9211541414ceb8ae64a2a66cc651210931f68c385d698a700b4129825905424362611c5cb06311e5e01f80d10f2d305e1a2926297db195c7594be38e323bca5d9d1611dfa44e233fc6810cfd2e8e1b1927506152e4e1ae92f100aa3c2a5c8c10d20d92e0e11c8354828f1c340a3876111192c9e8ee869889fb197c27e4b1786c6078c9b54ae7a1aa46942898ada92171c94396838e911312bc234486b8ac62c9a3c1c7831279207e0c891e68f9b064478d4783a15624ca3acc7431c211d3e68d84051a891bde2e185bd0c59069e38c9363034d1b862d993268d230a3c7ff460981da3b12300c1610aae10d48c044fd8dbe4b8a258c6630d2d0fce7a4837287b719742ee43718cc24c0a1a9c4b107b613f41f983530c222c8a1a9c3db09fa3d7444287ef06a61b24308837114d913f637e86f7158a) (ReplayFast.packedGroup 6 0x39d428580c903923c1c8879095110a157c25e8553219a1754036853b16591a4617386ff065a082c194819307e63eec63d83730d22030448f48c18e362304266920c923f0b9c36f812f23fa4812348c32d1cea4b9411b426b84d61a44a1891d8922f04748d1469da736305a348c26b0c36177c49687051e321a7437189170e0e223c400910f14121a4448bc5090a2a249448f89171282250c172823b0cca16d431a492d84d6186c49686e30e0e220c3f1888510c2377c50f8a1b2456352c8fa825f12b5377e8878ae084d709ac6ef91d906ba385a8ecc6e323622a544ca911da23a467270bcf9f1c2e064c7a74ddf84d6186c3828f190bbe377c8ec869d867e1a728eccf07111e200434890bf141328244b250bfa85e256a348d10f0d21377e28a924727ea491448e892304761ba48f7426b8c361c1478c8ddf068a42fc1b291d9023a305c175900d03924814135844519c208b41e850bf8e0a143c94e929925be19945799399131d377e37e861b0e0a14dc85f833f2016502c01683e71bbd42fe1b2861b0e0a14dc68986fd1e4e42fc26693ab05d2503c1f3927723e249d29d5c71b06ca3c9c36f86d91aa24eaaa1cd2110b5950de2608462a86b0d94943518983d2015c18650bf942e26343748707110a223c3f78801231a42b451e8923217e294a135d42b0306285c4c6808f0dd209ac8c48706a86714042d78782a8630474a134a09a33a2822348ca590d222a52a17d1c9140150b64b58f8f131550ae4c6918d04762946528855b14a52b8652c8f8f15c1480e2d886d524061752a14cfe708da09e2999c34524ea4ccaa13c361234550963f186f49d4f0d147534ddfa81e0cfc76d8e6f03d2377a999d333005248b2a0ed41d1615508e2b78f20a8430cfc7a2541f832e3d3aa0ec997215a296a926d24d15c5506e50c85131239506650c85051429505e1af82cb1f3d5056243868ca8273e048b089fca3cf151c8f3540794aa286c57f90ad13211ed637294068cab1ed449a42498caa1b741245411839e494aa05d40d03d2076ca05510b8142442a6efc1011bbd503e36b82eb0efd50361b28d87061a048493a540b86ca49dc93a8306a81325e451e90ad1529501e37386e9144950160f39266a80707ac60b5401832216128a7c10d229d4ffe3718732a7fb4b6c1bb53fb88b63fbc75453f98a122b729fbc36f1c852b9611d8ae4a7eb145449a509f81f6427a8e6c0bd05b526364c6898ea09f4734194463784764e1c82786369d531d0c75453f38cde3c7a9f8d21b0aa14fbe0f5936aa7db2be4289893aa7d707b40ee802ea6ab157c9aa4eb386ca3aca9f4d2771ec5134636e87190b7a1342114c229151d4f9e6958d99027e372225cc4b90956032a9f2cef501fd383e783888f100222143f78aad1c1e0dea9f1cadf0a1a24da9f0c55b15d53a2e2668e8aa6134c2432351e181724782907d20f15e54a1e173831b250e04d26a6c4611a9a11929efc91b0a1a276a9eec4831aa54f6e3e882b6a7b3065c0654c85990a3e029ebc07701f64f52177c2ef25354f5690292f0a2ff44e48bf837a98b312d493383172102016462c469d8dc63d14487850105521c1c84a888b0abe1d7c34e90fca7a7133c90653d186923d127cfc3491f3d4f3e0f19266a79b07245d953cb839249e2790d2a51e4106ae28081aaa78b1f6c8b150478e7e4f142809046a79305849e3c3671b7d4f1684a93c38abe45e29e0c23b22114efe11d8d4aa5d31d0c9744f9f8e860e5a78cd3bd15851a4617286e31e3e3a6c7cf88851106223c78c81890fde1f8c400847f1d2e0c441bd80dd0d214ef652286e3141a39ee1728e7aa25b199489653bb91363c42853c4530b513d168058f45214d4ee608e939c835706ac44b53b783c64ae29dac6830d0a032a9cecf3302f934d69ce8d34a7673f7412c53b1847647b29d7c84b108647b2121c2bf04854eb617091e89f573eac840501fa03e2792998c36726614eae952817ca1e71b4c36b90f2a753063c2d6845d11a54e9e0c7817ca74b355c0c142c785aa0b1a9d1c1c925054e8611386b0a73b2ddc306539b83923fd29ccc2e50b6a08ec31a538d86f64e2e11c82a905014e060e49112a6fb0d8466453678fbe211c79e52d98b864b629acc36126554d36084817ca687197c8a44db1892e36c29a0c1c9182d1f263e488471d26175411c85b10c894cc632f80a5050544b63af912d0d3136c621a8db0a65f4abc07282daa64f3bfc772532190de472a226d21b089a00ba989cb8f0db10dc611c8370a6230d241c653078ca61cba93bc12124ed4c1607d81349aef35dc09a51158b72445297dc7430b5d051e28681469c2f0d0470b490f8e860d841cb41ab8abe429a0d2c657121d02a60d580a903494bb633191caa5c73d943b39300a59311bc1eb52c585be1bbc77b9138a57b08ac95cc23124cd4a8695c8e96a5031b949405283859e499a940c6631e9149f644287db24f72e4443e52798552499a939c65d22b1499e1b380a50cbe0a1292fc15b20d947162d991c4a49733643698e08a487085428b52418c8619241509360a0ff0a7c83f5207a40e263a635c02b1ec631ac9b5523d83061cb42344a6d967a08ec53652378e46169a914c7230e560e5a6b7c25f1add447e65f8070a01302fc1b943dd88fa0f727d8c47320113ac6236849f1f620242573ceb1223d)) (q (ReplayFast.packedGroup 6 0x49d20a3c6e9028e1c1c44187e305ba0eec94789e087771ba438388830fc6221443087ef0fb612f426c903f1fea00644a890ad138900668b1801886132a444bc9163139d0b763748707110a1f6c0fe82dc803301146e785b50dd20b7c43e81cd211a0c541cf80f700321d4c3e084cb0a7e15049198db91e5a0a447dc42dda4f627820fec6e91411052e16786592105051e0a58147143d052e0a5806d0f6a051c38388830fc62b820fdc4af0b51052e0a3870506a2052c38285330d1624e20a5c625028e052c4f285b715fd052e0a38a1f028e052638688850fb641ea0a3c3090292051c0fd806d0f6a1c1c445875f03fa0b7431086e70f6a1c1c445875f02960eec519922f12c50eee2dc86b885bb07f416e81fa83fb07ec03681470292137c25893bd0f6a1c1c44188351116214444284bd1186231450a8a1b143a256c8fa85b507763fdc1e981d1039619cc2f581fd0f621d2c26484e08dcf283c4ac92ed1425137e5068a15143a448451043d59376286c8c5895a85bb23b40f592b883f71c140a4853306a24fda0a3c3091d36220c3f1888b0ebe05241ea806d09be07ec16e8f8f028e295c2dc91251fed051e55e81471581137e31083d509be01b474d88830fc622143f78149277a50b48568a5514ae293c2da86b98cde3fda26fc3d50963078c94143d582921c141a883d5221e1c14299868b12750f560a486210e0a0d441ea8e9b11061f8c44288610fde1ba41e6942d215a462c4e243d58e0a14cc34589348297289c51292ed12b90526184814b00da052450e87b50e0e222c3af862914424bb4866895a829705240a58a14879b47d42da89431065052e37381491376052c3128a1a82971c34442886123ea16d4419918b03920ee4496895a82930c2474d888b0ebe05240a5806d0c5207ee5718adf25da373494081fb1315052e0a48e9b110a21843ed89db22c2052c3128adc8297072437485b51066462c1dc892d131505261848e9b11161d7c0a5806d029218a416ec93712764bb46e69281122a07ee11c82a907990526184814b00da0fd431486251d36222c3af88830fc63e3c0fd83d5029107ee1b1896b14b64bb452b41499d36220c3f18f8f14ae1ba474d8883106a137c270847b111a1d84445885103f6051c84588eb16020b748fa883303920114185810d02910f5674d88830fc61ae437a414b8c360c241fa86290296246c16f8ff282973a6c44187e31406051c4a089e2828f3a6c44187e31f1e22343b0888b0ebe214437485b903f60f549768dcd0cc64a0425885e90562017c0fc8fdb1f7206643df814702962d1401a905094074a3c4f343098e0a0c242998a0300da2a6a501ca8b14061c1c184888b10a22a74568ca93152e377c5424a9d8c422a445498a850b6a19bc8b94a9b86a2249c345d34723b10c26500861b07ea280c383888b0ebe214444288610c520c242c4868b15362a742dc8663206a4a0425885e708da4c3c0708ec08d1718a4501862515262a5c548870711061f8c7c78ad0879b078c59243098e0a14c43458629152616e431287050a62280c383888b0ebe214444284bd124e0c2411a8a970cc612c42f38497079a45342194309a3b204dc99e8105045a0c22345c6290e0a0d4449391d9027210bc110822d083e0314063868b042d476699e93e69d671b7c759514d877240fc5484a0994121c1a338c5b5229905260a381490332067480043d58b7219c41ea85e683f716e433981faa29b250c81f5115877224b2882c667239543366e6938b2501420e13e82851d2a4cfa83dd27b13c941be09b929102713a363318e8d096140e638d8c0098d70d94635500981c248621b6c6d306d932d606f8cb49f771cf48374f5f864241ea680c46d1a01025601980949a8303646a045bf8dbe16fa5f8c0d717e13ce60c58f5e9d771b4c94b4d55899a3aea2b6c2a91aa90ed60c4856c820f0624083436d876a0db273ad3e3161139be79c935e9c2f0a4c882450f8a1e26621edd02107b5377e378911483e707cca0645b78e1a220c3f1918b0b6d35de3868a09910a218425e85b5133740fc4b2cff512870ee40e4892c9283220c16f9424925b4cc491c8cd08b6f25944cd8f8f12e10eee1dd85b70ba5143e4c1850f131d249699e813705d639ba286c9230a1a293a480c65f013a420a036c06d03c64ae447648a58dfa1b54452927491db078c79282e911d9237614288dd050523b6998926711bb0afc12d48a39eba44b4445406d8c22185c0364691878e016e050805a80db01b419788a280db01b438288a30dfe0b9c105832d0652064c348835d25e20da49438bf70c36240429b88ed11b924063a1942120163f44a1c469191460b9c37f832d04160ca40c994350c361a4246dc227121d228e03686e304d71c2444287ef283a2882036c26b065e01b2285c0c1201101b613582e70dfe0cb410583290326186c36f850b06ba4bc45c9928717ee4a9c4518f1f221e425433088c12546236c04689010a7601b246dcb9304161bfc9eb90e7114b0f9c30648a3a5e2072417386ff065a082c194819306ba4a1c371850111ba236c28a88a5237e228a46ed2f103b62e4c03b81011249236e46e91bf11b524965c982e70dfe0cb4105832927ae439c1f3903926c64532285c2e70dfe0cb4105832903261b7c1f986911aee4aa409a86d30b62171407d93b306e6) (q (ReplayFast.packedGroup 6 0x4741b281ee822f006450d811704d709ac00c8a1a85b3258470789fc84d700641ea86e311d5045e0a381170b6a4d0475141fd83fa051ca0181fd00321c1413592991402183c30f8a1d1442433494082ad12b509ae00c81fd028e09ac38688850fde256c4dd89fb055f0b84955426b942e18841b380a512623be413581f103be2ca4017426b8c422884386888f1002222c3af92670cb20aa41e290f5141a12741bd8a0483fb07f400c8a1b0b6a051c60b826b22b907f60fe801907a907f600c81fd143626eca0c836722d207243b04283839245a2135c06d2371045e03687b48033051c00c9403022d006608b86e90e1222143f78019028e04741b2817d02c23cb453986e90e1222143f78117028e04741b2817d02c23cb425e801900da305c97c8a78822f006417a89e48033006408b86e90e12220c74f91cf04d5045e1578367028e045c00c86e90e1222143ed927b11063a7c2db40198c42006208fc08b010e0a0a00cc1470032250408f82af0dd21c2444287ef230610ea157c1470dd21c2444287db24f623ac45389e0823f047c49c82ae83df060c419939c823f051c15786e90e12221425e869d1521045e81081ef023e045c1ed83c3266507be0f7865f06160b6436a91ba85b307bc810830b17461b5481d42af828e0c8c157813d05b21ba4384888510c2184437342af814a0d9c0bf8161030604343748709110a1fbc27082af136d0b664e782df0dd21c2444187e3062a22143ed89cf15220abc16c9160879b16d44b2914086470c8c374870909962212191c6210032051c37489410e1222145488861097a1c141e6903f064646b24a0c51f209120ce28f84990ade429a21dc43b131d00660a38019023a0d948d1430981be127a00cc6e90e12220c74f814706120064419492d93aa14244ed41fb948a142452740198dd207ec38488850fb621f408683090032051c496927b128e25044a149478e0a18945624943928e250c91f494795c6142456049438dd24472184c92d00320bd418489e7219a18444f1492d8c42006217ac6e913f21c2200cc14700320bd4374870911063a7c419c9db0a1227542828ea50b6f473c4f3450593b614144ef42f58dd21c2444287db027a0bd443e920f021a2504264d3f9157512ee1678c58803300644f080190dd21c2444287ef0fb649eca034019828e04f400c86e90e12221443083cd06132714572895080331ba48fa8833008a1c2444288611b9e16d444187e30fde1f6c16f887d039a423418a8019098e132462741fb828e07ec184940315161ba425d862115b21c1c44588510c222b4225dc6e9128224b44e7430983f6051c37484bb06120d940be8161128641b456c8707147a16dc44282e52179250e2948ea68613051c0fd84bb12822b6437484bb20da1c1c44287db061125067b7817d0e4e485225dc6e9021a047484b89ce83f707ec0a382290dd21c1c44284bb0fde2504a0189ce928341b42db8c95147924e6a01814683f71ba41148147127207ec548493995221ba4383888510c21f6c1e683088977043408e9093139d07ee3838885097a1a720a3c4bb1272051c28985150976140455f8af7112e157c0fd492d821a425a25dc941123a051c28a8941141a12ec37a860f14391bd63378ea0897725040a3941b1eba220c74f888510c212f43718501143616d48a08ff5039224b488a86f50e7e12ec2d3855f00da1cc450e492d9eba221425e8a1b1fea07243719141077216d4430892d07a925064a089430dd21c2444287ef122a42b449142f58dd21c2444287db10fa0bd444187e305be0c5416c494192861ba438488831d3e25042588f111275250e374814711da145438488831d3e1c1478c91391e2219bc52d861514ad0b660208709110a21842da8dcf2282073443d80f7073e0b647c348eb8e12221443088ea92831ba438488830fc623b494789c491db1ba473d48eb8b6a45044a18ea289c30b7c27048c587ce20ee29b877e8f7f420494f83168cb33eac93341498772043475a4147828e287c0a3814900da196478388831d3e443c8aa8a328cb3052446286588ec3285c052865f20aa2404745883a8cb3051c500891d20a628620a4c1470292196437ad0bf14411966310814707aa05263828351028e0d9c386888510c2052432c81e70cba18443129083055248ac51993310b7219bc8e34659828e07f66bb8a1a829318841b38a1b0b6a1c140fe838a828f1d840a386590dd21c1c447880111063a7c0a486f500da1efc8ce90a913551efe374870711061f8c53f831385ca0c4a37ac6f5029305240f187610dd21c1c44788010ea7499c154837a8293051c0a446598c42051c32c875300da1d843df88c586ca1b7c461cbed111b0dbc3c347bf8f7e1ba4383888f100222143f784bd132a2c1452c92a11e791efe4a3905316791d860a38a948ea7196437ac6e9028e1c1c4478801110a1fbc3ed89e505be0bdc54a89952542296232cc2cf279e0d9c37481470e0e22143ed870513ca45840fec1c90c2e07f20a3c659028e184488793f3160d1b9e4bc8a97152624fc51e46b98d0e39aa345c6111525196631081468b6f28f411d897889c30b944e044df8e0a18b20fec3510c52052a0a3c14700da07f474d88850fde4fcc4c990ad14ad132e3f7940883fb051c03681fd27e62bf21ddd115207d0b76365940f07c6) (ReplayFast.packedGroup 6 0x18ac298849506d60da49ea83c1227e28cc9a283e1203a118a335c1e303b62efc1b481e9124a078c0ed8bbf06d229ca24ac33f23650c0624a805104d2076c080866b06d2186c1b5870103d60c0436f86e71412205c2e6802707c6246489f8a33845a10ca40bc2690cd6040402881db03d2046430d86e70602205a504c2690cd601440ed81e9020204641b4861b0dce078c5df83010dbe24944a4c64b15cd1256028826903b607a408081190cd60da430d81e306d60c040f586e70929205e1ae86df1fda2b9c9518816892b2efc02886df09d613bc937892522ae17343438ce1004e4a8c778913f0929249632883848dcf1c64343822702e119ae080870104d20c0419f84e9842a0ca21c2c5c9124e3b34347430d888e33b2080c0510c520cfc080892484f738dc7478d851d2219ac712410184f609a480581db24ee01441f1830d067e040475d83e3088a28ca080c71b03d2402c0ed810124ee0c041ae833f0dbe111445d855102e613a41cb89190e4a119a13dc0510c5645f40288a0904d207ac0f1900b03b649dc1f1833f1d761b9c0e48949070a09ea504c051141214848be4a0980a2140413481e32016076c93b81eb12923c1c44284bd14121b1c280827b87c609ec519c3c123a909ee783888510c210d413d4a0984d2076c0f4900b02020c3418081eb04fe0d7419f86df071e1c7452786d8929309a40f4900b03b604645c786e7061a078c19f838d08762efc62f8f7c8e6346ac2a9443f962a39a21c2c65522da4e3a186c22704d10b768fa8f3d129109a6028862900a20cfc81386cb0c560b7480583850dbe0d7418686d10daa0ba413491c300e601e436b861b04422f0c869841f076e1e0c298838d087e317c10b42dd80a20cfc81392f1201609a4039843105b90e16119826884f745eca158db9231909a6028862900a20cfc81392f105d209a411b861b070a0e32134c33f25e2249419f92f1058a0d74028830d204e402c165940d0242186c16a82a90c56189436a86d704f60f8c16e8501084a0edc223843f01963a2c952817f011e115c3988f0704d22212398cefd16622c3c34c886f05ea2c32373c61b00a109ee365842b082e503a028c33f00a1078613d82850ca64bca028c05103c208b497841e180a20784116926283c3402ca05802100a201f405d80b905aa0ddc1c6405183c20cfc02887310eb20da41b586e68e63014419f92f11412089c38e835d0e6128260d28051263e01440f0870105ce2e4c36f888114662822539c651128528260288b9305ce078419f807702324bc4504883a949f480c8bd4051867e0144487887700a20cfc3ac87430dbe3aa41a1833f00a2243c3ac829903c21b9e805835d0dce032c182c575242243f2028c33f00a21b448eb835d118a282418248c58a6e2862028d00b067e01440f9835d03d621aa3a8c02b0dfa2312028c1a506ba0cfc028830702420464527900b03c21d4441dc6df0c5a4f4ca054051949e402c19f81e106ba20ec08e9263141a0e5c86884eb00a205f493a9271088a338241dc2eb0d961b5c527900b067e0784a0587511075293e11382d7149d09a63e3942b04d22632527c33f1b0e0d740f0900b24c650341868119149e09fc6ad4a4f8d961b5c41dc83b07ce18b2519c087011a02dc0619436944f17f411b4495892a032a512c6fd21ce183250fd2a502fd1ef638c92e90f7a1d846104a199a262dca2f7ce81080a39ca271c5ef09c5284e27985a893fb16f43278e4c926324c44fe83fb080a39da498ce711a620ffc73643d58dde1ae21a0d2471331078619f834106ba24c408e811902422ffc023807d017602e416a8397071a1c94234846503c20f52498c33f06820d7403b830d060e0894175916b07190f5697883768687065c9d443419262284c39e8341068614bc46d83430eb2243c805873d25e250346c386d70da21b546ac8f591e1a117422f84570c320f542d64a13926214b43a183410a6524c64988dc51413089c3a84931942648c419f8f451412176c1e18931281926de1d5802b005a314c4db47b58dbe046409082ff1aa61ed40648257038d284e504833f0cb60d740f58ec294132824506c11d23812826918862d067e1f4c4924a05a3ba00ac22284531e3605fa1a0c11d0681280e83181ff051638e24fecd3307ee34da2fbc5f7046d258630f896093f32ddc7e48e1e928f251c68b47d384161f4a4e0cad515ad26de94f8cec92cb1d045f149619caa429469546078c0e3f3a4a3cdfd07fe38024a1c0170c8924e61508252924f1914323808d171d1d461ae83430e7a0e5a1a0c34106ba1d441c848eb9bb235c41318df290db17e46a9486b8cb60f0c7614833890644ea3e9c35d05ce1bfc194836b250d1ed66d08ecd1aa5078698d83a703c20f2a3b0c2a727f91d467af83068e6331741c746e78e861f4a35cc66510d9132e7e984cb211234a234ece671cb618c470c461f8c3e34a41fe8d248c3f10048514563835e4dbc62d44e18ac613822dbc23b1331138658c856710d5132e72383f71a4510ee064875087b73bf435c43d59ed60eda191d1750e110bd625e8861207e4744919426b900610da0fed15f26aa1cc20f7c44502de00ba0a3d2670502420418b81b7263643848a34117924e144c54740198032287c08b86110032051c75086650cde28ca0a3c621022f051c0fe826b022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49fc4d9405b823a4edc350814b00ee169400c811d068a0d1c115821f00b6125c41d405b86ca0c2c78c836f201a24c42fa805b24ea22941d6853310e9052e08c8121023a0bfc03b85a5068e1a841b283450dbe087c4358f1906de052c3dd8d5107c614cc86386fd1182138c22e88d30c1a4b6c78d43e38f760bfc18186df07c617e476784f70f6921ae17f86df06de3c643dd89310bf23684435853307d6123c2d4486b90d63b3a2d2c5a5023a08ac1b2830b201a016c33545a5914e047417f8077068e3c6438c83650d420d1436f836f0b4a14cc1f185f927b916961b788b90b4a0f8a45cc7190b861bf427b86d8914f047417f86a100ee0d1c1a286df1e32229c299874f0bea2ddc9cf48a786de24c438c85c30dfa1b64435c4e3142520ee4cc8b0f1d322a6219fc33f169916962d289248d43047411a86a0902f0d94602866a8ea304fc6cf46a1823a0d1c03b8345046208ac10f8d130a6e2dcc3a2836f1e32231c7058e331bd634e404a8d8108ba117c2f7464b9dd21594270c02d09c104761b2811c860f172c183443fa55e0b6a1f1c64b07c610fa325ce6d1a62100473945e7832a43ba186c30d005d052e00c80c10186052a2b7cf0511e90f8e20383f91a650f862e190dd1f7e19221c2d15108cd0c1e5c783850116249a08ec077023a1b7c461830686bb0f8c28d83e0860f0c1ca0580250d410c1e183811d17960d7401584d319d604ea1aed3b9023a0c1c5e5802b026d0c1e1ae83070d0e01dc00c836f11f10c1e08e8719060e194489e43078ade0d7408e83070bce1c0c38c86df1232415c57b4307823a0c1c2f3d01728150c1e08e84990ade361c0f483070232009c38c81eb107515be1ae86d50c96502c010856f0bcd1a9e65f879e8bcf0d7436a864b2816008408e85e7206e19aa2f3c35d0daa192ca05886b0bcd1a3695682368bcf04741ae86d50c96502c24c862c8adf078c3354499878219442238f5086bb12645ee835d1e4a361c3088a4e89330d7448b849882971a340a5449985d604dc1aec35d060e04646c381e903b6184408e8bcb00ee186c1168499004e179a24cc36f0f7620ea1aec11d0dfa1b5c1ae92d5093215bca0583ad22623c821aed3b90d4e0d7403b811d1796186c78c82eb0daa009c01083e7144a205c10d90d900320dbc952817f0ea2475422d836f21662c3a3a8c3a708a624c21aec6d70dfa04742fa86a706ba508c2b7913086bb4ee401080270dfa0bac36886d70dbe4a94099817f018a4b6c052936106b91a9e174940b0d43006c2f3c087257d0ede064914a823b047458c414b81160dbc48888b911a23d84489411d876e00b40a58077023a436412c80190c4e185c1b785e723f62c322f3c5b71c45052e30b862903c6229c0a545c58b66179c79885d4876f047486c83b700ee0dbc1f28e448b6f2c342db8a5c87cb449489343b780ee047486c801906de186430d83b70d420e941f38cd1158a14b46298a0916190ede03b811d21b2006430c861b1e321d141b786df076e0e9c1d48787118e3ab422c8c53161e0f94562852d14123a0424e8b4687cb186c30c80210056009c5128751042a498a1dbc61b0c3217140108027005a0f948ea83b724362a721f2c61b0c3200840158027088a281454e89310442289208ec07706de047435087871e4e502c1d28af707ca195c46386a708c10f9603b8019075e0dbc34383e507ce186456e4b199e4e502a56ecadd15392b860f581528d4302341d6940a823b01dc1b78787023a195c35088c6823b2b8408e8b190c321a1a58cc62315ee462458c862b07952c66016802b07560f0454781e30f7e3bcc9334af78ca24b5c6688ae5a81628362e4830d98a60c3208ec07706de2b843c386df0e8a2494463868725b6283422f8ae5023a060a572cae11e4e502c0bf802b07520f0478d875115b928365068bdd023a1b5c36a900d076e502a506cf27281617148ea853114192b865708627011a502c03b8447003211148be4ae1811a502c223844500561a1c96d8ae50c3201dc1b7874515c2231a572cf1b08ae234a570c6d10f7608b46c34add8aa22b662ab8493280118ee05d80bd0d1d0e163438b8f0c7e18ec060838489c317242704ad785360b6a56ac22d0e9d2b4655d939716050f8625783e0957f19945874a9d8a5a2b142be8b151d052a6e00c8efd227228d2547c65119da24e43214a8b917208ec4684a7982a6193c94f9240949f2fdc09b4a33895e19442344a0d8f06390a38bc73b0e2d282673e8e210c623a12492c719180123e677e8e4491eb3a0469c83ff1cf1236e7b585ac902f088445247d3819247322f7c5ef1a7119ae93a8c5306b915961f6905d1dd2032498444e18c9a3ffc3214495818a02e416d443f9a720fec73c43e1878228ca1aec6d5061a49d219fc665169501de03b832f00ee014403d8a0d00ee0144291943086031724186410184a6250a03bc33f00ee236c08042698dce1e1a080c07706ba0cfc36f8edb26d61b443a18759121e3aa47a7818f032e48940bf407786ba0cfc080830705d601dc1348193026509a619f91b304d104060288629020109ee2be843e82030144080862b06021e0c298833f0fa6046413481eb03c6076c24a8bbf0cd61a1c1f081c906f2021c04680c3063a4094113827b11f215942708be111e90f86134810102320c0419f87d300a2) (ReplayFast.packedGroup 6 0x1b844d3438b840a082408043639d2a1a320f5c51b0b5101b60368b1700b501b603681eb06c5078e01b87ac80db01b430b81e285bb31ec19441e3833a01b402d81e305ba1c0432b82e700ee1cfc25a8d871d660d169d087eb09d10b7602d81e30e0201b432b82e7033a1c1436f832f1ec60d9408c8d871e4e48b431482dd118e1ab40fe42dd845a23120fed0591a99078e036870503c6140482486291589078e0368705068a0e2c2999049068a078c02d82e7033a01dc7b183651b0e048479381db05ce361c0e486e30e0e220c74f888510c20b7457e917b243607f425842dd8dc61c1c44284bd1fea3cf416e8a9520a62d02258cb1d1f162cf21c5c62900d907a610a81e886170c2c18641e983d2076c38c82e700ee1b7c380894906521724097850b24090c365c7830c86bb4464065430b817e04d2036c05b05ce067403b86df06161bfc105806d0652064c38c85c30db20cbc17784f70c1a1a141b9430b80b601dc0ce830b068a0e2c1738d87096219549fa88e128160d7455d44b180b60b9c0ce8d87039212c48b68b06896301dc02d830b068a0b9c0ce8d8703920e2c3828be111ce4e3ca05835d0c59078e0ce81e287171c1426e932d249a19ac73a436380b60b9c0ce8d86868b0cbc02d433f886208da185c05b05ce067403b832f06ca361c18586ff041601b41948193250e1c64285891e861701dc02d82e7033a361c0e481e3067e3c1c4418e9f11161d7c548830b16010cfe19f86b307150cfe38391f5110a12f479e8b048627124c55a430b87ca472c85489928563125c17a41e386ca3c9c572419f9e5a0ac474b419d865a016a0a5d3e115e904768d48af880b7016c310811d029601dc1b7805b0cae1e14759414b80ee04741a3814b0032016c0ce8b4714e228b437782e5033e269c276823914be3a5a0cfc2e50dde297c856419d80b612c40f1819d00ee04741a3814b00320c2c0cf837d0ff61fe43f788611d3e3e2c1898a371462259c51485b504764aec31c81610ab610d445d8a2a8627067c1be87fd0fce1bbc189430b80ee04741a383450296006449e41e380ee04741a3814b003229720cec077023a0d1c0a580191531052e0ce805b059e078c052814a85d711248268d54833b04741a3805b068a06743148d12833b016c314819c856308e40b08d62833b016c30b864d0e32192c1b28077023a0d1c78c836f00b60d1436f8537046a1aac47a405b823a0d1c03b805b03d6067400c82b116aa2acc51c8a830c223bf489c889b11421fbc40090ad06ca49cc4da42b180ee016c0f5811d068e067415892b900320c2c17590a9114220043dd837a861700645588a0b0b4a19943778c0885d7006454d9071135d0ac6308805a833b04741a3819d161e047402d8ae1068a3a843308e1f08aa0d9450f419d80ee04741a3819d00b618943088ae103d608d410f823115320dbc2de864f09c6499c1588975135e259c17286eb05d33bdc85442b1855a3a641bd8df71a3e38bc3ff80db07fe1d7c70b91ca83ab41542248ab4833b067408e805b0c221b8c0f58709111e20044418e9f110a1fbc118919d24ce07541b88ea083ab42a44b78e9712c5067608e805b03d62b8411886df033a0d9418586d70d960ba417592670b7a1c641e48a78833b01dc08e805b0c221b8c0f5870911063a7c44287ef043e2b842de82ff00ae04640ce81c7047242a45208e97140d067611183c3005d016e03b811d068e1a840ce80191dfa016c5aa8b5314722a0c2dc91810dd63f2c44d87ef110e3cb4261853f0c022cea02dc6a100ee067400c811d068e3bf41b7868700b60cfc0f18ded04ba0fd417981d50462087c11a8e351c1a34ec15880370c0e01a20eac34700ee0bcc5588aaf15561bac8848231046a38d40ea8d3a867f006477e833f06c6205c3a989af16a208ec51a8b510dde442241dc7c50d311d4e53e89750cd7199c8548ee123950d8e5578aab14162604521866721522f84172889b113e1fbc3af919106a906763508077023a0d1c33581e3033a2c243298363161e42a444d889f114212f43f7875f10022a6441d91590ea628c241dc4bd14ee1d4e32c83b920f9067635086e30cd6078c08e819d0ea6199c93c8f488ea701dc350866b03c61b8c384888f10021d4c549419d80ee2c1c54b8709110a223c3f788010ca60d8c0f1825d068a3a8433b867914b645641bd837d1192232c490819d0332091a335c11d068e1a8403b866b16122c3c40bd0a90cce227c3af869915321eee15689988cd704741a386a100b601dc1a286e30f761b8c38483650dbe225c2af8817124a1d1480b84af160e45b482181c9077228cc050866b061616a428d933c902f223c40088831d3e42a4549837b055a264a3ddc70911061f8c52a831314351ed605d863b26111dfe2af866124951a8630d805a8b4b00645588a0b130242b4521433f80320cfc5a689a914622aac83891388adf33ac065405b823a0d1c02d862c89c73ba4617864287c70324107405b823a08d402d414b86c62eb202dc05b03c64ae408e405b80b61a841b2811d068a0d1c03b82310456087c0a5830b1e320dbc1b283e321220bac36a86cb0dae0d9480691f1125e183496d84e30a66508c9a644e38efe15ba1f1c365201a205a0a5c6df05fe048408c8def004e0ea41d392b527a626dc2f685331e0a00641b78c531412)) (q (ReplayFast.packedGroup 6 0x444c1c683492585169632b87411ddd01b603685a50d9646c4185c30b13cd16963a0836105ae48046f886e70725144e08d91f089db1124328809b09da4b1a21dd10725850d4e11b90d308ce118421780468617462c4cb41ab8e0a34448c580959236144c4ef406da01606ac04a865100da10ec439830b0da61afc36385c31cde317c323844906a50c2e3d6843b0b4e0af6328844919b21e5c9da8ab480db0af403680b901360b54988879280db0af4391900b012a194438c81ab06c201b42d286d30d8e172c2e187eb06920e341858f4d0c8e2f7c0be91eb022a0c323f5c1ab012a170c1a986d30892397c92d816f0f2602845c745a580da0af4391809503560d842e785a506920e342d386510e32112466c8319151e124c7a681c3063e186c89d8d4c8b4b169c2248cd906322a3c88080290322478a036c1ab012a01b41a4838d0b4a0b1480581ab0fd6169a40bd18b0a091fae7048d550f2e4d5a036c1ab012a169403687970b4f1fac4e285a7142d1e5e224816d0aa9169636985c31c120d4e3f585a480db0af43c98723201606ac04a871906c21e5c036817d23c600a49b680ff151e06ac04a835280db205c03685a72835205e0b086510e1a22143f78817088611846768643077208e49da886b2316374c821896e90d7410c4f148178ca21c64065920b0892437c08486d906a7205c2d289dd06a5205e22487eba31626323cbc65108a633b4547864304a2121c9da868e8f27434478680fd2582207478d42bd86c20af2325c0fb23c502560d5836112ca1a4c1bc87050b9e18a416b92010c2e0d1c29b8c9f190608ac10f8235184e31245c28037012a0a2c06c8bb5057602843e88b452602194450685650796137626e8cde835706ac106c0a50cbe0d84a0b92c3222506ae0d5879306c20de43cb820d0e1a22143ed87ef04061dfc3258970841b1e5c3c9820c8f9743e487e47978f2e1c3444282030f771fbc3ed83610efe25aa3cbc6e30e0e222c3af90f90f2d1eb60cb8377053e0a9c7be47978e861944777879306c243f474484970952279c7d28697055219849748f7d0c8634f46254793a2f212d432b900b05ae438c9748cc501360b22036c06d14a51e161b08349072d1dfe7d38f3706ad1d4e6b285d48bdf390c11a85ee8dcf2dfc86d817c8d9727948c5899483fb07640fe44b98e820d7c25c46ad9e3e1dfc84a46a5a2721dfc78046a1911e20044418e9f139e45fc4dd468d8d421a344ac46a18d4a142435046a592f645fc4ae46a18d4245fc4be897f098a25ea350c95f12c613144ae468da2fe25da342c66105e919ae30d92988973197c22490390d821afc2a8855719b20644340867f097238a2326c4b50cae112477286291dfd192e7ae8885097a3fd42da888b0ebe21844b9894d0cca474c9ba81cd23f21a5a051c0a3078e207231cd0390d8216fe35f85be8c0f27148c5896a8b7f3364704866124d1169e7ae88850fde3a8474b866104723df22d2c9e720be278a2b7c661270914fe4e7918b12f1148611c9134891b088c4fe436d891a0db2287c0231875142e06f86a489d30e7468043438e4a0d0a226d0250899138e0c3879689bb0fec66544c9a0161f5c2b744ab94b623b451043f38cc23a821cacf3d13c6462c4c943478e0a46bc8c5850e868b132491f918b12590cb61b0937684b34a7c9f8425781aa3ac2106c32d13c906f637f81bd04b2095c3c993b30192083427b90f286630ccc9a8823682e30b2c0b8432f884210942d3432da362279a185cfdd1cde4ab41c642e7884a14b2134cb0715c60f4c5604267835e4dbc83042538e324c4a109c4d704a507f61278cfe833b486c2df412184da23fc0d941198b8634d203bd3af1fe901b6289892280b712b42d740238232186408c805b05ce1b7c01180770dfa0cb4105832902620fcc8fe806d11e6502a011c05b065e046402d86ff05ce0674105929b004631aa08cc121068e01dc08c8bcb06ca3c9ca058021005a1be431386230dbe016c17383310426421c31587250e3a08540fe8ae71b420ca48978c7b1d89084e36f81210c460d1c08c86f900ee2f2c1b28f272816016c1738f63066214841338021065e084c31384cf042a0ca409884ef09d631ec373837320b203242a884c1099646d2133c62704d2353a08cc121068e0d9402d82e70df60cbc7b18331023213720f4c3cb25ad076e9088464824301dc36f836504ce016c19682e7065e3d8c9f7936b0e02048408c81db03d2195c1858f2727d218a429b821314322b9c7bc90591b4207f48978467095604c41ca430b8cae0d949b582e7065a01dc75984b50e7e0d120f4c1e906ca016c9b581c927de2c5c036807709d107a602d832d03d2099e1b2806d00ee016c58b832d065e3d8c9f7936b024204640e481db0616099c32b84e31e4e502c8be921b088a155c2a8925b02e64ac423244e38cae3d8c08c836526d60cbc173832d1d660854362929a84cf3bf41338a83136a2d345aa8b1f2781099e133898115562abc5218ab11e7a08ec76b8d4a84cf3bf413384e317c22d4458f910889c73bf413384e3234a2f8411d8b5089c725d4271902d2395099e53b8b4913522d2c156826689d329742748a9889db207423284b31bdd07a60f4937a89d326645818b0f0f962c32271ca7d1e7a29da16ec3c90bb9084e10982dd00f9137610a929a8963) (q (ReplayFast.packedGroup 6 0x8c058851320da05fc0868115171e07f425793bd0a1207ec75f8f3283f724b450a90e503f5084e1098023016206ac19f84af0162008c109830b067f491c8c59248861706ac05885010b52186c2af86e30e12220c74f87052009084e0d580b10a02084c39390f90b55084e0d588c3004602c42e78213095e006480b84b70e0a18b437b86e3068a1c24442830b0fde4e7c7be8453047205fc0b083590c0d0c2e09593b4842706ac058850121f216a2103c24f266102c605881ab1186006480b8207014a0d9c50f4207840e02c4052836704ba06ac2c488c30032194438c813d0a2641b40bf80fd171e07f424b84af095212dc9de88e10b461c3415e888b1e3620640c292bd1afa37245b7854b007e102a0fec3670ca242040fe87be840f02c4052836720da4bac0bf4013a76a004a058c8c30e0a008c058835127ee230c01182070e0a0064058833f0616170c10988c30e0a00640588207067e14cc01186e30e16222c3af830b0dfa194424b86970cc213bc96c42139186006450681ab0e0a14cc75f86510b9e0d4c23482131aae0f2c393817b003a1f342d643539186006450687050b9e4ef41a886510142011c99783cb09962f4c31c433f8b9e18b2109d3a508d1081e30d85cf118600643288023040e11240d584af1dca0f1c10980b108ca026c1dc870506a21c3444284bd0ba616c418c932f1d2a0d4a109c1f5036e311a103c61b1186008c38280b106a2081c46193f6840f06ac28d84af1186006432887190e0a081c381833f0e4e1cac2d683130886161c062894304264d8219fc7050356146c38182071186006405880230ca21c642e783950e460cfc4448183078e4cd219fc70300460d44328871901424cbc1b18f7d14e60a9419f81f509ae143a1b1d1e500460d4421d843106c50e560d584af1aba16b2103c5b10356146c4618019004602c425786510e1a221425e85d30772118431e84ab040e1c9c9a985ac840f230c1b7870506a240cc3f540b18356230c00c85cf072a02c42249017141a046c25484b7040e170c9cf82bd0ae64ed2103c5cf09bd046e2248651264d02c64618019035610cc386888b0ebe008c328830b023602c424b86970cc24e7c22982070dfa10fc39385ab09f24b6221fcf3302fd081e0d580b10952230c00c802308660c2c386888b0ebe125c34b86610b863df411c939f08a6046c10387270b5606542c342078e1a22143f7869102fd02c608d80230b9e0e549de88c3003206ac219830b0dc6170c32885af0b521c9c84e8513040e15dc05890d91efa0f2c78b8f850bdd02c63288cb90cc24ed47a4809b00ea02c2103c1ab023616bc39385130866230c00c86510b5242741ca802306161c34445875f0b86485c2c3843f032205f408a8a0d07d6230c00c8651035632e42ef85cf277a283418683cb040e21d456a85a70cd5046e4618019035610cc011830b0e1a222c3af88850fde170c328851f0932125c25b8697087e19849cf8f7d08a608e408d815902f61a460b0869082370a742e7815702351a461ac9259112d046e01192d1046e046c0db81f4893306ac28f85cf072a4ef4461801908661c34445875f0b86177c32886910e4e16b45069217213a10fc1f585870322126496e83ca8933230c00c865109321182348c8c30032170c2ef86910a26230c2e78019141a0f2a348c1ab0a3e4ef446180190ca211842348b77265e126624c8235045a0884335c8c30dc6006431786390cc2406c34b8f490cd637846fd88591c2519ae1b783f71c7918e6461836f216512660ab84ca8867173c382862d072b06ac4618019095e48546668727202e144c1ca8651089215c42b984650136032c90586d3171e05bc72f43958c3606ac90a870d110a12f439388c3003212bc666807b0a5212641ca8577024e3c6c0bf88c3003219440d584af199a48543938513202e14a424c807b0e1a221425e8395024e00bc2ba857711063a7c2af809b0196094449386610e6d0e563288d8d08660ee42e985b10626110c22a92550b0d0c4e18986428357008c0d54347888e00ba0d5c347118606ac052870500320e54224881d062e18e421086ca872b1a440d5866b07291a461a388c30356006438286910d970d4438c8537193e1d1475646918c36230c38281ab068e0d4434881c9118d1a461fa80a504ba1b2c7e08de71afa34ac01e8dd4835723141a381ab11950d1e46483470c730d9c4618705003219ac1ca87450c7119ae382866a872b1c2450b927d23410d1e464834700f6186c46186e3118a3d7444287db11a2006422488bb02de401c7de8347072a07540e48691171d19ae374866b23712346282941922c6481a464c13d1186006438c87050e8a234412e80a51d5a238492f8ba50a9623245b848e1993e2ed411a854b1709234646288cb91861ab400c469182361a42464c15920d9231e8b6916913c523164c6918b2341230e011806c889b438422644fd814a1d0c7f784fc91830294328911306c24b0a158c6651e221ae4158889a91730d840c18f0d022a4a8a453ce8b20aa0b1a452cf35072121ae22c93fa83ab19440ea47eb91061f8c44287eb137a27ac7c789c88fd71fbc3ed82030efe25ba3a7c0fd2581169e11a861b0e9e4ef2036c06d014a3c342d38db705960a022d3c06d014a197c2d34793803e2372365c425085642022d3c3610596) (ReplayFast.packedGroup 6 0x4645648bf9148e0b4c2ae88d71599157617085b3215244ac785889b0b3612f43ed87ef10f6174c7d3835701ee0e7c2a0882f0ab9235e46a88d702322b245fc8a4705a6233c3138ace919f3ebc89a918b1d42225c3ae80dd03120a44333915a85a7291c170811917f22b2454388cf159e1c24928918b110a07244c287ef20be2b345c182d2919f291c170811915921cf43138acd0cce3b240e7834b130a233c81e934291db073c9b38f8091cf080c99041198c3204620f8c02313ad046608c86611d422b3a08cc619159e008c4eb8119130a18448c58ac6823307c43298619159e07c49de86ff041604620f8c619159e07c44738611158d239e8658aca83e318645678acb0046275c3088ac7039e26143718f5d110a222c8a088610ebe0ee432f8617159a199434b912d1b6248ca0efc1f103be00ba0dcc1b91c612386030808508ea3e6a46ec28b215d234607d89191a91232e9bd92c087b70f6c0c148c989de04da050c46508c202841e548c5a2d2407a434c8c300311e0e6938d2d0a8e3422279c4f31da113f60db802303e9083627e820c8e7f073c3c14685896a1cfc32b86850d611f263a18de88f07008c4df42e38dd20724171477587fe38f2069c0d322a51c5e23688688e070fdc6b341438286335229ac03900ce4bbc06b8dc08a630fc41f780bd272114be37d87168a230c3c0238233045a35f471680b51bcd143602383dba49e4d221c6c4870d1d0bbe0398625066601cc311851106661434039862306f214d48d382ef008e08cc11689ac85df01cc1778623234e0ccc29a8d2b06f223243ba838c85df0ccc28680730dba0bbc31183db0a2314cc7a243db8c460ccc29a91a70c22188413d83db0b7a12aa286c0730c4a082c10480730c460ccc2998f050c42086c10a865b24ce0a743e4868707ca39aa21fc2cb280901ce19980730a5e18ac794836b0a1a0e0c21f87028a1b2224039438d9b32143478793de842f03ec9a44073918a08cc199852f0c5614c43c18c9f118a232c177838d0c561e0c199853106d6234403c8369019601cc1bc822d1786107c4d6821709361442468c57d224639a2465c221118b14bc31583f506662314464c361118f4aa432548c58f0614c469583791b3200d46e493e7118a2d3a3bad2a91b5e2fbc6e442ef8d920bba1bfc37f0c1915ce24987748a5f0ccc2b9852e91130ccc48746fd805200740fa447b9bfa11ec702452f8a5e14d48d3888906d61bf2462c187255236ba37ec3610df922ee1b083331be122261998e428a5f0ccc2b9852e90eb112c2a848379516244212ccad904b11bf695486fc90330d9c78a47eb88a24aca350c65d02a623721afc35f26460e347ad83690d41170632e85c103be17723ebc4c30932484a182c2c5060a0b1a2b9cf450ae614ca3e6c7190c9e3aa22b9d3590ae51f262de89428c6f3c1c44288610fde18da3b2c6610eb60f92269c44509a518de3b286650abe18da1e4ca0d005e4fac1e481528eb716f466c470b951a0ab44c6470788964c22381cf330dfb4c140be46cb87860f2493644d389a64a34958855088171bfc205463387722072278cab909e218ca04ec09d01dd1a8604e80ca872b0e548e542eb8ca20baa348cb4312891a36272883683df0a04052926719a206dc0c081e503dd19d63288a7307163efc11b466b8c5614be2978f088c8b1c94396839689670bb4259463da76a47fa2b9c7431796186448787590c3e086c11988770ae61b6c7ab8ef5106d10fe3a1843e80ef073c03b45ef86c2008c778809b02de060c9619349046d10fe4878f450c3e0b1421f82c68b4f19442f785a709550f1e1e380a1103918e650683610142084c40e461f86c20dac1c841bb8e320bb410281bb1fba43c22f7c65103aa169e72f816f060d15de2d9907526aa18ca2b9c6fb0db60bbe36986d705dd111e2238cd08a270d84289457196ee3a1c2334565874e084a2abc63b15ad137e396864489af155c2bf44b383b244a2255ce0919b20c6472f91e10322440224cc6511c121124189443f8fae15c426690fd095a14ca02ac05503e910ee2219308886712fc32b809b0eb5102e07d929a872b19843e4419d8e3606721b1c24f08990d6625983ca867f1c6498341e98036009c0f441ab86d2032a08dc02905da081494d40b182360d9c05888c300321c64167926706de06ac355822b191906ae08d80b11186006416792670392420418b83b90886111c3148f8d045608b49de86e30c3e31f208dc8c3003202c408d8f5d110a12f40d584490e321a8c66c86d30b621afc2ab86ab02ee375c40e41ab804602c408d84b51189046e011811b016218a419f88c3003206ac38280b10046046c1a88629141a185c3288565277a0dbc371873f0d2618bc38388850d421fbc101896b200632547208e3d039a19d41ff8e2706a708cc690411b8162185c0d580b120921404461802300321cfc3718707111e200444188351d3e22144a08ea50ca2173c506811b0d42080c3464345971e3362185c04d0795084e1e58def23e107f63ed87ef0efd06ae0fe88c30032008c32885cf141a084c1e580a10355084e46180191dca23120fec629016106ae232844911890456050910c8163084c05881ab022a07f425793bd0a2a2474476892283fb008c84081fb814a0d9c836874f02fd04560d588c30032405c10980a506ce)))) (q (q (ReplayFast.packedGroup 6 0x42a444d87ef03fa0d5c64a872d02c208e43118d6313220ac44ca40a382de135472f409f840e189c8038619013e0d9c38d86db0212197c05280a303de464c18b84410496090c93381d921aa051c2e6816f0b0a060437c80fe84970d9c12541efa00e0d9c0f7824b82da36fa0f7c4a7227e090c1409267049607bc3f583c102de43520f7d26703ca486c08483670e361b6c66881ef088a455c86a816f01fe1be439840a3814a197c803809f06ce1b6c05182cd23ba4ac487082e7070a134c86a890085cf029432f810906ce1c6c22885510d921b5c7da879311010b3608483672102159418b40a38212401c04f871b0db63a2c26690550df2090c14092671fba4bcc0f280bb0982420487b87be813f188c30c80a3059a027c0f281d90899027e3298367050a306c04f8362859b401c16682e70da6112492582bd090e0c5a173c5512516112c12140a38ca60d9c0528449103a0c4c36985a7014617241094295952e296c1b383c913cd081e4c68a8d14a210ec0f341fb8b6a442435a863483cf008c8d041df931a195c9bb419f8dde1ccc44d87ef033d076e22188111c3d042636e80a502123fbc756410987c2079c38e906d06ce36fc07e82070112029436e81db03be0f0c77c8cd120ae44cc08441db86ce36fc7999267052a0d9c6df808920da03f40f3871d040e029432e825d0dba05b412d92f30b8213342a783c50466076c11880230c4607ec1738ac5027a49920f3c3671b7e022436483e103ce499c14a844702da12ec220824289770c5c3db8550888f0d9c7998dbe840f111c2de903b0446077c103802e888f0f0c22344ada2663c720fdc367014a07ec2e086a0887741b40868fa70fb21f6c59087fb271a32521f0c1e726610f2605283c90ff61f6c3f78fa7226e0d5a1e4c37b055236fc933816121090e1e310862909750e0e89f831686bb3c4444f875f221246fc41d86b886a71b743e6432586663cba176c0d718d10b2636e85dd0e3e1b62152c92513c909ee65c93b484db1a1c1528e95128509461ce8d45037747dc04941a1890a4f62085c6e5238a4592054c23305aa09b41c1825101520d2416b82c505aa0fd40d081bb0e9a09b426589610f660e1c13d8361124a346c22f817f1172022408584c919c614b430c83e484db0b24136848f06920b5c16280a907ea06843ba8e4085930d24690426d858a0b541a48759032a160a0ddce671a5e0ffc72c41a1890a06843ac913a81530b1405487b7090a065453d41a1832e06ec11e40a9815206841a482331a1502a60d08349015208cc6928251a0160942112c49b059102a613681a106920b1416b835d043202a41a94219846634bc2f2821b1a2d02a60cb82d7058a0d24136835d0742068409e837926b6204c40a87a31e8602a419282190b3a08cc1768d2a843334a47338219044a38048318de4864b04f418783251e7e34a4733821911223802192c30f015e080411983251a2d0d767a685df26b6203c65f835c8707331404382c886bb11d41d08f3b0c5e10e2128c48f04a10bb6275835c84db068413d83491855068613d8349027a0b541628379032a0bb47f3876d0f460e0c0d080a9030e09b46d58e5b1c7e02242ce8cfd198a39742478e6109d6394470b835d064a37fa136c13d069206541768fe70eda1e8c1bc8383015216240d081870ed2108c3b388031eca3d54165826d261e13642be8539209509b62c4834907920d741878585091e38f46d48c93064a0c9c0858e6f1bfa09b470a43c989d613e4729806319ea16746c192951b650e0e09e8349032a0bb47f38769084633d41c183c909260b1c0438d6a87930d246e54383827a0d240ca82ed1fce1da42118cf50706370c6b5848f010e0b1a1c1c3491c2e086c6de435d9962509a176c0d701b6371a13dc08d091609460ca82c680db28e40368a2e83bb14e42be41bb8112030c53d41a9a40e205c907412f887e189411180230e3206a417784d107920ccc11180230e3206a417786210c221c0431185bd0dba07ac00f82ed259a08140dd825109ca344c7018511025e19d20d4c6230c9e16f411181eb06660de409686210c220e2c1c1812903ba0bb4966825106ba193c17692cd04a216f44fc813d03520f843308ac50a5a3a8413d43e18c9e10ea0d4c25103521c1a1aec2c706b906a629c825120361a3c1c6831308d62b142968e551cc6372472e8e6901be16541d08189086e1a9c0d443838c42184432785bd02020da4957931c86d703cc2a38f38825f04c416a8d55025e3c6c1b08023024605f20f5c33300461c64794836906d60f8480582ef1796222416b82d5058e15d425f83830c5a12b40f543839e521c6444483830f9112fe38085c3041618f21f0cf2906d20ccca0b83e1011a12fc16b84e10ca24c22270c0c3011a022c6da44bf81860234045864511d24c221f0d4171e520dac1b4874306661524417864526120f842d785ad0a3e124c2c38cc500ea12fc31084e10c9912fe65d868f1f7e17da1f0d309090e032c03a84bf0c760f842fb482f9e520dac1638549282e0da43a18651105e4c222a4cf2906d61d0c1b492110b5e16b428f848b0a9120be30184930b59195604a8655231634420b2c45302c9157639d92e085a708ec77d8fa683e31bbc18892571e0104660f8855d05a62b1c3118acd159e046482f8ac88abb0b4c3108ac685a7) (ReplayFast.packedGroup 6 0x195c9bb81110e360694124809504ba1c1490086290caa14dc3868c9f110a0ccc3f788c314aa286c8568afe825f01dc80380950222081c0978023033a07544e2918b14a90756088809503aa278c8c58afc83ab02543728709110a21847fe809515fe45bc4f241c38aa21b4c19980230e36154467086c90dae0bbc6bc85132596486a0cec20703860ccc0118077200e025412e81110e0a1c6c32880a3033a2e3c0ea8499071607bc177862d0d82498403d8d1b0661081e08880770eca3a820f0c0231375077e11d816c838704444618a1b201605c4097c077012a0974097417180ee025452a811127fe067c44d8aff0fde42b2097c66107ca028c0ce834482230444121802300ee0d8438d8f230cb64df49ac812f022202544f289e7047619944f091ed0c3221844f186eb277504be223811180ee1c6c1b081110dba04bc0b88a5c825f01dc38d81110492070c58781df161a08a40978a2283bf025411d82e102d9070e03b871b0dba0d840b8c73d174d04460888b0314aa0b8403b809514aa4d6457f823b0e364df4580816d8cca0d5431a87f50d662284788411186c201dc38d81111e46025452e816d275a2c320b6c16d00ee025412e8111141a13b40b8419d878e18e20b8c07706c21c6c79180a3033a022c0b88cd90dee0f1c5c7419d81460c646b186d30daa1afc36386f701120f1c12941718cc201dc1b0871b1e46028c224809504ba2974170808b053a0a845c389391aaa070c0b8925b0f2e1b240cb904f033e288a0b8c095039e09ec58487d70dd62d820b6c36100ee1c6c0888f23012a29743a085a51d564b549d68b0d19b212ac34086a305d5044604a81cf0222194452e90ab161904469ac8657022202540e7820302da1f7c4238ff50c322c120b6cf8105ee296c35a93bb14b1044604a81cf0cae04445f08b0a822302540e78f3d10962c8408882af14b50446392834b1f2a02540e78f3d097a21bc42987e11096210c179807706c2198c49f90350d3210d4154890b0f0a488c8b189fb0cd60da467140778046468404a807722fa04440a58611231645ea088c023234201dc8be809522de45ec310905f023901de01191a1012a09749ac8619231a50ac313862307ca01dc8bd4095804605c4088917d012a077c21f917b014a197c8d0938122d104460ce8111012a077c803816d0d821c8c19980a50cbe0d8430f81e105820b4482a844109761cc20f0cf5b071d05b604a81df0cbe0d849bb9007033a1d040b680c9017a031c2208383062e334476282e682db02540ef865f014a044438d81e1033a05b20f0c33506560e2440c416da00e197c1b08dbf06be05b4168419d8222025438d81df014a197c1b084490146207418b900709720784243820705720c6455a82cd049e01640ce921b04b204b446042078e460c92088c1df012a0d8414a824b08920c5c80381e1090e081c36087230d7e382492d87ad0221081e224831706c2401c0f084870972029440e80a30e36197c15c8319156a093c18f82cd00b23de410382f107820142166c65f097211249058317014a499c8358f0d0f6e0af215cc6d50d8e172c31f8f7926610786052881d0146112438d865f19b2477c32386d30daa1afc363824d1cbe12ec7bc81e0852b02540ef843f02e245f4461917a849705c404a829511862c3452e81df057205c404a88c30496288a15cc5b50fe21fcc424885513350a5604a81df087e0a5450d424b86c2092c796429582e202540ef843f1606008c836810d21322782114c75b0cc2067a0efc1df004625420f7c30d036e308a0efc09502e226647ae87bb110905c604a83610db64d6439e8171131a26540ef896b0e36265c5d389910b6a18644c9866300462544170862b0dd64eec43d84c30aee263c24e898283031bcc33185b52776460439986b9097a227444f85d3109e1d7c7468fd682e302549ac9343022f18643138fbb0d0e05c204fc1810472451204ac09f012a07bc01182cd1531025614a809f03de0f0c05280b10046045c04a93a322d208a44ee4095a74645a404a4117878602c40528363022e07248b48229012b0254096850484531c3442683e0822f0f0c058836324ce0aa415c8a97022e1c3487a8885092e12f484083170772112481f8a94822f045c09682288573499c154835b0572279c1e2828f025a4fb21e2c3c514b50d8e54691a1023a45a49e58362852b027c0f7829514e22a641b383c904850a5604f81ef0786029414a8a8d08861b8c7ae8885097a21841e68aa70892207433e83b920862a92221c3c3151a1c6c32f802313a645a40e4926705522a5c1b38745114646547568aa70cc21afc66c4295813e07bc1e18443052a1114223c023138911169d19168852b294438d83c30cbe0d9c01182950e8a228c7568eaf0b7e29ba221c28103dd0f862eb863311890a061b38f5d110a223c3f788011b7e0dec1548161256e0a021e2cb9120310f0e0848a9114aa008c21d89e0870b008c4f0436385720d6e2cd859721810ae687a859905710b361b389e907922972158cfa70fb22c841708367266208e41ad824b82c236fa121c02313d1081e90d926b005d07be04f899912f2081c0f78fae840f027c44b899883df163c4c741d985c21bac33785b91f96226c3f7887b06ae130c300416f83fa226a04fc09f040e18643138993132e008c4a8896b0dd6)) (q (ReplayFast.packedGroup 6 0x4460748df500c2034c700846f01c635c409787731bf21df43fb8803019a044470281251bfe0e8482584390a7218bc87593630b121a4c763412581d237d46de80e31ae237e46188c33074e05b46f9814b024904460748df501c635c40698e011b7a04bc3be87f708de03342ca818909461a4c088416d8c8241fc1d985ed20b5052e01e8bcd00fe034c70080bd05123dcc30981070c5e368c702854d18c904be4068125845a3762088c0d31c0211bc03081251bfe01340718d7100fe03a46fa80cd045a376401e826502221dcc0484111819a30c4619881b1bf20a246f986411ada41fc2f98110824b038c6b880e91bea034c700846f00c2033405e83a1045a376401e880d04ca1dcc13b8803051210e46f9862f19f10446308888081a7039c0758d711a2e034c088411d82a24c12069c0eb1a2e01740738d71006636f40768df5017202dc6188c33027a051409f80991c06362c98280fb09b213bc2758dfd08f638140c4811d05861d9c5a28f5501a631541eb8df91be637ec1cc868d038a015c017411d81d6345c6de81451c0602e409e813f1b164c1427780fb2062008c9604115827a04fc275909f1b15044666a8769084603ac68b80e71ae200cc051c0cd012502869828d8a813742e46c540999b7a345c09f87551b1502562da80a5105a125c2784013812a026c0098627003f008c4f34013803e0c3c00980990032090a04ac09b003e0c3c00980990032025408a8b0a812b028c050809b012a026400f830f0026006485687f10fba458c0888b00822b189c58641118c4e2c0a051c6210136007c1878013013200643118b0e8143026c04c801f061e004c00c8a5b14ba028430e8a548143007c04a809914a2026c52d8657061e004c00c8a5d1d960d944e282df23d2296204dc09b088e004c04c809b003e0c3c00c8a5d0c46007c16f80950132026c52c91e914a9026e04a825d0132007c04d82ad0fda05b4a15409b803e0b9404a809903be04ba04cc01f0142026c05080990026295431086110295028604c8a5122f6079c00f86ef00262a3404a80a104724c0c3308bb304be465a050c01f00262a3404a87ed055a188408e4099803e025404c80232342073c5ae4099803e026404dc4490ca2067c330924b0c8e157c11c8f011f663a5a04cc01f012a1a94011889b278a271200fc01f03c20254051801f013628841568a170026026451180190162112450d8e1f0c22198474e80a08133026430c80a08133007c04a89fb05c202643118a1a8147007c0098a008143007c50e409b803e188450d80b10c4e288a00fc013012a09740928023022a007c52d89e701362c1c0ec8b0b0ca21124050409b8046279c04a8a5b01362c2c94481cf0c222c0204dc02313ce025452d85c30c220c6458082392821007e08a9007012a09740888651141a112405185c30c222a3c00f8171013611941ac881c82e343fc34185c30ca209ec0ca82bc814704540888449012a09743288023002602860a580a30f6a18ac224809504ba283432880a11d8a1304243924a8147028c328862f00261d140d28307078e05c40ce41a58892194466c849906262ad43608555090e3ea4492414b8892194436e85bd0c460c4c55a87450aaa076c0bb89248223025408a80230026069451e812f0222052c0d486191532462c31b8a910c1e46b20d4c0131525052e009809504ba04540d28a3d00460444170812f0cca08ec38d85df0dd616e449f8dcd0d0e052c43186db0df60cec3c88e1d09864eca0d2c11502db0254156802306f61fec3ff87f910c21d7c74f90a9035206944f2823b1e221ad40b641a994b219948c78f110d361cdc21a86ed0abe16346708a60834b0dec3fd87ef012a321464a81cf04762bfc3088b04822b047408a917d0026025412e870b00464684546862322f6073c6428a50822b004c04a825d0e16008c8d091952316199c08a412f80262a52092c12f024906760098a911606162c579412f812a004c31386210046185c314812f02e22a4452a8b0313c22b447074171812a05c452e8b0911da27a20b8c095231627948d786ac825f0254317814b025e05c48c589de82e3025452a8a6d226a27ca097c013025e162c548414b94ba2c240ec89e8825f02548c591af12520442092c627012a45f401191a1231618848bd4115a2f618440a541118026273a03bc6f30cce465a009c12f0c2e075409781710dfe04441878077200e177c04a825d0e0a1c6c0118333041604540d48073027a144c09481250c36439c2968c9f1c0637240ce80bd0882004c2b981c30aaa06f41168227252a386a0cec585058e39a4716858f03120a2c06e81a31e8e080208ac17100ee401c7459055114e06743918114833b0ccc1b08f9503560e3a08ac12f02e2186c03b9007114e41542668e8b04160ccc01181d50dfe044404a825d0e0a1c6c09686550a6e17bc70180cb098214441b48237121604542874171825e184403b812f033a43fc3308111118605c20cec111118606740ea817182e2286a0cec111033a1d04461812f0c2206920eac611025d0696580866515fd067608888c3025e01dc04a87050e360d846f48a55143605c433090ff15fe19948568b01164218544418ad11e0d04be03b871b012a0974803812f0e8209242d286571d560674506844909da336492d867e833b01dc097874106c2) (q (ReplayFast.packedGroup 6 0xc04d8d8b02820074701404b80060076025801d086201f2025c4311fa238146c5800321a637ec0218da3186230cc02580471bb235c406882511bfe08cc6fa880d1bf21dcc0c98133026a419c3468dfd08f60db40308b95051a381a04dc0791a2e04f407d809780464d2203cc13d00c604fc0a28d8b1c0603ec04b8e05013601e427788c9026a4aa420580c71b46310c9a283f11bf637fc20a85471a7e380203cc07900c60514701809708f637f409f8d8b01f6035c09e813509b2008c9608dfb206200e46a38c548137026c1908df8813704fc6c5813d04fe37e204cc023024501e60c98df8801b357c6d140079ebe37e2001cdf900060c84439400381a638040518d71013237ec001846d0135000e03c8e03000e345c6de80d31c02167408880cd000609e49c94003800602646fd80071a2e003405b8c31186600d401b8d8b1bb213ec27a88d0800701e470180071a2e028c6b88dbd028a034c700859d01ca37d402e8111019a038c6fe846f01d2381c1468695201233cc4118003006a206c6c5818702e6368a074c0d300f200346fc80bd01720c742d787431815038e04c8dfb017a0e9420883ea813301e470180071a2e028c6b88dbd028a034c700859d01ca37d40068111013214d43b887f720121c5c7038dff075a13e42fa8d8c8147028c6de40ad88da37fa051c0071a2e00cc03c8e0302224e4c3b484230145001e0718d7101a638040568dfb000e37f40748df5001a0444795877d0fee4dc4703841f025f13e40ae40ad800e37f400680bd186230cc1d2841309e60faa003c0d31c0211bc6de80e31ae201e47018111017232d441388251f2e108c85c8d8b015a001c1eb84d9029a4c12056c0e3014635c203cc00d00f235c405680d31c0203a46fa81110296381c9b88825084604ba0a5c2251bf102b603c8d711a2e044406680ad2045045626c9040815b00cc4494079801a04440718d171b7a025c7f480d31c0201e46fe846f022203343b387710fee12847aa800d00f2038c04b80991bf603946fa8d1701a638046fe86930d2a381c6fc887f0bbe3d4c04dc4551bfd02660728df501c6345c0698e011bfa11bc08880cd0072343403385df0ece1dc45a287f701321a4c34a8e0710fe37e204cc0d31c023d5482084d91b7a03946fa846f00c204440668c3118664ce42528dff0b12207c6d18081030e08748a98df91c0e05b46f940979b7a045468b4079801a02f46188c3309ce106c4368f66801b003470280d31c0216546de400d9c0a00346fe80791ae236f403f806101a638042388111019a052c04d80d31c0211c404c8d1701d237d41448df3033a209465f8423012e37fc1d08d45086e368c050c5391e65025e06680bb0c8220346ec8dd104ba025a04cc0d31c0211c408880cd015a00cc031811101a6380405c80b7186230cc7cb8b4516d64e4c09e813f0132380c6c580fb260a136438084e520824b246fd83991a92232a04dce07013637d40748d171b7a018408880d31c0205a40cf8865104e19e4050419f813637d46de80e91a2e034c70084710222033433480ad0143044405c8f97168a0f745b584d9027a04fc05041699b7a01fc0698e0108e20444066814b820e150a04dc07f00c2034c7008111051a1a542858dbc80f300346fe80611c0a04440698e0101ca37d46de80791bfe021404d8e07051a1a54285409b81c6345c0698e011c0a04440a5809b1bf5052e23885c6813737fc0428dbd031203946fa80e31a2e01840698e010222052c6f9828902d2026c285414b80a637fc0718d1701a638040a5819f04e6176c27e419f9a2e078c6ec414b81a638042388111019a1d9c3b88f550fee3d4c252809b8bbe1a4c31d407980f21dc43fb811101a63804238814a80f3038c68b80d31c02115403c400d9c0a00340698e0108e2044405c819d104e20945a28423013637d407280e91ae236f468b90b900662dac6c59393027a380c2779304813704440698e01186230cc14682891c0e37cc0cf8d71101a37640db8f2b1bf601648118d17034a026c6de41a5817a02dc1d28413005e0fb476985ff01fd067e0718d171c0e034c7008c6d00f3058c6fd400d81a638047028471001a35c4071819d1a2e01746de80d31c0211c408880cd104601e45ca813d028a368c70184ef2551067608880d31c02052e066849e80f301744138823168a041c0018066801b36f403f80d31c02381423881110176052c26c819d1006041c02e8001001a345c0748df500f237fc12b843904ba0994130862f1bb237446f9407980ba345c03c8b76833b04440698e01019a150a0a5ce05031201fc0698e0108e204440668fc50222034c02e8d1700f2235446c84ef0b5104460698e01017a30c461983f50222380c20183fd1bf637f41d283eb029613dc76841719c060ff46fe84031bf60fd41e7414b81a638040888e03080637ec2048d17009a0ff46fe83a502e237e2088c11107ea052c277815c8297044405e8e07029636546fd4171817202ec05b926d06ed052e0a58e0501a6380423980cd080a345c07480e31bea35c46de8695025e1654910414b81a6380408883f5017a02e487d84e71bf60fac202802b20ce345a088c3f501a6380406689471bfa03a4071806108de0fdc6fa8d711b7a37ec03f812f0ee6108c0888e07051a3f1c08381871c0a04966d181550d3d) (ReplayFast.packedGroup 6 0x5d46d181870102052c0b384531c02023400e800303520a1c06581971bf106a6237806101be166c63441758296115c0048c31186605dc39785a109d6207a0a5c4531c0236f406f801d0295059e2298e011b7a037c00e848b029738140888189026b16540d14111801e37ec004801d0f421e745a2811125de345c09a8dfd083a2dda09ac01d001e37ec3d08b4525de345c7cb8e051b7a002401f904102e605b4025411189b2003c6fd80091eaa41042778dfc815b40c4088403b886a2ddc09a80ac801f11540a58d70801300ec6b8800f0012368c0b38e05031600fc6c580f3007635c470184531c0232046de4167807635c422a8dfb1b7a00fc6c58e030012368c079801d1f0e1e340c38c811c0206540b34009801206a470241139012209c65a400982ea380401d8d711c0636f40c68009001f11546fd400981be164400e818903461e8441e878d0f3a023421a803f1b16000c2018d610012003c08980e9020d05d601d84531ae100ee6de803b1c0a05d46d181a98a9a3cca0bacdbd0076381400a819502ce1e340ba41678f42059a0a5c451002900ee01f8d8b0076380c00e80d10312164c63a413588a6052c6b841159a2e043e1198df4815b105420c8e031bfe00fc6c58d17006a00740878e010812164423880ac822716446ff801d091237f426d8518801b00fc6c5818d001a36f2087ce03007e362c68b8035003a114c2288d71026a37ea06ac03f1b1600d400e8481090637fc6fe840109b602be0878066802b06a411681a91bb200fc6c5811501e6368c04480151c02035401d801d000608cc8698df502aa09944068e031b7a1dec2ce8b6f0faa02bc0c48df9056e381466281128353345c01f8d8b1c02035401d801d1931045670080d5007e362c01d801d0569044e34a8e06802b380401f8d8b007600746fd8cef1e56345c3bb8f970f1a00542018e03022a044a00ace011bf6007401f80151b15045601f8d8b01e6368c0aa8bd1255204546fe40159e561ddc3c680d51f0e005440540979a2e376400e8096834b0554869419f88a2114c0cf8dfb1ae21de4211807f01a21e8c0d48da317a206920d4c03f1b1600740798d430ab6138a0d2c1a5032215347d641a59bfa01840018e0508f606247e38287031a3da20bac03f1b1603cc00e8f8702e9067e01f8d8b08a6067685c8d7082cf000c7b481671bea0a646fc4167807e362c07981870f2a059c29c80031ed20674703801d01ba068c6fc829f033e380c0d28dfd075a105476e8f830b8635a20d2c1870102018423e821c833f16242288dfb007e362c0798481003a3e1c2c987891c0a3d542bf8ed509b237f423e9064833b0a9c6fc417588a237ea0b9c4d9255205b626d80e582aa380a027c04f074a104491a83eb091e03942b887250b5903961d28053211d02b613c8066809f1624700801d1bf602b4027818501ca345c97780db0eda1e8c0d18dbc81cb031c001841d07d601f6010815500f9013e7008dbd015a00fc6c58dfb0b1200740728e0508e206240278d17083a40a40b4cd71029b055402340e5815a37ec2c48e01003a123c0678d17019a02dc6ff40cf883a055465540cda5de3fec38b40b788364dfa056cdfb1c02380c201803f1b16010c2d4848f032a16bc393817d0b0e14e42a68fd71bfd028e2578012813300e49c9408f803a0fd42098d1701b60392027c589003a30dc977403f803a023c6fd804f1c0200fc6b88dbd02e6368c0c380130b12037c0d187a1168a4bbc68b87a50fee026470185a90806127c2398e07093637e204cc01d011e37ec0278e01007e35c46de81731b46061c009858901be068c3d08b4525de345c3d287f7000608440518bfb1bf9013e0478dfb007e35c46de81731b46061c0bc80130b1200746188c33009e345c01c80d703461e845a28067080e1e04701404f807e35c40278013000612bc0a6807c811f00fc6b8845b007e35c46de81731b46061c0098589003a380406f81a30f422d1404780491a2e251c7f4408f807e35c4027801300060e940478d17019a104c2d492930c221eba049c455015a127a047c03f1ae236f40b98da3030e004c2c4801d1c02037c0d187a3194602da01fc013011e00fc6fd80491a2e36f40b68da3011203f40498e0101320fd40b4894708121c941d28e031bde07cc960851f1d0d024e0b68da302ea36f40248d17007e37ec0098c311866024c7018459218d024e01980cf186230cc22c80930b461de470287a3181d05b66de80491a2e00cc06780130b1200745fe8d4282d316bc2d690fb128d0566703828d1be900fe01f814b81a236f201fc14b1c0600fc0098589003a03ec0a88fd11c0a433c6de414b8296012468b414b807e007409ac40702232dac067889281d30a1c06540e588aa50a46ff409981be00740198ce6809303ec024814d0131038e68b801d17e9034e0ac92e4819b056486940b78eda035c00e8fe31bb1028e00183f7080a37f41088d16813741dc3b44097a47637d203cc39d077900766de80791a2e04f400e81030136380404b800321a637ec95484d917a210c411682331bfa011c6ec8df51ae20994117409b803a022403c8d17027a000c217822d17fe011c1198dd91b1635c46fa814100fe03444068e031bf21dcc5e8869f0ed637f4702847b1c0e01840c490c4812f380c0a080971b15007603c8d17027a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c6fe807d191d012e003803f09b605cc0b6804b1c05016620c842d1bfa136c701400d8112001c00684171bfa136c2158e02801b018c04484d9001e00246188c33001a40c424183f10bea17e4703939f1aa60a446fc907f1be50036007808909b20a1c6fd8007000601646fe8483191e009c00680ca80b300740558287001237fc23b8d0d0bbe01e46fa80590d520e3202cce070cd20164560400d801237fc0c6931700190226055803f1b16003c6fd8043001237fc00e80891a2e024404b80991bfa40c40574099850e000c24184ef191e009c67e8df8812f345c6fd803f003a380c0af84071255024601f8d8b001e37ec02180091bfe001c23b801d07ea019c3b3876d1eaa20fc62a8dfd082a380c2c985188113043c03cc00305120a346fc8df31c0e022c3b540598d5e1a8c0ac400f801e345c02c8da3011206340488e03014201e2048c0d700ba00246ff800708ee0624042801d0006164c06a80e905d901e603c8dfd001e345c01f8d8b001237fc8c387671006412a03cc4ef26b9016668b803f1b1600246ff91e7000d003e0048dff000e11dc01f8d8b0f1e0554701859300b2003c1b58da2801f013400783f5011201e46fe83a5211e3ae203cc0070f1e05547018593001237fc23b8189010a00740018061046637d406e8c691bf20a343b58e0680b3136426d935d1bf9003e0078e0300f2368c044818d00b200246ff800708ee062401f8d8b003a000c02e803501ae019c3b3876d1eaa200c30587a3050e068c06584870906381c6fe83a1261e4d6c2b08673087901e60078e03000e00246ff803f1b16151c6af8059a026345a007c007031200742c9800f0346034402c400f8f3e108c22d803f033a362a003c0091bfe3814007847508da37f47008007261a37ea003ce05000e00246ff800f08ea37f423c8e070122380c01f8d8b012e345c01a93930ed2201c03c40979c0a00246ff800f08ea37f42368e0108f2381c20c812e81230fd4097400f801e37e2027c05d080e035c6458098801f001c70180091bfe00fc6c5804f1bf6010c1ce800f1a2e101c04d8098801f00fc6c58e05003a000c0078e07093633146b88089216a03cc6d1400f807e013c70281970006003c2428f8501223f9411e4091801237fc6f986311bf637d41168dd91ee61f0c4108070809f3814007804f1a2e065c00184851f0a37cc004822d046637646fa80911c0e1a8c1539415120a21fa048c1b1001237fc01f8d8b0c62252c02cc45b1ae1013e702800f000e380c0278401261a37f2027c0d7007e362c01a8e05032e000c00784851f0a37cc0038e0327261da4211845b1ae2024461f88eb044e37d2007c0071c0600246ff803f1b160074700801501be16746b8800f1a2e00d40668409272637ec3b887f70125003e00a8d71000e380c700859d01be381401f8d8b02e2003c6fe804f1bf6044c9c4404f885208cc00380151ae2381470080df1c0616740b8800f1bfa000c0438cc51c0e00246ff8df50d2a3ec45608f970c4e4c3c26c921f1589003e0018087198a381c0cb80091bfe123c04b80cb1f0a0a1c14c8df31bea402434a882b09d221046fd867b074a104c65740079c0a003c027800700b200540b48946812f0024001849b032e3e148174059800e381402780091bfe003c6fe83a108ea0184042803f1b16000c6188c33090a167c26080592062049435786a31bea381c06e828d1f8e32fc2118439217218bc8178d710d5609d45dc8df880b33814242804f0b3e000c26080091bfe003c6fe83a108ea00fc6c5845b1ae242e43b98803087206940048c3118661abc35186ab012e40bc02c85db04e213f2003ce05007e362c00e80ad016e345c01a80d700ce1da4211800708b60672003ce05015a00546b88053010e380402784eb0232003c6fe80091bfe11d41d0801d007e362c05b8d17006a035c03387671eaa0f6437887710fee01842808085000630c461981950222061c0038da31bf2040c7b78cc5064e381c48c85e1005e06b43a380f501ee1aec97e4111810e00246ff847507423d541ec8061010a000c40d82870196124c7038669094102de00181a5015b013c0048dff001e37f41d08475016e0f640888135015a035c06e8df51de60862056c135090a00246ff800f1bfa11d41d084eb1bf604440568769007e362c0218061010a007400180671a2e04947e38287032a05548224135801237fc0078dfd08ea0e842758dfb022202b44128769016e0f640308085003a380429a80df2672345c09a8fc7024b061c09241358d26177c14386691dda381a088cdfb009e00246ff800f1bfa11d401f8d8b003a16242cf8e0101be033424f8d17104a108c85c8168816f13ac0048dff001e37f41d08475101e3e5c41380ad0b12167c1848e00815b32fc0048dff03ba10da027c425015a13ac02740ad884a37ec0048dff003a16242cf8e01019a10c468b404f885637ec0048dff003a38042188d1725de1d9c40181dd17cd003e20d8003001e139c0278f6b0c3200ee273852c801f123c2cf84150982185c7b54009801202dc6b88015001e105401d937f1c09003e05b8d711b7a00fc6c58015001e37ec0218009003a067c0568d16807702dc6b88015001213bc01d40b79b7a02dc702818908a6380408880b7829637f405b8008822336f406f801d1c0a044409a414b9b7a) (ReplayFast.packedGroup 6 0x2a647ae88850fde12f42eb81c9266208e451e93c91ba508a61148619152506761148a930c32090c54889791532462c0ce42438d1608a610e8a970cce3a841148a98847b008478742298452188c5484229843a2a5c82f8a99045218ac542422f8dd6199c2d9884710a23cf446e85e8845308740678a96844b087454b822520be2a4a112c619153218440588a90843b004c1c38621043a189c54c421d804614fc5484219a5424582108c60714a9081e4b48023149a2aec8c589c28403076c86441fb8d7e1b7428b407f80fe233a0f9c07f1dcd07be03f918483cf01fc6a0410780fe041a0f1c07f0a15078603f900083bb01fc7ec41db80fe1d2a0ecc07f1f8d069603f8f9a825f01fc12340f5834a327a01fc1d9007e185c0f5812f039e03d403f88a9130e25dc37188cf12d104be01189d4807f185c0ec80231eba221401f81cf025e03d44c4412f83b2073c37a812f130d00fe7ae888513ca27643378657007d076601189d524a229120ead3831611071659f89ee8387147400941bd839e40420dbc715099506c630c89ee835b27c44d1918b165d03d616780f4835713948ed41a99ae615b41318ddc834b01ac5e241a38e461cac1c98c28833f17d4316410f91320c0c6384085980e461a041c6ef20d10086086802081031cb422f88d30e9e060a03fc07f110a008c3f788cd220622fa03fcf5d11e2004c36d873b010240dc756808500fe020c38d8bcf014a2e7c0878bae8103008c45f8081010622bc4669117039e188c46f410fa28e043a0cec023139d061e32b8f988303022c04680c1018623da0bbc08d068d05d628d801282e72f145e3872e82d30d2c0b441718bb63ed20b6c3ef07e200b41f141699e8a004a0b3cff513c9056601189e2829700b486c919a82930d9c19f413580460d42097c2cf0d09049607e9148819f033c85441178c462aea08ac8870a820602089c627158104463748e7e821f1c6c25640fd8e32045a07bc1af140503d60848c5881d30fd41a040e5869a14ac7a240df81be2aea071c03725c6237206fc62300262b0c310810901c618443108ac101be3a8433089c10a424c0a071c3530c22270475040df947625a41568d7f0c22292206ac3611e4503461b081fc819f16cc333889b113a227c25e884f0ebe41f480a83f70d2d03363798667243902de384888511161f1c3af80af9d260dc48e540ada77e2792055c659029241b2044c08912cd02862938012813f1cec009409b918602660f58012812f46c44f2409580a22792049c5290bcd02464f2866513cd023e0a88b5a81131cfc518407d896a004a03cc6650cbe0252033c66506b9016699e906e809f11740bf404b808e0f6a021c0fd1bb500fe25a82f4804f08ec0fd402186ce029404f9330803b1b9419185e8802b00b401081f4801f03647b9803717ad003639c8fe080134bd46974007882248d2001cdbd001a00546b880431bf6003c0038e010b2a157c001805d00c2345c6fe804702aa16a41198c6d1bea381c34a89070c4e185c3108909246a04b405889028007001c0068e010b2a037c0048dff08ee0624042801d18d200340218dfb000e38042ca80df001237fc23b8189003a013c01f8c6d1c0e0a346fa80030d26009a01fc00f001a00546b88e011bfa00fc4a383fd01ca011a01fc0091bfe0e845a28f97001a380406f803f1b160074964804b250a345a027c00d000e38042ca80df031200748614003850e003400a8d71008637ec0018c3118660a446fc8df304de117c68d82da804f009c2514043801e003400a8d71000e38042ca80091bfe11dc0c4801d019a345c023804308060392021c0df093e009e6098828801f001c0068e010b2a037c0048dff08ee00fc6c583f5001e37ec021839d093e209c40483bc801f003c6fe800d002a35c40038e010b2a023a007c3f5001a00546b880071c02165406f80091bfe0e840278dfb004e380c26d92c91f2e003a027c0091bfe0e84003800d1c02165406f8477003a033424f8d17104e012c7cb92c8804f0fd400680151ae2001c700859501be109c071800f904e024a006c007031200246ff803f1b1600740078dfb00860034013804f07ea10b420a8d171bfa035c0338b4511c1013e013800d000e00246ff803f1b1601640278d7101a242e43b984230c1601e402e8dfd1a2e120c277818d019d013e013800f00fa37f402790e9206101f602c807d004d013e006803f1b16003c6fd8043000e06240048dff003a013c4708f97168a019c987804b1a2d01f60018c31186613bc241845d02ee431c39784c10e7214b203cc00d001237fc003847703120214030804f1f8d01660048dff001e37ec1ce8007007e362c6d1854726161e6c4108d44809f035c06e8114804f00246ff800f1bf6001c01f8d8b1c06009c6d180a1001237fc042800f1bf6001c23b8189001a380c0278d170b26007403c883900fa0fd402c851880fb380c01f8d8b001237fc003800f1bf6009c6d18477073a01f442283b480fb06342af8009186230cc26c84db1ede37f42418c8f07e20ebc7bb8551163501e60048dff001e37ec0038477073a09aa013c0f30a8e358485b930a801b001c2af80091bfe000c143808909b2003468b8059009637f42418c8f07e2009c1d780cb00f2380c30c818d1b4615642a38ab715e101e60068d17000e022402c800309b2)) (q (ReplayFast.packedGroup 6 0x186c2158767193e3d548078063994221fc64640258dba1b6c20b819e803702fc00d8025015a1ca42b88c6116ee3344012801b015a1ca45bb857118c2118464786dd0dbe005404640258462324c118801b007e0ffc64d801b007e0fec1188063004a022c2a580939922116c5d2408b815a04f40b74025844e097400d80ad011608cc0128c8f16ee4d749b285df011a2d8c5bc8b7d043605745b28b8d0296418c5b4911f0f610236056802526ba016c056801b191e00ac36d823104361abc419808d027a3c14973408d8b122fcc07680ad0d7a1b0c5f88379092a3694194813a80b700e401b8c1c804b03b4012801b0e561c8c11886af0e9a0a6c02d81c08117022c1188c9a811708cc0c6813d003600fc36e86db0462086c06d81130c59016e24381ca804b006c36e872903d1006e395872900b6006c113811e803708c402d808b0e521afc0468649010e006c01282a90dba1b6c36f81f518ae2e9460c86290c3620dc13188b711664a0445a405b815a063407c80930462016a07cc07b0319024e16282310c52186c10d809301f20462049c18d00f608c4056805b80261c8c29485ab012604a402d418d846207420b7c18d02dd0746056872b0e461ca40ef81d102e5077e056872b021a4aa40be40bf846202fa0e8c72b0dbe231a0c6cb7117e61cac39187290dbe04fc0c6864b02e505be5f9872b0e461ca45b8813f260a05ca098ca830cca2a0208bc6c110e902fe1198b70815b086c1198131058a045c30d803f017e030c06383e902de08c405640bf826202fc80582c6817f02fc09882d5058a1cac3918231039733f41c8419380d62eea098c1170c2e04c4118819301da369464640db8bbe2dc40018c1901b60ffc7f18c930ece17d47b290631949064e08b861b007e08cc1188c9b16e20ffc2048c9309de327a098c1cb0262064c15f8374839708c4646413182621af436181cb05320a5c78141cb822e082c30d81cb00261c8c2d784eb0b59072e36e872903d205be35f86bd0c060dfa092c6871dfa329208cc6bf0db61ca414c92af05363bf465e41178db61b7408b862d0e46489c00940f98d7e1af43618729053203e208bc2330225045626c804909de03d2089c2310e522dc43578629193600fc204840507fe327c6488c93081e318423240f9a55e0ca400c40df8a3e004a06acb6516f617945c640ad96e2027e64d83ff1925025612692af17b100fe12c803f1579020e01182ee80cf0cec653403f8106027c04a8067007e008c4a78627022e2b0455d8125015a2732041c083013e008c4e14083822e2aec12785b30dd62b0433390a917c2435c041889b00be07e44439111073e03e402281f2813f00fc313809f05be1bac1748ac0813f081c04a809f12d2037c4bb8067007e044c06a40df815a037a089c72102dd027e33386930bbe019c01f86db013e0d9c0a4872f0d0e2eda04fc09f007d02b62d986671f9644ac5938f0b113a227c06e822f0b36213c3dc90150fee2fea04ac095049e2b0406f81cf17c10256011824f1582199c05686eb1372270c90e90a9139a226c430893f01320252056c0ad022e2aec2d980230dd600fc1278ac10cce45c445e89cd1386092c7e58be105ca020c08c889b03a2072c43d80f9098e12f40f9907c815b00fc0668112812b025454440678cbe045c55d8067022a008c4e689c3129e095c56082ad06f61fec3288861015904560ef811484af1cb438f8cc9007d077e32f806703be25dc3288a8923d20b8451d41df8e3e00fc39681df19922b020efc65f03be00fc30c898703be197c396896902df05bc85441df91ce073c1568c850cca194452541d38cce239a03fd257251d019e32f8067007e0144396807f2656279203fc72d00fe00fc30c80670cb62aec9958a11131245c45694067840e1a4c317803f00ce18644e04067807e0d2c03381158cb62aea033c06700fe014408a89b903a64eb44ac41158cbe04520e9c7251e5d045603382e50b6a014412c82570de6077c5f093bb0106253c0e9811484b3186401f425785ca077c4c3406780ce081a127c627007d045e311803e80cf00fc08b807f049e0de401f8619141e1bbc033424f86f21bac033423f81c208fa03fc65f007e0cdc37d80510e3e092c03f88ab05de1574009407f807e18641258bf90c462aec03f820710b601441278be1039e27944e193bb10c24ec2127c03f0c462aec30c805100fe2b4c52493ad13b1092e0e18168840f044c01f407f807e1cb4995403f80462754561807f0026092c55d91692316260c0e48abb10d23d74445875f110a1f6c25e803f01562b0203fc01315864ef40f58ac3049e3d7444788011582008c03f89cd13864674140894e80ff2b0c1258abb049e3d74442918b0fde1f6c12b820700fe44d4750877f0b8608e433084de84af2aec560916903923d74442888b0ebe1f6c25e80aa84a7011c972818284a32ddc72685c31f85093e1258abb158602c4561824b007e004a03fc02315762b0c454894f130e081c4bb86e300fd00fe01f8aba8497173c06f86211582008c5618f5d11063a7c854861113b1092637781fd277507b60f682dc848f179400141a99ae606a46b78d7484870d847ce8f0c815302a43c2421d804608741218a90843b273c10e8a9704522a647ae888b0ebe22143ed819d048e0ee432c81c91f0228f2123c19d0452) (q (ReplayFast.packedGroup 6 0x3c02d801b0dba1b6c1fa808d17022d940598b7901d208dc5b1862d035e177c62d85630f722d5c7e68c6108aa2dec5be846f07fa0e841ef8b8509b2055c29940e9811a2012059c08d100a016c0468b8107ee2dec1fa8403170a003c00d8119046d02361fa805b011a02cc66381b507f633c466d8119193502ce02d808d07ea02cc66d840119e203a41158c9a81d31b7436d805b0c5a177c0598cdb001e311400d8381002e309466185630f723d945d88fcd0ece11547f18ce5027a0e8423a853309b20f7a059c6dd00b6003c62280170e520e94630917711ca2ec461285df0ac502361fa8017001e10141ff808d187230f46308ca318da2e6c6088c51051a3e42046c3ff080a02341158c911946324a046c01708120fd4007805b00361b7436d82370c5a02cc0468119184d02ce2ef83ff0812101400d838107ea330c3d88f6508461d9c7f180b32142046466540b3827a1b7487b880d0166039e5f28cac81671ca4630857109de2ed200bc00f00b6006c36e86db18fe2db46168381002e1d9c7b280b307ea10141ff8c7718f2328c636862d182a333c9a740b380b6006c63f8b6d0702005c3b484230ece003c6168723007e02cc637814f01d2305401b80e700361b7c212841b18ee31e4795839b17420774078850681d3006c1158c6e81cf16bc00940b38166016c06dc03f01971c8c22780128167006c63793690036436c63940a381f6141a00bc01b0dba005c6dd902300d23f9c60a8ba1006a04f45e08c6f010b029408740178036058c63b872907ea10241ff8c8318f231842778570801f016c007821f1935003e10f82150036016c042838101461b7436d862d07ea005c74a8c6f1832315c065800f194a00763178686802f1b7436d862d07ea07dc00d820918de30646dd87710fee036c00b825f18ae004c2c49009194a24cc235849e802f36ec3b887f70ed21ea43b38f55006e006c63780b3006e006c63786bf0e521a5465280171266406c2488c9719263d4c00e810b0b76075a06dc6dd0db618b41fa8c191b761dc43fb876710063d5401b801b18de081410486bf0e461ca406d862f1286039c0598695194a24cc80d84910926045c64b8c93194242ec9878c9109b20cbc58a40e78d7e1ca412e8100816741e405984a081b71b6c09240a3810a016c2fe80a2819700dc36f869513ce0a3436e9079039e2c0205fced903ad028e30d821f0115023635b8c248117027c01f407188aa4d6c5be405b802612bc02d808b00361b7439186db007e028c31685df011a2db45c28b63017e2de41fc8b7b0bea17f45c68b651986004c2b187b116ae32fc04380e708a62df40388b69053e06842d540bf96c6006c5b686dd0e52116c0f48b570026203425484b70eee4c645b380cb19860a8c5b2408d8dba1b6c04580a30c5a177c01f80e9090602fc6138407183a3fac04684d900ae064a05fc6dd0db6022c051801b0c5a177c07485fd0bea120c02d80f7017e3fac0468c6109b2015c03580ed178102fe01f805b01461b7436d808b0c5a177c07485f50bfa03dc20386bf0e5203e461c80db1986114c7b286430ece02fa07bc48300ba006c6418cfb1892036414680f70ac61ec45b38bb5197e039c2298c6119d2332c038847918ce06940c28f8481d300fc00d811301d2047a051c14300b6022c00d8129245208dc2e880a282530464094414380b6022c00d848718be17dc39581570dcd04a635e86db043e07ea051c2a30d11016e02d8b74810b087c5b8405b80b610ac36e86db007e021402d80a30bbe006c39586df028614cc27781291aae03ec283817f25d6174465683fb01b631da094c05b0db6050c29984ef007e04a41fd8cac825304a46544143807e016c051808b0036055c0a88a270252324c1fd8ca882531cac848408580b6028c04586df085600fc0948c1f07f6307422d8b97011e2eec0428be8825310ac00d8a2702331b6c0ab925c80b7028c30d805b0146177c045801b007e044c08c8b85023f320c66f83fb1996116c5da8c9f0ac6087c624411981162dd4074c03f00361cac36d8729080e10046608c7908b60a145d582650a9604f4074411396c6307c2008c2680b7022c36e8483082e00fc02d8b63184e101c60e8feb074a37bc26c819280b7028c20b85fd0bea016c65b40f980362db42038c7680b700fc05185df00361b7402d8b6d191230b4203906318ee3d9422d83a51bde1d9c5d081431781016e051803f0bbe1b74394805b0ae213641f3806b01da37bc06d840716ca158c5ab40ed977a158c00840db9872158c5d4405b811600fc2298c6100b6036c61c840716c9036e39486bf0c86177c36186df00be06bc62d87b11eca32fc4038767017e2de45c68b7d073a11e40ed843901e2036c28483bf00d621a45ac82410a0d036e36d8abe817f1b6c203937919a61454056cabf1619028e36e86db014618b202dc05b16f201145b1408b84560854045408d8dba10343d7408b811632445b8805d003631bc06c86dd0dbe000c1458421194645dc64984510126005464b803304ba11d42a5827717e6066443c408b96e200e40458ca5003631bc36d82150006023420b803f080e327c2778b770a5a14cc64b859f027a11e46508bf30312079a046c01b18de036465286dd0d7e1af436d924319260fd470b408b803600946378b71192600e41fd803f2602) (ReplayFast.packedGroup 6 0x3c018c2350009003e0078012804b001436e9394801f00c401f801b18de009464d800f000a1b7436d862d044208b42ef85f500063064649856307fa2e940a68c9e806300940028723086216ba012c4af000a003c00d8c6f0dba1b6c01f822d004a18b460c8c930442177c0018563174a024c02383f9005b055464f400f896a0014391800f086200b464985f511b500b6002800f086200fc64d86dd0e520fdc648804d0796446c1d3846509363232007cc9b193e00b40078c92805b0014636841f1922005e201803e801f0ff40074005802e18a400240178062004c00b803f005a10042048005096a336a018c017007e00b40098005096a006c39187290d6231b40da402d800a01f400b803f000a006c39187290d622e041fe840316f631b45bc4017805a2e1400b86db00622dec01f803916f20fdc0198b80807300b45c280170dba43dc6818fd08063005c002801b0e461ca427380310b3e0574358402d802e00b427c8005002e185c7b340318db600ea016c03f002e1b6c0168039006210141fd803319b500c601f8039002e1b6c01880338b3e00f2016c01700361b7436d86df005a337c63c80330b3e116c29b8bab027a152c12e8265173a307a019c0170db600f4002801b0e461ca435886dd03d2005c0198cd708aa03bc6628cac8067005c2c48cdb000a006c39187290d6231e406c86dd03d21a4c21a846d1d8e3bfc4128399197e10dc21c8cad0a7218bc2198cc4805b1b7487b872903d200fc00b800500361c8c1ff803300b612d40c380631dfe3394016839908ea01746128069027a3f4202ec02d0036005c36e86df266e027402e4069803631fc1c08017000a1a4c9bc87670ede32cc40187d5198a0a9c21c8afb013a18bc12a8c6280c7006c00b845501de01766628cb280b700fc1ff8033002e1b6c01ec4eb0a5900ce00b8005003633c464184b508a2116c06c8ce9176a00cc75b85390376412a01cd31509b9005e002807d002d00d636d8e11193d005e01c8b71007200d400b8b8509de2dec5c08005007a2de41fb800e807b005c01c8b8502ae1c8c36d8425216100e601a8017000a006c39187290d621b7401e805b001e0fd41ff8405007243dc63680e7013d016e678800f0e461b6c1fa90b0807b00d400b803d19e2148c2778157011500f6002800f0036001439187290d6200d400b86bd0d82101401c8c6d09fe055c04f4039999613bc0184035800a18a400b800500361c8c39486b10db6057401c803f07461c8c36d803480732e1401ac5ad0a5900c66608cc707fe2de200bc50100d5003e314803e800b016c046803f019600c4002805b007a023401f8017001e1b6c01c80350456186c02e8c451806309409f80e3061e04d400983790b122fc202ec01b0e461a5402e8beb17d23034071830f034621fc2d6801280bb1a5436d813f1d4224f201cc031045600c400d805b007a0e040468017001e1b7c01c807118222ef40348769084620340518b9a807300fc39486df00722eec07d910b024500e600d872b01c60c3c37381a2806300c43b787d50ece016c0078017011a00f4002801b046e00fc30d80db19361a54652800305160e0402e86dd0d7a1b0c36f803917e60acc083825d19421bf443f889506520f42018c05b011a00f400d80db07021cac39187290dbe01a40188035173205ca01cc2ab0ece326c5f98695020e018c652400580b600f40468017001e00140018c9b01662fca002c6db0dbe279c00d805b007a0e040468017001e1b7401c828b010a0de419982bb00da1f4416f8b4516ce36ec0348005006a316c17d86f31fe1021600b805b001e023401e8039010a30a418780e3017e02cc1158be881670a2c02e81e3016502fe1158c24810b016c046803f010a02ce44b8748810b157c66680128073006c1c08c4517d602140598035007200cc0388bbd18722e6c09e815b08aa3f9c6248c410ee216742368cdc816701a43b787710faa1fdc4328c35189a02cc19c8b8b18a20a3423990091ee2066c0f040b3863630a2042cbeb007e006c395872306f20d241c9807100d21dbc3b887d50fee3dc44328c51189a186c43f40718dba00d40198037177a2e6c0428c1080d748dc009403d811a01ac02d8b81001e2d9402f801705162d7c0f18b89007e1c8c36d861b007a2dec20d8b850b5e13e4147403d811a01ac02d8b81001e2d9402f80170516078c5c4803d16f20384381882716ea3dec43f8b8c80d700f402d872908c200f402d8b8100d61ca4234808d007e005c30d8695171a35b440286bf001e1b0c0e386df00e2028c5ac40718e52043488593690d0e040c0bb406b900a006c007823702ae006c0078805046e0ce4046803f002e016c5c0861b0d2a2e346b68b6916c6097c395872904fa1b7439186db170a1b842d784b10162269201ec80500b6023401f8425170a00f40388b850dbe01ac5ad8b5880e31c8c36d84d9286500f6007808d007e006c208807101aa2d945bd85e500b62e042378425170a08dc30d8b630772005c14580e10e561ca4059843508aa35b4477828516ae2da401e80bf0f9e20947c486e1093d02fe0d788670f5202fc0d940b38672016c5c280b300d6053c5ac40b3970a1c8c36084d909b62e247b78195092616bc26b4071811a00fc007841116f62d945b181af002e316c2b187b916ae3f34038408d802e)))) (q (q (ReplayFast.packedGroup 6 0x140b840a3800a378a04fc005029102760028d1881270014492408d800a49ba045c0051d510216002909a81030014573407d800a346a03dc00517d901e60028d4e80e700147564071800a03fa036c0050e5d01ae00286d880d326ac82f89b080cf3e84510401980d200c40338013000a006432d8ea90d9e1b1436686d1059221ac87e92fb0f0e069c87d8761283e0f947d1860c80d300c408480671eba222c3af80691442256c0098353044a44143088a1c80d300c47ae88831d3e22143f787db0046004c0a991391e0219842af93031c3e08e422884550b5a3a5c868810d10fa2712033c6210061014600287431d52243c1b087591f2a0cb412188a5283e3dd401293a70b5a034c0b24031816200c4011821d13c20014028801900ce14040098a1b1322295403487fb21da46746878b0080d31f6c3f781fd28263a5c393825f20e616aa033cf0711061f8c08882d880a3006438c862f000a004c52a909b00362c02018c03f0062014446193f511863c1c44187e3251e286a031c00501023aa2028c0511e0e22143ed80311186402c1a4836100261d0c487875901520a642d69211229e4e9a028c50127a2004a01dc20d002500c6009800500a200c446189f50e860d848d882a480630b5c3a0801307e6061a012c03100260094031803b000a0d84072805100961cf41a5890f0eb222941a188771d510136265803e80770094018836100461864311803b165627bc53382e1009a0714815932b166501360028031004a1cf4033403b800a009401886270c461cf4011803b165e27c4535804d00cf03f4756404d91da268a01dc031004a092c012862300c600fc01d80cf162100ee031803f1dc6199c06780250062189c3118619004623ec5918f93067a40f40394031806208a40124031804600ec018804d13d900c6011803b004a06c401d80250c4e00c44f8405d8cca2792020c33d002500ee020803b00ce017457781d315d50176009804d00ba26740128067133e00ec4d18031819e00c2033c61900490176012861900ba010403380250c4e2bba033c005004a1cec0a486930d0e019c03c8b3280cf0014012866700ce3ab2031c62b0049017600280250e760de44468eac809b188c0124041804a188c574403b8c4e00965788f5d004a220c74f801327863c4a012c025021200ec0128af100823d744428861097a008c4f2805d0ce227b201dc02515e201047ae888510c212f4371803b166e0f34597403b95e200940208f5d11161d7c44287db097a00ec5969169039202aa01dc04115e23d7401288831d3e222c3af91d3237a466415484970abe051a010cf811f4e0724010402595e201040268063007600948d889a0804b2bc4012918b153e4724596403b80d201040268af11eba22143ed80631f0229a48e98af11eba22143ed80631f020bcc026896d055a00ea034caf1009a01040128f5d11063a7c44288610dc601a4308806b1e222682035c2ad04be2a8c8db8aa080d32bc46bf91d30c222cca031c04d15e20094020802313a227948e4895280bb059c4f6404d809a008c4f8404d95e2010417981ad166e184437a8b3480832bc40118041009a06b4011804d13e22bc47ae888514d61f6c17082f700b70724019404d804a2bc402e80632316016c4be8f5d110a1fbc026823d147d016e578805d00c6462c317805b039a01a4458896d1eba223c40088831d3e22143f78357226a3ebc789837b1d42062c14880dd08fe2f6a034c05d15e2018c7ae888b0ebe22143ed84bd009a02aa031c069004600944e8806315e101a6012802313a22bc47ae888f100246744a9405d8082008c4f68025153e18bc5788a650037006c89a405b95e2010402d404d839219440268af10082008c7ae888b111e200402e806922d246744ce40698ebe27b41ca895280bb008c020804d15e20174031c281138d0176578805ba4a245a4532404d95e201040118025153e45a44e840418082009410e404180822bba024c625007d010657881090c223d74441888f1d3e20048ce90a9133d00ee01289d11f0228fa012c0250076299401189ed15e20d8401ec1fd1d7900ee57888c30666402c0098743121e187c16384a90f9500e616580231182029445c931c804b00e401d8af1087e173c01183610c4227c44d18b37004a3d7444287ef1e1e3cdc9c3403b95e246c4576403986a6004a01ac6610cce0752019cb91056100c6315803e805b0374097402594ca1884535401b8dc63a8478792510eba19b4020825f14c5003e06e8189025d00160028049000a006c03d802d001e1b6c01284d9046a107c30d8221194a324c1238e74804b00140168501046a03d200dc031007e00b4007800500363294637828d004a326c0198c9307f200e4116869318323db40494033800a009464d801b18de003c652802d0db6120c11682211832000c019936516ee0fac56285df192e0e6466184790f6232fc21b8539003631bc01685010e462fcc2d581ef030a161a019c1150009009601f802d07fa100c6498025192100b6007800500361c8c394802d0d6210bc11682350066055401a8221194a000c277803b0bca324a016c0050dba1b6c01e862d046a088411685df005a00ea01ec005086200ca01cc00f000a1af436d80388077001400d8047183231bc0018563174900e611081fa8067001411a8c9e801f) (q (ReplayFast.packedGroup 6 0x2bc11c80ab0492019a057c355013302643f840ab8ca6306c01a93cc80ef47cc3f6807722ce019c11c856f014902460488048813701fc85440998fce4a3a048cc87055a02bc00c4089843a008c01e8081087601243108019039e195c7c092530fbe1f6411c8099108e3a7c3a94085809e1e0c07180839cae36a42a38e5080fb03846c8406d80460202034c349003d018e16f86ef1b39009605b801b017e00942c1404f81d2396a00fc74300d2013c00f90fd092e243c1998361041a012c3a1806700c600c474484af04a61ef46f4801907aa02249944063a2f2007e03e83330abe013c011804b00f61d0c1b0820d00d24ba40338197179201b46f4801900c6007c04882d30155018e0338f410e6e026c44d87db00c501f6027890e80c7010c17c404f80c608c41b087430c3e0214027406380c6402c1828f4f11fa020a031c2310eb1012e315834b00460d84025890f0eb21ecc031807c81c3341c0738d92811702dc070407b821a0d840be8f4b021a022c076874300460834024807b06c205f40b080690f92006401381cf167200f2076c023069618ac031407b821a0d840be874322f20b5c1cb92e900f606445e440e99cca151c6d640278122009a01fc3fd007d039e1fd803e81c70ffc01f40db880200fa06cc405007d0356203803e81a70fe401f40d1881200fa067c3d3007d00962bc8024817f15ec01240b7899a0092058c3a91bdd02562418cf6804f0254033809b13ce009c05291b70dd621849dd40278c22009c00c40a381464172021c2e105be010a057c0770c220292056c611003300645814035803200d2055c0190261022600c8088814b0064584409b8032255a04cc0190b6d025e00c8efc812b00644e54081803227a2033c0191619017600c8a22809300644cc4043803227fa01ec01914b900c600c8b0e8043006416b80ac803f00644da86651365006e2a980248033006c08480188037006402e801f06ce00f452a4019802600c400c821d06a600c430880310c42006a00cc0310c420064018861100370f9475040198062188402e801f0c5e1c6432785bd044607b40108f071116220c3af88350032025401f8043039218440a980970d9602045478449004a012400d8a570cce13148e5898a80932c1c2628ae280873c1c445875f110a1f1c02e8aad14b600c4057896a803300c402e86e3003207247d08067016e256a010c0310c42010c0108048812b189401840218062193c2de81ed04461c6437185150a1200847ae888b0ebe02540e4861102a61b2c04b808113162b7c8828ae2812f00c43088f5d11161d7c02e92cf047244d452b896b220a296a04acf5d110a1f6c02e8f81012a04b449140958062262c05b8ae2804300c451080190042256a021c05d061e0b8c00cc625003100c6009802300623d7444287db003e2a443f7888f100201744418e9f00860842018c01f1322017452a82e1002600c47ae81eb110a2bfc3f792aa8063007c52a805d00623c1c0688884806300c400987430a023f7a042c759121e507c25790fc80bb004c01180bf13ce025c01180bf13ce0174084895106a606741568d7f0c22056202ec01f0709015e68280248087033c7c04021839202da00fc0211eba221443085b500ba007c8b481c9097a0eea010c01f22d23d7444284bd0086222c3af87ef0fb6017401080568087007c141805d010a026c00f8f5d110a1fbc3ed80210086296a042d28300b9015e0e49267059e02ac53f401f80463d7444284bd003e059c0e4886113ca01742da83ba80730c0486a401f80ba1c6401c8043003e0214009404380ba02c42598f5d11161d7c44284bd0d26017438c8073014a0d9c32f870503021d1404a81c924ce196415486990cc243640c1817f00ae010a04ac0a506ce197c2ea85d70b620ee404a90810cb2119c90881e502ee05ac0bf4039804602c47ae8885097a017416580a524ce07240b385d70772207401c405d80ba034c45d88c280d30d84049405d80ba265c02e80d5013201a44b840999eba222c3af91bd01b601a604c80d311863d74442805d01aa0ccc3f7830f01c6036403440e38dc63d744428861110616d4332920925ee48cc2af853b098610d4070c5510049036e06a80d300ba3d744428861097a0de44b88ff51a961f148e940d98416000c0908c9481ab026c069409981a6230c199802300ba417c4aa820b0006253406a809913c903564618f5d11161d7c4428861061e0de48de8d4b047e474a02ec0d311863d7444280130406035406c802303d6017206ccf5d110a080c00f40d59eba2214101801f01a6008c4618f5d11161d7c34c869701c22214101801310c212f41bc81eb13ca059c9d8937281a7008c10e80d3017e3d748c5888f13ce20048ce40d3843a008c05f8f5d110a220c3f78e9f01a625344f38ea11e261b8c82f8f110cc225544f290ff0b8600947be853d256d034e0098f5d110a1f6c3f788831d3e223c400916912d6033e7d78f0f226a0d5c3bf8f1306f60374079890d0e4e157c3cc85ab0f821f542808f73221e2bea05fd0470025018e0b4803f0e5a1c7c80580e500c61d644878343009602fc14c921080a31d0c7a28529114a013e3ac8f45032e063c028804f21f901b632b874100d901ae2f885fb00d5032e7278e490a8e369a05fc73b0b5a0fd40db86191ed5001600293e48167) (ReplayFast.packedGroup 6 0x13bc0ba8027004200940998755020a43dc02687b3011a3bd402b803108a605ea012c021001a010401d802901be4a9427584ef02ea019c01380c50172031c8ee804d17aa083c012808501220e9c7ea809f010100a6006802900d2004a014c00d03564cec09c8137018a00a40828787006e01ac1074037827204dc02c802706ce0204011803b0dfa08da013c08b001a00dc0aa9346803301b4032809511b5003601e8019003a01d4006803b0042007c011802700a601c403791dd0e3a01ec75c90f717aa04cc04184ff1d8a182405d80eb041e057c11b81b900f1020e01d84cf01620c2c0af407b804e01bc392801f00ea003403880210106120c774919e804f01d4006808901d6007c04b8ec500424d94013803b1c7643dc0ca807a812f025c009408980ea003400f809d0bce022404b91dc813b390c9a98503012f01942d54091807a43dc1d3931b061608da03ac49700ea004a047c45b0019022e0388012807f023c04580d1007e34ca047cd371cee036c740408b9a72038c73c40198032004a044c02b21dd021e03280128107009c71d40518106014496040839aae0bfc03c40198a5e006201cc0390aad020601c849480f73d5c00c4077a06e006203ad34b003101c65e5801880df3f8400c406d8a4e0062034c52b0031019e28e801880cb1cec00c405d8e22006202dc6fb0031014e37c8018809f00e410e404b80722aa2022c715003101063898018806f028400c402f80721f4a015c34f0031007601c836e801b00643158019001a010402d400d803a08b400c802b003a016c0068525193a008c38786190c460fc402680b311c645da015c03900b9007600c8627003200e402d800d0a4a00ac0fb8045046e186400e815d07e2399c06180c9017a012a00ec0190056011430c8de51a5200dc01781af003a371a025c0c705b60f943298250808b00340aa805a803b34a472d8e53074211d402580d700ca1d9c7b2880320c210e400e8e66805f016c0068de5005606bc0fb8021005e055411b402f803200e402d800d0a4a2ddc729804b046634a402684551af6152c66a825d0ece155c7b290611ccd00ae001822100323794006804b1a521c3c10d86190c4638ac9bc87670ed2200c211802b1ca6013487b8bd5101a35ec043805308aa117c0178e5b07320eac23a8439008a09b474a869c808b18bc104825b0d0e1a72015c01900b600342928c9d02da027410481be801b006430c8e6300b6019c774800d1a5203547258581246a123c045804f00321d5c392929508c900360338221000608b46f28045061e00341f883ef018e00ac09d400d8032019c774805b0eae0034392807500de01a40388e6707ca190c0c08127171d011600c806700b6189c03a806f00d201c47338045246a01b41f24045803201a40388e67052601dc06380c3035e017c7748e5b00b6188c7fc87af0e4a392c1ce804507ca080472680f1171d01de02d83f102561812038c4910d1d01b602d8ee900da43641f7406d8032217c7fc406980323ba402d80c1018a03241f883ed1ff20ec43928e4d0d0e0f9473340679cc6394c06d80d31a52392c1198e2b00ce088411684550006379472d80691c820a9c14f8e671c321a742f2885880d301a418780390d123902034c0391cc6036c69482331c56000c14588dd16ce39046e380dd11c206141b940678032398c06d8d290c4e08cc6bd8e2b045a37941108003051606bc9b790af20c2399c03382a71c81019e01c830f0d1e01761db8e4080b7006402d8e630042017472980db01a634a472580471efe08cc6bd8627044208b431d8e2b000637941338e6680bb0064010805b0046017469480470a623f84393850d21a1017600c80211dd2016c731804b01aa392c2c09235074a31b405e80c7091e2f2c0068fe11cce39943938dc70426164c246869080b70064009873b0b5a016c31190f71fa1016e00c801300421cec2d68f6b00b60134023923c80b700640118c9d00b61c3c02e86230c323ba423184610ca20014283405d8046327402d82170099016e9608d5700321c3c028c5d900e1012e6e3803d0046012c694813d028a04fc7318d97011e0134277811d018e450c1f5404b8032012c0e180190c56008c09e82172552011c0bd404b8046371c09e8e630282085c6cb404986760062003c007012a364406c8d9680871bac3768ade807b18ac00c403b8c46006201cc0130032039402540359a0e038c6c940318062032a019c033006a34cc06a8e78806b034c0738d38806739cc69880db1cd900c63c180e70105009e71e80d31c85008630c8018803f189c00cc06d004e00ec013836100621a4c00c80130e860d4c00f8f9f015216b41628021282a2edc6f440198066004c00c802706c201ec034801f05fa01443ef81eb108e3fd4033403380720062018c013006201a40134031804e4b4c0184027804602040198049004e194401e805d043a0ab48ce8b270ff600d43f793248073073c0244033804e022432881810e32008c01e8043010204241708019006607247c08ec90fb2029459086ff0b864f1c836816100e2374c11c8038804f008c01e8067004e020408482e10032016c815402780ce008c01e80890092009c03b803d275a02b203bc2e100ce08ec05280970b7218d202ec0890061010e0368089008600f4018821d00ba02441b380770552))) (q (ReplayFast.packedGroup 5 0x265a003c03d00760014003809b1435000e0108159000600f401d801f13c2279c003d111002e3c2a001c00d009e001400f8021002a007471980090006255415689f680070014012800d003a34e45b98007123600840278019007a00047e58e851142028c400803306fa000c3a84009800a0024006801d1c1600446f581af002a38cc14580251a722dcc010801f003200f412e8fcf0f4e2f347b281ff00023a1434380a30c5e00fc122838d049a3882000c0050002199c00f8a20801701dc00940018002008c333801f13cd000633b86670cf21bac000800b009e009c02f800e801745c4000c667001600ec00082df0cce006c76f80290055006e04c86eb0002178c5ae866700fe3c04015855f05be3cb495081610ff621ec2a284c3003500ae00f8a7480531f943f387db0fde1ff410c40018cce0004005c03b003e012a000c2df0cce19e437580290002002c053831516ba1f9c0eb87fd0f564f6c1bd40298cce19dc33c86eb001f4a3c3b187e711421ff439a837d001e0dea013c5b305be1bac031831103e206243f487e710a21ff42f5837b00c200b2001c0510005009611a80028033017400140158462000a008c22b0005003602280028013087c00140078056000a002c0490007007c009803b004201c4006806d0046013c00189e113ce05644ed8667008616cc06790150b8a215c42781c9097a21c483e91cb077219644a840038006004c032802100ee1a1c1f28ca700e5000e009804f007600840068069000624dc49d893503a62452001c013009e00ec0108071001a01b42c480150006264c4c88997131622b42d980cf202a2b6c42e884f0ad6159c2b4880110e23bac7db883103b1000e009802100e2003403680110012000c0028007006a023c03e4005804a1ecc032803b00420034034805b0046141c0bc80930009000e00980110012009c01d802100e200340368019043600bc040803900060fc408e8d891b36364c0e785e515f9009e012800d00d201c402d811b00760084036802300aa4cdc003807c8033004411b829d03510046011800d00d201b40238233045a0884001821700210056009800d00d201b40138015008e0434038800d00d24aa40bd401580260084038800d00da00244c9898b0032033c692400980260054027803b004201c4006806d055a3474113821b005e00e468a83f10012073c57e401580760084038800d00da008c1348b01132e34940e783ef002a3452013c04f007604fc0138b01132e080c97f4027809e00ec01080270cce2bf44c982031625009e03880430f16013a008c025061e363c00880b51b11009600f800d007600a406f92a509d6) (q (ReplayFast.packedGroup 2 0xec01080010006001450e92c5003e013c0008a1d15fa000c58383e5190e002c4c94001800a007c0038a21000600049624007801a00940038b73010e001400180090002013c4738073258a256a004c04f0022005401d80051436499c0668990800f000c0088015003e00ec0028007160228842d981bd24ce) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36232 : (runProg 6 (evenMask 217) (s36232,get4 s36232 0) p36232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h63 h64 h75 h78 h80 h84 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s36232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),(R (R Z5433 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,(R Z6328 u80 80),Z1827,Z1827⟩,⟨Z2652,(R Z7592 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R Z5582 u93 93),Z1126,Z1126⟩,⟨(R u71 Z2007 71),Z6516,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2855,(R Z7787 u31 31),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),Z4636,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5776 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5245,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6010,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),(R Z7005 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5470 u42 42) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1856 116),Z6376,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7656 u31 31),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3886,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1171 71),Z5627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u38 38),(R Z6558 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u78 Z483 78),Z4810,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u75 Z1379 75),Z5811,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2276,(R (R Z6839 u28 28) u31 31),Z2276,Z2276⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z779 u14 14),Z5288,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1672 1),Z6058,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2486,Z7314,Z2486,Z2486⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,(R Z5516 u93 93),Z1041,Z1041⟩,⟨(R u102 Z1899 102),Z6426,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2761,(R (R Z7736 u28 28) u31 31),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z325 71),(R Z4316 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R (R Z5669 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2081,Z6602,Z2081,Z2081⟩,(R u121 Z2952 121)⟩,⟨⟨Z559,Z4870,Z559,Z559⟩,⟨Z1432,Z5843,Z1432,Z1432⟩,⟨(R u46 Z2302 46),Z6859,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z853 65),(R Z5327 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1739 102),Z6126,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2542 121),(R Z7418 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5552 u93 93),Z1079,Z1079⟩,⟨(R (R u102 Z1971 102) u110 110),Z6472,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2825,(R Z7758 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4568 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5757 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u11 11),Z6644,(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3018⟩,⟨⟨Z599,Z5216,Z599,Z599⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5972 u80 80),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2402,Z6896,Z2402,Z2402⟩,Z3337⟩,⟨⟨Z899,(R (R Z5376 u42 42) u106 106),Z899,Z899⟩,⟨Z1792,Z6276,Z1792,Z1792⟩,⟨Z2625,(R Z7523 u28 28),Z2625,Z2625⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z948 84),Z5439,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1836,(R Z6338 u80 80),Z1836,Z1836⟩,⟨Z2658,(R Z7599 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5594,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6530,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u127 127),Z7799,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4665,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R (R Z5781 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2250,(R Z6769 u28 28),Z2250,Z2250⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z714 7),Z5254,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z6018,Z1643,Z1643⟩,⟨Z2454,(R Z7085 u28 28),Z2454,Z2454⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z5479,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1860 116),Z6400,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7691 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4205,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5640,Z1182,Z1182⟩,⟨(R u102 Z2058 102),(R Z6570 u31 31),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2914⟩,⟨⟨(R u75 Z525 75),Z4834,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨Z2286,(R Z6843 u28 28),Z2286,Z2286⟩,(R u126 Z3204 126)⟩,⟨⟨Z783,Z5301,Z783,Z783⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7355 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5527 u93 93),Z1049,Z1049⟩,⟨(R u102 Z1905 102),Z6434,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2770,(R Z7742 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z332 71),Z4357,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,Z5675,Z1217,Z1217⟩,⟨(R u57 Z2099 57),Z6612,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4894,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R u84 Z1437 84),Z5855,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2332,Z6874,Z2332,Z2332⟩,Z3318⟩,⟨⟨Z864,(R Z5335 u93 93),Z864,Z864⟩,⟨(R u102 Z1757 102),Z6168,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5562 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6480,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2832,(R Z7763 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4577 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6658,Z2221,Z2221⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z623 u14 14),(R Z5223 u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1584,Z5982,Z1584,Z1584⟩,⟨(R u63 Z2418 63),Z6926,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3352⟩,⟨⟨(R u84 Z904 84),(R (R Z5380 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R Z6294 u80 80),Z1808,Z1808⟩,⟨(R Z2635 u52 52),(R Z7533 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),Z5450,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1847 116),Z6350,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7643 u28 28) u31 31),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3866,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5611 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6538 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u127 127),Z7850,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z454,Z4716,Z454,Z454⟩,⟨(R (R Z1363 u28 28) u31 31),Z5790,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2260,Z6794,Z2260,Z2260⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z746 71),(R (R Z5271 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u80 80),Z6030,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2459,(R Z7129 u28 28),Z2459,Z2459⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3699,Z35,Z35⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5497,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1864 116),(R Z6410 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2735,(R Z7699 u31 31),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),Z4221,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,Z5648,Z1202,Z1202⟩,⟨(R u102 Z2068 102),(R Z6580 u31 31),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z2928⟩,⟨⟨(R u75 Z538 75),(R (R Z4859 u42 42) u106 106),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1424,Z5826,Z1424,Z1424⟩,⟨(R Z2291 u106 106),(R Z6848 u31 31),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z817 1),Z5307,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6082,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z7364 u31 31),Z2507,Z2507⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1062,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1062,Z1062⟩,⟨(R u102 Z1951 102),Z6446,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7748 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5685,Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z6620,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u75 Z576 75),(R (R Z5198 u42 42) u106 106),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1443,Z5864,Z1443,Z1443⟩,⟨(R Z2342 u110 110),Z6888,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3322⟩,⟨⟨Z883,Z5344,Z883,Z883⟩,⟨Z1771,Z6248,Z1771,Z1771⟩,⟨Z2570,(R Z7474 u80 80),Z2570,Z2570⟩,Z3547⟩⟩,⟨⟨⟨Z182,Z3828,Z182,Z182⟩,⟨Z1107,(R Z5570 u93 93),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z6496 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,(R Z7771 u31 31),Z2837,Z2837⟩⟩,⟨⟨Z387,(R (R Z4583 u42 42) u106 106),Z387,Z387⟩,⟨(R Z1282 u93 93),(R (R Z5766 u42 42) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u75 Z2225 75),Z6674,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z651 u93 93),(R Z5231 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5990 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2429,(R Z6961 u28 28),Z2429,Z2429⟩,Z3359⟩,⟨⟨Z909,Z5394,Z909,Z909⟩,⟨(R Z1816 u67 67),(R Z6308 u80 80),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u116 Z2643 116),Z7552,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R (R Z5466 u42 42) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1851,(R Z6362 u28 28),Z1851,Z1851⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7647 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3881,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),(R (R Z5615 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,(R Z6548 u28 28),Z2036,Z2036⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u78 Z472 78),Z4780,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1372,Z5799,Z1372,Z1372⟩,⟨(R Z2264 u42 42),Z6812,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z764,(R (R Z5275 u42 42) u106 106),Z764,Z764⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,⟨(R u46 Z2467 46),(R Z7133 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5506,Z1023,Z1023⟩,⟨(R Z1894 u38 38),Z6418,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7729,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1206,(R (R Z5665 u42 42) u106 106),Z1206,Z1206⟩,⟨(R u102 Z2072 102),(R Z6588 u31 31),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z4864 u42 42) u106 106),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u84 Z1428 84),Z5833,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2295,(R Z6852 u31 31),Z2295,Z2295⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z845 65),Z5315,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7387,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z5547 u42 42) u93 93) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1962 102),(R Z6456 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 Z2813 126),(R Z7753 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4485,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,(R (R Z5753 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2189,Z6632,Z2189,Z2189⟩,(R u121 Z2964 121)⟩,⟨⟨Z587,Z5210,Z587,Z587⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5958,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2347,(R Z6892 u31 31),Z2347,Z2347⟩,Z3326⟩,⟨⟨(R u84 Z891 84),Z5358,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,(R Z6260 u31 31),Z1788,Z1788⟩,⟨(R u116 Z2589 116),(R Z7491 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3833,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1121,(R Z5577 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2843 63),(R Z7778 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4624,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5771 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u75 Z2233 75),Z6690,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u78 Z695 78),(R (R Z5237 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨Z2438,(R Z6995 u28 28),Z2438,Z2438⟩,Z3376⟩,⟨⟨Z932,Z5413,Z932,Z932⟩,⟨Z1820,(R Z6318 u80 80),Z1820,Z1820⟩,⟨(R u116 Z2647 116),(R (R Z7588 u28 28) u31 31),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5434,Z943,Z943⟩,⟨Z1829,(R Z6330 u80 80),Z1829,Z1829⟩,⟨Z2655,(R Z7593 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5584 u93 93),Z1127,Z1127⟩,⟨(R u71 Z2010 71),Z6518,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,(R Z7791 u31 31),Z2863,Z2863⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4649,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1328,(R (R Z5777 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2247,Z6719,Z2247,Z2247⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5248 u42 42) u106 106),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1634,Z6012,Z1634,Z1634⟩,⟨(R Z2451 u127 127),Z7018,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R (R Z5471 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1857,Z6380,Z1857,Z1857⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7659 u31 31),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u102 Z292 102),Z4028,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),Z5628,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u38 38),(R Z6560 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u116 Z2910 116)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u75 Z1381 75),Z5817,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2277,(R Z6840 u28 28),Z2277,Z2277⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z780 u14 14),Z5289,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1674 1),Z6060,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2488,(R Z7322 u28 28),Z2488,Z2488⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3743,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5519 u93 93),Z1044,Z1044⟩,⟨(R u102 Z1900 102),Z6428,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2766,(R (R Z7737 u28 28) u31 31),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4329 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R (R Z5670 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,(R u121 Z2953 121)⟩,⟨⟨Z561,Z4872,Z561,Z561⟩,⟨Z1433,Z5844,Z1433,Z1433⟩,⟨(R u46 Z2304 46),Z6864,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z854 65),(R Z5328 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1744 102),Z6128,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2544 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨Z1082,(R Z5559 u93 93),Z1082,Z1082⟩,⟨(R (R u102 Z1972 102) u110 110),Z6474,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2826,(R Z7759 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4569 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R (R Z5758 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z6652,Z2217,Z2217⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z615,Z5217,Z615,Z615⟩,⟨(R u126 Z1544 126),Z5974,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u63 Z2404 63),Z6897,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3339⟩,⟨⟨(R u84 Z901 84),(R (R Z5377 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1793,Z6280,Z1793,Z1793⟩,⟨Z2626,(R Z7525 u28 28),Z2626,Z2626⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z952 84),Z5441,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1844 u52 52),(R Z6340 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2659,(R Z7601 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5608 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6532,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,Z7808,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z431 65),Z4693,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R (R Z5783 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2251,(R (R Z6783 u28 28) u80 80),Z2251,Z2251⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z720 7),(R (R Z5268 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z6020,Z1650,Z1650⟩,⟨(R u46 Z2455 46),(R Z7097 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5486,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1861 116),Z6404,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7692 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4208,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,Z5641,Z1191,Z1191⟩,⟨(R u102 Z2059 102),(R Z6572 u31 31),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u75 Z526 75),(R (R Z4839 u42 42) u106 106),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1421,Z5823,Z1421,Z1421⟩,⟨Z2287,(R Z6844 u28 28),Z2287,Z2287⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z784 u14 14),Z5303,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1695 65),Z6074,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7356 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,(R Z5528 u93 93),Z1050,Z1050⟩,⟨Z1911,Z6436,Z1911,Z1911⟩,⟨Z2771,(R Z7743 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4359,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1219 84),Z5676,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2105 u42 42),Z6614,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z571 u11 11) u28 28),Z4898,(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨(R u84 Z1438 84),Z5858,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,Z3319⟩,⟨⟨Z871,(R Z5338 u93 93),Z871,Z871⟩,⟨(R Z1762 u106 106),(R Z6236 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2551 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3534⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3824,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5563 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z6484,Z1977,Z1977⟩,⟨(R u63 Z2833 63),(R Z7765 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4579 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R Z5763 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2222 75),Z6660,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1585,Z5984,Z1585,Z1585⟩,⟨(R u63 Z2420 63),(R (R Z6936 u28 28) u80 80),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3353⟩,⟨⟨(R u84 Z905 84),Z5385,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1813 u67 67),(R Z6298 u80 80),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2637 u52 52),(R Z7535 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),Z5451,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R u116 Z2697 116),(R Z7644 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3868,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1148 7),(R (R Z5612 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6542 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2878⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4724,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u31 31),Z5793,(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z1364 u11 11) u28 28) u31 31)⟩,⟨Z2261,Z6795,Z2261,Z2261⟩,(R u116 Z3114 116)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5272 u42 42) u106 106),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1656 u80 80),Z6032,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2461,(R Z7130 u28 28),Z2461,Z2461⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5500,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1866,(R Z6412 u28 28),Z1866,Z1866⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7701 u31 31),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4236,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),Z5650,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2069 102),(R Z6582 u31 31),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4861 u42 42) u106 106),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u84 Z1425 84),Z5828,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2292 u106 106),(R Z6849 u31 31),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z823 1),Z5308,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6084,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z7379,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1954 102),Z6448,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2807 126),(R Z7749 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4432 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5698,Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u75 Z580 75),Z5200,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1464,Z5866,Z1464,Z1464⟩,⟨(R Z2344 u110 110),Z6889,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3323⟩,⟨⟨Z884,Z5345,Z884,Z884⟩,⟨Z1773,Z6252,Z1773,Z1773⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7475 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3829,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1108,(R Z5573 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z6498 u31 31),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,(R Z7772 u31 31),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4584 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5768 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2226,Z6678,Z2226,Z2226⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z683 78),(R Z5232 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5992 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2431,(R Z6972 u28 28),Z2431,Z2431⟩,Z3372⟩,⟨⟨Z910,Z5397,Z910,Z910⟩,⟨(R Z1817 u67 67),(R (R Z6310 u28 28) u80 80),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2644 116),(R Z7568 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5467 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1852 116),(R Z6368 u31 31),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7648 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3882,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1165 71),Z5620,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,(R Z6550 u28 28),Z2038,Z2038⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u78 Z477 78),(R (R Z4789 u42 42) u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u75 Z1373 75),Z5800,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2273,Z6818,Z2273,Z2273⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z768,Z5281,Z768,Z768⟩,⟨(R u1 Z1663 1),Z6050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2469 46),(R Z7136 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5509 u93 93),Z1032,Z1032⟩,⟨(R Z1895 u38 38),Z6420,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2746,(R (R Z7733 u28 28) u31 31),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z321 71),(R Z4260 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R (R Z5666 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2073,(R Z6592 u31 31),Z2073,Z2073⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4865 u42 42) u106 106),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u84 Z1429 84),Z5835,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2297 46),(R Z6855 u31 31),(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z847 65),(R (R Z5317 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z6114,Z1715,Z1715⟩,⟨(R u57 Z2522 57),(R Z7405 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3517⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,⟨(R Z1075 u93 93),(R (R (R Z5548 u42 42) u93 93) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1963 102),(R Z6460 u31 31),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7754 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4492,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,(R (R Z5754 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z588,(R (R Z5212 u42 42) u106 106),Z588,Z588⟩,⟨(R (R Z1472 u30 30) u61 61),Z5966,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6893,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3328⟩,⟨⟨(R u84 Z892 84),(R (R Z5373 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,Z6264,Z1789,Z1789⟩,⟨(R u116 Z2602 116),(R Z7502 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3835,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1123,(R Z5578 u93 93),Z1123,Z1123⟩,⟨(R u7 Z1995 7),Z6508,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z7782 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4628,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5772 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u75 Z2234 75),Z6698,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5238,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6002,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2440,(R Z6996 u28 28),Z2440,Z2440⟩,Z3378⟩,⟨⟨Z935,(R (R (R Z5421 u42 42) u93 93) u106 106),Z935,Z935⟩,⟨Z1822,(R Z6322 u80 80),Z1822,Z1822⟩,⟨(R u116 Z2648 116),(R Z7589 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5436,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,(R Z6332 u80 80),Z1831,Z1831⟩,⟨Z2656,(R Z7594 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R Z5588 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u71 Z2012 71),Z6520,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,(R Z7793 u31 31),Z2864,Z2864⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4656,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1336,(R (R Z5779 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2248,Z6720,Z2248,Z2248⟩,Z3071⟩,⟨⟨Z705,Z5249,Z705,Z705⟩,⟨Z1637,Z6014,Z1637,Z1637⟩,⟨(R Z2452 u127 127),Z7031,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),Z5476,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1858 116),Z6382,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7682,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4036,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1174 71),Z5633,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,(R Z6566 u28 28),Z2055,Z2055⟩,(R u116 Z2911 116)⟩,⟨⟨(R u75 Z522 75),(R Z4817 u93 93),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1384 75),Z5819,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2278,(R Z6841 u28 28),Z2278,Z2278⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z781 u14 14),Z5292,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u65 Z1689 65),(R Z6062 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,Z7326,Z2497,Z2497⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1046,Z1046⟩,⟨(R u102 Z1902 102),Z6430,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2767,(R (R Z7740 u28 28) u31 31),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4331 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),Z5673,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),Z6608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2954 121)⟩,⟨⟨Z564,Z4885,Z564,Z564⟩,⟨(R u84 Z1434 84),Z5847,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2308,Z6865,Z2308,Z2308⟩,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1750 102),(R Z6130 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2547 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3527⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R Z5560 u93 93),Z1088,Z1088⟩,⟨(R (R u102 Z1974 102) u110 110),Z6476,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u63 Z2827 63),(R Z7760 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4571 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z5759 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u75 Z2219 75),Z6654,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u57 Z3020 57)⟩,⟨⟨Z618,Z5218,Z618,Z618⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5978,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u63 Z2407 63),Z6898,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3341⟩,⟨⟨(R u84 Z902 84),(R (R Z5378 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1794,Z6284,Z1794,Z1794⟩,⟨Z2632,(R Z7526 u28 28),Z2632,Z2632⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z958,(R (R Z5444 u42 42) u106 106),Z958,Z958⟩,⟨Z1845,(R Z6346 u80 80),Z1845,Z1845⟩,⟨Z2665,(R Z7604 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5609 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R (R Z6534 u28 28) u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u127 127),Z7823,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z440,Z4709,Z440,Z440⟩,⟨Z1340,(R (R Z5784 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2252,(R Z6787 u80 80),Z2252,Z2252⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5269 u42 42) u106 106),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1653 u80 80),Z6026,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u46 Z2456 46),Z7101,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5492,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1862,Z6406,Z1862,Z1862⟩,⟨(R u116 Z2713 116),(R Z7693 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4213 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,Z5643,Z1197,Z1197⟩,⟨Z2061,(R Z6574 u31 31),Z2061,Z2061⟩,(R u116 Z2921 116)⟩,⟨⟨(R u75 Z529 75),Z4840,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u84 Z1422 84),Z5824,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2289 u106 106),(R Z6845 u28 28),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u126 Z3208 126)⟩,⟨⟨Z811,Z5304,Z811,Z811⟩,⟨(R u65 Z1698 65),Z6076,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7357 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z5530 u93 93),Z1053,Z1053⟩,⟨Z1914,Z6438,Z1914,Z1914⟩,⟨(R u126 Z2800 126),(R Z7744 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,(R (R (R Z4383 u42 42) u93 93) u106 106),Z334,Z334⟩,⟨(R u84 Z1220 84),Z5677,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2121 121),Z6616,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u75 Z574 75),(R Z5194 u93 93),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1439,Z5860,Z1439,Z1439⟩,⟨Z2336,(R Z6886 u80 80),Z2336,Z2336⟩,Z3320⟩,⟨⟨Z873,Z5340,Z873,Z873⟩,⟨Z1765,Z6240,Z1765,Z1765⟩,⟨Z2556,(R (R Z7455 u31 31) u80 80),Z2556,Z2556⟩,Z3545⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3826,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,(R Z5566 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2834 63),(R Z7769 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4580 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R (R Z5764 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6664,Z2223,Z2223⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u78 Z629 78),(R Z5227 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1600 u93 93),Z5986,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,(R Z6940 u80 80),Z2423,Z2423⟩,Z3355⟩,⟨⟨(R u84 Z906 84),Z5391,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u67 67),(R Z6300 u80 80),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2640 116),(R Z7538 u31 31),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5464 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1849,Z6358,Z1849,Z1849⟩,⟨(R u116 Z2698 116),(R Z7645 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5613 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,(R Z6544 u28 28),Z2024,Z2024⟩,Z2888⟩,⟨⟨(R u78 Z467 78),(R (R Z4774 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5794,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2262,(R Z6796 u28 28),Z2262,Z2262⟩,(R u116 Z3117 116)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5273 u42 42) u106 106),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1657 u80 80),(R Z6044 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2463,(R Z7131 u28 28),Z2463,Z2463⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5501,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1871,(R Z6414 u31 31),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7704 u31 31),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4240,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1204 u20 20),(R (R Z5663 u42 42) u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u102 Z2070 102),(R Z6584 u31 31),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4862 u42 42) u106 106),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1426,Z5829,Z1426,Z1426⟩,⟨Z2293,(R Z6850 u31 31),Z2293,Z2293⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z827 1),Z5310,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z6086,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z7383,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1072,Z1072⟩,⟨(R u102 Z1957 102),Z6452,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2809 126),(R Z7750 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4477,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),Z5699,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u75 Z581 75),Z5203,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5869,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u110 110),Z6890,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3324⟩,⟨⟨(R Z885 u20 20),(R (R Z5353 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,(R Z6254 u28 28),Z1782,Z1782⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7476 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3830,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1110,(R Z5574 u93 93),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z6500 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2839 63),(R Z7776 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z395 1),Z4600,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1296,(R (R Z5769 u42 42) u106 106),Z1296,Z1296⟩,⟨(R u75 Z2228 75),Z6680,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u78 Z684 78),(R Z5233 u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1604 u127 127),(R Z5994 u31 31),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,(R Z6982 u28 28),Z2432,Z2432⟩,Z3373⟩,⟨⟨Z915,Z5405,Z915,Z915⟩,⟨Z1818,(R (R Z6312 u28 28) u80 80),Z1818,Z1818⟩,⟨(R u116 Z2645 116),(R Z7578 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R Z5468 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1853,Z6370,Z1853,Z1853⟩,⟨(R u116 Z2703 116),(R Z7651 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3883,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),Z5622,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z6552 u28 28),Z2047,Z2047⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u78 Z478 78),(R (R Z4803 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u75 Z1375 75),Z5803,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2274,(R Z6829 u28 28),Z2274,Z2274⟩,(R u126 Z3195 126)⟩,⟨⟨Z775,Z5286,Z775,Z775⟩,⟨(R u1 Z1666 1),Z6052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z7139 u31 31),Z2472,Z2472⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1034,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1034,Z1034⟩,⟨Z1897,Z6422,Z1897,Z1897⟩,⟨Z2757,(R (R Z7734 u28 28) u31 31),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),Z4265,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1208 u20 20),(R (R Z5667 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2074,(R Z6598 u31 31),Z2074,Z2074⟩,(R u121 Z2949 121)⟩,⟨⟨Z546,(R (R Z4866 u42 42) u106 106),Z546,Z546⟩,⟨Z1430,Z5839,Z1430,Z1430⟩,⟨(R u46 Z2299 46),Z6856,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z849 65),Z5322,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6118,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2538 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1076,Z1076⟩,⟨(R u102 Z1966 102),Z6464,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2816 126),(R Z7755 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4500,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5755 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2210,Z6636,Z2210,Z2210⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z592,Z5213,Z592,Z592⟩,⟨(R u126 Z1539 126),Z5968,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6894,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3333⟩,⟨⟨(R u84 Z894 84),(R (R Z5374 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,Z6268,Z1790,Z1790⟩,⟨Z2611,(R Z7512 u28 28),Z2611,Z2611⟩,Z3566⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3837,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1124,(R Z5579 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z6512,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,(R Z7783 u31 31),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),Z4632,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5774 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u75 Z2235 75),Z6708,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5239,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6006,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2448 u127 127),(R Z6997 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3380⟩,⟨⟨(R Z938 u20 20),(R Z5425 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1823,(R Z6324 u80 80),Z1823,Z1823⟩,⟨(R u116 Z2649 116),(R Z7590 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),Z5438,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1833,(R Z6334 u80 80),Z1833,Z1833⟩,⟨Z2657,(R Z7596 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5589,Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z6524,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2872 u127 127),Z7798,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4661,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1337,(R (R Z5780 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2249,(R Z6738 u28 28),Z2249,Z2249⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),Z5253,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z6016,Z1641,Z1641⟩,⟨(R Z2453 u127 127),(R Z7076 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5478,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1859,Z6386,Z1859,Z1859⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7688 u28 28) u31 31),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4192,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),Z5634,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2057 102),(R Z6568 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z2912⟩,⟨⟨(R u75 Z523 75),(R (R Z4828 u42 42) u106 106),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1386 75),Z5820,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2285,(R Z6842 u28 28),Z2285,Z2285⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z782 u14 14),Z5296,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1692 65),(R Z6068 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),(R Z7354 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R Z5523 u93 93),Z1047,Z1047⟩,⟨(R u102 Z1903 102),Z6432,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2769,(R Z7741 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4332 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),Z5674,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2097 57),Z6610,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z4890,(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u84 Z1435 84),Z5848,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z6869,Z2310,Z2310⟩,Z3317⟩,⟨⟨Z859,(R Z5332 u93 93),Z859,Z859⟩,⟨(R u102 Z1751 102),(R Z6132 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2548 121),(R (R Z7448 u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3528⟩⟩,⟨⟨⟨Z163,Z3821,Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5561 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6478,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z2830 63),(R Z7762 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4572 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z621 u14 14),Z5220,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5980,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u63 Z2413 63),Z6900,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3351⟩,⟨⟨(R u84 Z903 84),(R (R Z5379 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,Z6292,Z1805,Z1805⟩,⟨(R Z2634 u52 52),(R Z7527 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u67 67),Z5449,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1846,(R Z6348 u80 80),Z1846,Z1846⟩,⟨(R u116 Z2695 116),(R Z7633 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5610 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R (R Z6536 u28 28) u31 31),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2876 u127 127),Z7837,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z443,Z4712,Z443,Z443⟩,⟨Z1341,(R (R Z5786 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2259,(R Z6788 u80 80),Z2259,Z2259⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z745 71),(R (R Z5270 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1654,Z6028,Z1654,Z1654⟩,⟨(R u46 Z2458 46),(R Z7118 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3417⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3697,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1013 84),Z5496,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1863 116),Z6408,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2719,(R Z7698 u31 31),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4215 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1198,Z5645,Z1198,Z1198⟩,⟨(R u102 Z2067 102),(R Z6576 u31 31),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u75 Z535 75),Z4842,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1423,Z5825,Z1423,Z1423⟩,⟨(R Z2290 u106 106),(R Z6847 u28 28),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6080,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7358 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1056,Z1056⟩,⟨Z1923,Z6440,Z1923,Z1923⟩,⟨(R u126 Z2803 126),(R Z7745 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4412 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5678,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),Z6618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u75 Z575 75),Z5196,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u84 Z1440 84),Z5863,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2339,Z6887,Z2339,Z2339⟩,Z3321⟩,⟨⟨Z882,(R (R Z5342 u42 42) u106 106),Z882,Z882⟩,⟨Z1768,Z6244,Z1768,Z1768⟩,⟨Z2560,(R Z7468 u80 80),Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1105,(R Z5568 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z6494 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2836 63),(R Z7770 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4581 u42 42) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1277 121),(R (R Z5765 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2224 75),Z6672,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u78 Z632 78),(R Z5230 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5988,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2428,(R Z6949 u28 28),Z2428,Z2428⟩,Z3357⟩,⟨⟨Z908,Z5392,Z908,Z908⟩,⟨(R Z1815 u67 67),(R Z6304 u80 80),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2642 116),Z7546,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R (R Z5465 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1850 116),Z6360,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7646 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3880,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5614 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z6546 u28 28),Z2030,Z2030⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z469,Z4775,Z469,Z469⟩,⟨(R u75 Z1370 75),Z5796,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2263 u42 42),(R Z6808 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3120⟩,⟨⟨(R u71 Z751 71),(R (R Z5274 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u80 80),Z6046,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u46 Z2465 46),(R Z7132 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),Z5504,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u38 38),(R Z6416 u31 31),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7727,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4244,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),(R (R Z5664 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2071 102),(R Z6586 u31 31),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z4863 u42 42) u106 106),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1427,Z5832,Z1427,Z1427⟩,⟨(R Z2294 u106 106),(R Z6851 u31 31),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z843 65),Z5314,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6092,Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z7385,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u93 93),(R (R (R Z5546 u42 42) u93 93) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1960 102),(R Z6454 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7751 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4479,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),Z5702,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u106 106),Z6630,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u75 Z582 75),Z5206,(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5954,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u110 110),(R Z6891 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3325⟩,⟨⟨(R Z887 u20 20),Z5354,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,(R Z6256 u28 28),Z1787,Z1787⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7478 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3551⟩⟩,⟨⟨⟨Z185,Z3832,Z185,Z185⟩,⟨Z1114,(R Z5575 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),(R Z7777 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z396 1),Z4604,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5770 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u75 Z2230 75),Z6688,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z686 78),Z5235,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5996 u31 31),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2434,(R (R Z6992 u28 28) u31 31),Z2434,Z2434⟩,Z3375⟩,⟨⟨Z917,Z5409,Z917,Z917⟩,⟨Z1819,(R (R Z6316 u31 31) u80 80),Z1819,Z1819⟩,⟨(R u116 Z2646 116),(R Z7579 u31 31),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5469 u42 42) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1854 116),Z6374,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2704 116),(R Z7654 u31 31),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3884,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1169 71),Z5626,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),(R Z6554 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u116 Z2905 116)⟩,⟨⟨Z480,Z4804,Z480,Z480⟩,⟨(R u75 Z1377 75),Z5809,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2275,(R Z6830 u31 31),Z2275,Z2275⟩,(R u126 Z3197 126)⟩,⟨⟨Z777,Z5287,Z777,Z777⟩,⟨(R u1 Z1668 1),Z6056,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2485,(R Z7141 u31 31),Z2485,Z2485⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5513 u93 93),Z1038,Z1038⟩,⟨(R u102 Z1898 102),Z6424,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2758,(R (R Z7735 u28 28) u31 31),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4275 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),(R (R Z5668 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2076,(R Z6600 u31 31),Z2076,Z2076⟩,(R u121 Z2951 121)⟩,⟨⟨Z557,Z4869,Z557,Z557⟩,⟨(R u84 Z1431 84),Z5841,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2300 46),Z6858,(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z851 65),Z5325,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6120,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u121 Z2541 121),(R Z7417 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5551 u93 93),Z1077,Z1077⟩,⟨(R u102 Z1969 102),Z6468,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7756 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4567 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R (R Z5756 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u11 11),Z6638,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z598 u80 80),Z5214,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u126 Z1541 126),(R Z5970 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3335⟩,⟨⟨Z897,(R (R Z5375 u42 42) u106 106),Z897,Z897⟩,⟨Z1791,Z6272,Z1791,Z1791⟩,⟨Z2613,(R (R Z7522 u28 28) u31 31),Z2613,Z2613⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5581 u93 93),Z1125,Z1125⟩,⟨(R u7 Z1997 7),Z6514,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,(R Z7784 u31 31),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4633,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R (R Z5775 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2236,Z6713,Z2236,Z2236⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5242,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z6008,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2449,(R Z7003 u31 31),Z2449,Z2449⟩,Z3382⟩,⟨⟨(R Z940 u20 20),(R Z5429 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R Z6326 u80 80),Z1825,Z1825⟩,⟨Z2651,(R Z7591 u28 28),Z2651,Z2651⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36232 ok36232)
