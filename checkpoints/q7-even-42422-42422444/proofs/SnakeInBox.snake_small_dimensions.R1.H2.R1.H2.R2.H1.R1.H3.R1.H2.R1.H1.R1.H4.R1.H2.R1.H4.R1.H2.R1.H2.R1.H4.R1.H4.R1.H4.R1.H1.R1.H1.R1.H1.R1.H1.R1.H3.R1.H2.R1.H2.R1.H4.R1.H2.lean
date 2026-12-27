import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s21740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863182198407222) (lf 57349) (lf 57349)) (node (lf 1333091880732508168) (lf 8191246163922941165590) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14295916739) (lf 3309867)) (node (node (lf 221195) (lf 1144037459110920264) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 936857586492899398) (lf 35737416605737) (lf 35737416605737)) (lf 53332690034767) (lf 3441003)) (node (node (lf 10134659219) (lf 1071961172771455038) (lf 10134659219) (lf 10134659219)) (lf 12953559213) (lf 13503584176538449985582) (lf 123154631229512)) (node (node (lf 8117414155484147122316) (lf 666609712812425228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 56630687883331) (lf 140204243271902) (lf 15704342568))) (node (node (node (lf 1204357) (lf 1008906378532274230) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 891809487940616224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6376054807) (lf 3424567)) (node (node (lf 774704907479523466) (lf 17046683734) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388643) (lf 8781650087062056714310) (lf 12282388643) (lf 12282388643)) (lf 1144037465621381278) (lf 3539321)) (node (node (lf 117108525670547) (lf 6124994647185017716744) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117039) (lf 1007735) (lf 139646433148939)) (node (node (lf 12819095703) (lf 828747003226963980) (lf 12819095703) (lf 12819095703)) (lf 44535120437257) (lf 3293449) (lf 8264961094718503436332))) (node (node (node (lf 4630585349) (lf 8265096213702441074752) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 7305703377987562766374) (lf 103915460059277) (lf 103915460059277)) (lf 51133398212635) (lf 3227975)) (node (node (lf 1302667) (lf 1053958868151484500) (lf 1302667) (lf 1302667)) (lf 105015777091751) (lf 6913024067) (lf 85771235328007)) (node (node (lf 10067542152) (lf 8781388844198808289288) (lf 10067542152) (lf 10067542152)) (lf 106115691421873) (lf 958517) (lf 10469572636)) (node (node (lf 11476967587) (lf 7453250294686092181516) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 3227925) (lf 981879282807259180))) (node (node (node (lf 1105927) (lf 1053958868151468104) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 7305793452179133595690) (lf 7449468971) (lf 7449468971)) (lf 1810525) (lf 3178841)) (node (node (lf 3288473609) (lf 8634085152666482901082) (lf 3288473609) (lf 3288473609)) (lf 12886417590) (lf 61030076604459) (lf 1008900880973791243)) (node (node (lf 8043492070650799079562) (lf 936849886690279432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13624729795) (lf 1007723) (lf 981870488727535644)) (node (node (lf 56628003282983) (lf 6272631656766815633428) (lf 56628003282983) (lf 56628003282983)) (lf 14966972615) (lf 3211553) (lf 14227767348)))) (node (node (node (node (lf 548869) (lf 100062403821622) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 101165404782618) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 981901281160872082) (lf 3178801)) (node (node (lf 1269899) (lf 139646433427528) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681310224) (lf 7674728344649111994430) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 105784551419033653416149022) (lf 3309935)) (node (node (lf 10403111059) (lf 6051162634893771505672) (lf 10403111059) (lf 10403111059)) (lf 69823350956087) (lf 16040943823) (lf 14630469643)) (node (node (lf 2214846487) (lf 6493920523659648335884) (lf 2214846487) (lf 2214846487)) (lf 98531217821735768159698950) (lf 3187075) (lf 8053768232))) (node (node (node (lf 1335431) (lf 1008906380142968886) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 936857579513495584) (lf 24741897609229) (lf 24741897609229)) (lf 5839167561) (lf 3350935)) (node (node (lf 647185) (lf 139652607492186) (lf 647185) (lf 647185)) (lf 1387172460461703204) (lf 6510338081) (lf 3391869)) (node (node (lf 1237015) (lf 8781325793804024987656) (lf 1237015) (lf 1237015)) (lf 17114325175) (lf 811059) (lf 85769960357916)) (node (node (lf 35736342749213) (lf 7674539165976971395084) (lf 35736342749213) (lf 35736342749213)) (lf 12175256455500754599946) (lf 3244301) (lf 1008900880974020652))) (node (node (node (lf 4630683653) (lf 1008911877701107776) (lf 4630683653) (lf 4630683653)) (node (lf 846773498580123812) (lf 909828290939273254) (lf 846773498580123812) (lf 846773498580123812)) (lf 104576584825608357357961242) (lf 3162443)) (node (node (lf 1433735) (lf 9371954912317672259668) (lf 1433735) (lf 1433735)) (lf 135802102669479) (lf 15772442819) (lf 100059182333963)) (node (node (lf 12349243528) (lf 7305658325498614562824) (lf 12349243528) (lf 12349243528)) (lf 106115624304824) (lf 8121147479) (lf 85769960620060)) (node (node (lf 12013854883) (lf 6051225691885624573972) (lf 12013854883) (lf 12013854883)) (lf 6375989323) (lf 3227927) (lf 9371927868729675431980))) (node (node (node (lf 581639) (lf 123151745466440) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 7305766433879904206896) (lf 11879702699) (lf 11879702699)) (lf 6510321749) (lf 3391835)) (node (node (lf 5436219409) (lf 9371999951612480929882) (lf 5436219409) (lf 5436219409)) (lf 12819259563) (lf 131407411962027) (lf 981884780365135883)) (node (node (lf 15944730714125) (lf 7305793433487435923464) (lf 15944730714125) (lf 15944730714125)) (lf 15235375299) (lf 1711434936395595868) (lf 85769960865820)) (node (node (lf 88859811120685952352403462) (lf 7305793440084505690132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1712209) (lf 3195173) (lf 983092)))) (node (node (node (node (lf 286731) (lf 119858981978166) (lf 286731) (lf 286731)) (node (lf 129204361732267) (lf 828753601236353050) (lf 129204361732267) (lf 129204361732267)) (lf 117112149942421) (lf 3309873)) (node (node (lf 80999653353768227677749252) (lf 14227914836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 7674737355146901635140) (lf 106114751766673) (lf 106114751766673)) (lf 140202833862863) (lf 3391859)) (node (node (lf 14161240211) (lf 7305541231908302716936) (lf 14161240211) (lf 14161240211)) (lf 11732696719620923834398) (lf 140203773485263) (lf 15704612970)) (node (node (lf 4228112411) (lf 7305577262904345001996) (lf 4228112411) (lf 4228112411)) (lf 13826056326) (lf 3318163) (lf 128650914381864))) (node (node (node (lf 1597579) (lf 105558888218688) (lf 1597579) (lf 1597579)) (node (lf 11068262641749675245580) (lf 828753601907441700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 8120885321) (lf 3547567)) (node (node (lf 647199) (lf 139653010145376) (lf 647199) (lf 647199)) (lf 34638307680295) (lf 123710025212113) (lf 3506557)) (node (node (lf 84023517546408279781031942) (lf 101164196823048) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 140200551833759) (lf 2023635) (lf 9371720694350722990108)) (node (node (lf 10625756950164884652048) (lf 101164465258508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 129207314768067) (lf 3162383) (lf 123156845821996))) (node (node (node (lf 13221568645) (lf 15033172040) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580074636) (lf 7305793449980110340134) (lf 846773498580074636) (lf 846773498580074636)) (lf 121510733373595) (lf 3178833)) (node (node (lf 1695919) (lf 1053962166686400598) (lf 1695919) (lf 1695919)) (lf 135802505322647) (lf 1613989) (lf 123154362794024)) (node (node (lf 10404368998033136959498) (lf 828759097586614280) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1597507) (lf 8523800631) (lf 123155772080156)) (node (node (lf 1351717) (lf 7305604288900155785236) (lf 1351717) (lf 1351717)) (lf 7449862223) (lf 3162395) (lf 1144008871808794668))) (node (node (node (lf 1630343) (lf 139646433149000) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 8191246178216592326704) (lf 11745452199) (lf 11745452199)) (lf 14832853205) (lf 3318163)) (node (node (lf 11879456905) (lf 139646433427558) (lf 11879456905) (lf 11879456905)) (lf 104466222563498) (lf 130857655943338) (lf 1105992)) (node (node (lf 86322065875085) (lf 7453376393276635529224) (lf 86322065875085) (lf 86322065875085)) (lf 1459205866317692932) (lf 69826438225983) (lf 105558888153128)) (node (node (lf 100066766635142) (lf 6493992586751244533782) (lf 100066766635142) (lf 100066766635142)) (lf 12396644407632502259728) (lf 3260711) (lf 116556286296116)))) (node (node (node (node (lf 548899) (lf 12214796342) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 101166210138144) (lf 11745452195) (lf 11745452195)) (lf 117112082825364) (lf 3473717)) (node (node (lf 95118293082253) (lf 14630469718) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 8191264204709729747014) (lf 864788446912544912) (lf 864788446912544912)) (lf 1144037465621479630) (lf 3408249)) (node (node (lf 29139004465157) (lf 7231790284410349322248) (lf 29139004465157) (lf 29139004465157)) (lf 12953575599) (lf 1958065) (lf 123154362794070)) (node (node (lf 6375858207) (lf 8781316788803793485836) (lf 6375858207) (lf 6375858207)) (lf 5436416071) (lf 3178761) (lf 1008900880973856812))) (node (node (node (lf 7158066364012550996100) (lf 116561118134336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 891813892295540772) (lf 97318390292645) (lf 97318390292645)) (lf 8120967241) (lf 3260741)) (node (node (lf 1187975) (lf 139653681234026) (lf 1187975) (lf 1187975)) (lf 11437512784544503578646) (lf 15101313232) (lf 3408255)) (node (node (lf 10134659209) (lf 1071931485487104008) (lf 10134659209) (lf 10134659209)) (lf 175926223028272) (lf 1728691) (lf 819740902141902876)) (node (node (lf 2617548835) (lf 6125057699778824273932) (lf 2617548835) (lf 2617548835)) (lf 1053962173196812426) (lf 3293455) (lf 139649520484396))) (node (node (node (lf 11074183301) (lf 17046683720) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 8191246172719034187814) (lf 4228259887) (lf 4228259887)) (lf 999920078253867210) (lf 3293521)) (node (node (lf 2214731789) (lf 123153356161110) (lf 2214731789) (lf 2214731789)) (lf 9076653869361651925142) (lf 13208400242012121219110) (lf 9060679720)) (node (node (lf 14698127515) (lf 8781442887394336833544) (lf 14698127515) (lf 14698127515)) (lf 13356277955) (lf 17114783927) (lf 139648446742556)) (node (node (lf 11611185315) (lf 101165002129428) (lf 11611185315) (lf 11611185315)) (lf 16040730831) (lf 3293467) (lf 5771952180))) (node (node (node (lf 79791760605864921497911300) (lf 119854821228616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 936853188446388286) (lf 16040452263) (lf 16040452263)) (lf 14832803997) (lf 3359079)) (node (node (lf 1204243) (lf 855775196920397862) (lf 1204243) (lf 1204243)) (lf 104465551409306) (lf 1957999) (lf 119852807815175)) (node (node (lf 846763051944411276) (lf 8191291192222633558024) (lf 846763051944411276) (lf 846763051944411276)) (lf 1630279) (lf 140204310388959) (lf 8053653544)) (node (node (lf 22542605918217) (lf 8781442895090918227990) (lf 22542605918217) (lf 22542605918217)) (lf 123159329751184) (lf 3162411) (lf 8053899316))))) (node (node (node (node (node (lf 90117) (lf 100061330079798) (lf 90117) (lf 90117)) (node (lf 1333091880732491784) (lf 8781541974282720559126) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14295916691) (lf 3326251)) (node (node (lf 352267) (lf 8053899336) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 999907981276201030) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 69825498701915) (lf 3457387)) (node (node (lf 10403094675) (lf 5460866824533992112136) (lf 10403094675) (lf 10403094675)) (lf 12953559197) (lf 13503584176538181550126) (lf 9329115208)) (node (node (lf 990895282651824268) (lf 6051198665889813790732) (lf 990895282651824268) (lf 990895282651824268)) (lf 98530627489893313900199942) (lf 140204243271870) (lf 983080))) (node (node (node (lf 1335429) (lf 100063611895862) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 108863999754272) (lf 1417261) (lf 1417261)) (lf 5839052823) (lf 3244351)) (node (node (lf 774704907278172292) (lf 123159932829786) (lf 774704907278172292) (lf 774704907278172292)) (lf 12282388627) (lf 1144036915530023070) (lf 3187075)) (node (node (lf 14295474325) (lf 6493929528659879837704) (lf 14295474325) (lf 14295474325)) (lf 140200686117023) (lf 974899) (lf 123154362990688)) (node (node (lf 14966579351) (lf 7231817308207136849932) (lf 14966579351) (lf 14966579351)) (lf 4899512329) (lf 3326217) (lf 11543314476))) (node (node (node (lf 1409392645) (lf 954868682172563520) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 855785095410728998) (lf 103915728511141) (lf 103915728511141)) (lf 52232909840411) (lf 3260743)) (node (node (lf 1433739) (lf 116556286312532) (lf 1433739) (lf 1433739)) (lf 105015777091735) (lf 1925347) (lf 9060024331)) (node (node (lf 12349259924) (lf 6494001586253917896712) (lf 12349259924) (lf 12349259924)) (lf 106115691389105) (lf 2023543) (lf 954848888547246108)) (node (node (lf 12013838499) (lf 891813890684928012) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 3277077) (lf 1008900880974135340))) (node (node (node (lf 73735) (lf 116556286296136) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 8781541985277836836906) (lf 4228243495) (lf 4228243495)) (lf 6510321755) (lf 3227993)) (node (node (lf 5435957257) (lf 1008926171352268890) (lf 5435957257) (lf 5435957257)) (lf 12819341483) (lf 109412288176133265261609034) (lf 425995)) (node (node (lf 1286173) (lf 7231979435594699227144) (lf 1286173) (lf 1286173)) (lf 14161600707) (lf 1007707) (lf 1008892085283848220)) (node (node (lf 56628540153895) (lf 6493992585651732906004) (lf 56628540153895) (lf 56628540153895)) (lf 16040714439) (lf 3244321) (lf 704564)))) (node (node (node (node (lf 155655) (lf 100063611781174) (lf 155655) (lf 155655)) (node (lf 10994736874783114616842) (lf 882790193923620890) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1744981) (lf 3211569)) (node (node (lf 1400971) (lf 14227783764) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 7674737351848366751806) (lf 106114751783085) (lf 106114751783085)) (lf 105785658223678075989245982) (lf 3342703)) (node (node (lf 12013723795) (lf 6124949611188743929864) (lf 12013723795) (lf 12013723795)) (lf 69823350956079) (lf 16040943791) (lf 14630871130)) (node (node (lf 4228128799) (lf 828743704692031500) (lf 4228128799) (lf 4228128799)) (lf 113263053914246) (lf 3227907) (lf 119854821228584))) (node (node (node (lf 1597575) (lf 1144014369366786102) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 999907975236206624) (lf 26941055082509) (lf 26941055082509)) (lf 8120885333) (lf 3408193)) (node (node (lf 385035) (lf 15033221216) (lf 385035) (lf 385035)) (lf 1387172460461703188) (lf 53332689952801) (lf 3416479)) (node (node (lf 10256632915856606773254) (lf 693629111553441800) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 17114325167) (lf 679987) (lf 8264916049926136627228)) (node (node (lf 35736342732817) (lf 8781343810401557757964) (lf 35736342732817) (lf 35736342732817)) (lf 12175328513094792527882) (lf 3260685) (lf 1144008871808401452))) (node (node (node (lf 9463472261) (lf 14227767368) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 936849888703545382) (lf 792728653582860428) (lf 792728653582860428)) (lf 104576584816600607743361050) (lf 3195211)) (node (node (lf 1695879) (lf 116556286443604) (lf 1695879) (lf 1695879)) (lf 135802102669463) (lf 15772442787) (lf 9060286504)) (node (node (lf 1269787) (lf 7674593206973476683784) (lf 1269787) (lf 1269787)) (lf 106115624304816) (lf 8121147447) (lf 116558702215196)) (node (node (lf 15235080355) (lf 6125012668180596998164) (lf 15235080355) (lf 15235080355)) (lf 7449731147) (lf 3277079) (lf 1008900881376870444))) (node (node (node (lf 1122439) (lf 6845808712) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 7305793455477668479024) (lf 11879702695) (lf 11879702695)) (lf 6510321693) (lf 3490139)) (node (node (lf 9731940489) (lf 1144034160576233562) (lf 9731940489) (lf 9731940489)) (lf 12819259547) (lf 131407411765419) (lf 100064887242806)) (node (node (lf 18143888187405) (lf 7674728314962298044424) (lf 18143888187405) (lf 18143888187405)) (lf 8338874188302428700867) (lf 1810621) (lf 94562832187432)) (node (node (lf 100617059360931) (lf 7674737328758622568468) (lf 100617059360931) (lf 100617059360931)) (lf 12396644407632502259728) (lf 3162407) (lf 17046683700)))) (node (node (node (node (lf 548875) (lf 123157516910646) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 7453376403172240179226) (lf 11611234467) (lf 11611234467)) (lf 121510330671253) (lf 3375413)) (node (node (lf 9887580933094851559428) (lf 128657088397396) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460909) (lf 8191246189211708604484) (lf 12953460909) (lf 12953460909)) (lf 140202833862815) (lf 3424627)) (node (node (lf 7748434236364146507923) (lf 8781280757807751200776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96114251527134608588390430) (lf 140203773485231) (lf 983051)) (node (node (lf 6375596059) (lf 7453151215494289850380) (lf 6375596059) (lf 6375596059)) (lf 44535120453701) (lf 3350935) (lf 139646433427496))) (node (node (node (lf 1335443) (lf 981890277923422272) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292772) (lf 7305658340891777351716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6510256201) (lf 3178821)) (node (node (lf 647215) (lf 983142) (lf 647215) (lf 647215)) (lf 34638307581975) (lf 123709958095056) (lf 3539325)) (node (node (lf 12282159251) (lf 882780298318970888) (lf 12282159251) (lf 12282159251)) (lf 9371810785588483047582) (lf 2023603) (lf 10469408796)) (node (node (lf 87046201075363972919820304) (lf 882782497342226444) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 981897982089117834) (lf 3211535) (lf 11543560236))) (node (node (node (lf 10000375941) (lf 835656) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7674728331454972461094) (lf 1433647) (lf 1433647)) (lf 122610245066907) (lf 3211601)) (node (node (lf 7600842271574581133446) (lf 119854821228630) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 135801968320663) (lf 15168209060) (lf 9060532264)) (node (node (lf 10671595675) (lf 7231916385199915925512) (lf 10671595675) (lf 10671595675)) (lf 4765294659) (lf 7986798679) (lf 10469818396)) (node (node (lf 29139809902627) (lf 7674539170375017906196) (lf 29139809902627) (lf 29139809902627)) (lf 14027448523) (lf 3195163) (lf 105561169854516))) (node (node (node (lf 1122313) (lf 1008926169741606984) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 8781541988576371720240) (lf 12819226795) (lf 12819226795)) (lf 14832853149) (lf 3342687)) (node (node (lf 14026940553) (lf 666609718516678668) (lf 14026940553) (lf 14026940553)) (lf 104466222563482) (lf 129207784521898) (lf 589835)) (node (node (lf 103914386186381) (lf 7674737322161552801800) (lf 103914386186381) (lf 103914386186381)) (lf 14295802051) (lf 14093884496544902529118) (lf 105561169854504)) (node (node (lf 100067236438150) (lf 6494001593950499291158) (lf 100067236438150) (lf 100067236438150)) (lf 1513262256791027728) (lf 3309863) (lf 123151745466420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139650191573046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 891803990382395424) (lf 129204361715875) (lf 129204361715875)) (lf 990909030104334484) (lf 3506485)) (node (node (lf 6346382602072256233604) (lf 15033172054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8781560015069509140550) (lf 1466419) (lf 1466419)) (lf 1008928926708908190) (lf 3424633)) (node (node (lf 46732801187861) (lf 7305577260705321746440) (lf 46732801187861) (lf 46732801187861)) (lf 12953575583) (lf 16040730801) (lf 9060532310)) (node (node (lf 10671579287) (lf 6051225687487578062860) (lf 10671579287) (lf 10671579287)) (lf 44535120453641) (lf 3211529) (lf 94566053478444))) (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 7674737337554715590692) (lf 103915728511147) (lf 103915728511147)) (lf 1549291054145634376) (lf 3342661)) (node (node (lf 1302673) (lf 17046683768) (lf 1302673) (lf 1302673)) (lf 11437512780695877238806) (lf 15101296848) (lf 3441023)) (node (node (lf 12416376969) (lf 6125057697579801018376) (lf 12416376969) (lf 12416376969)) (lf 175926223028256) (lf 135255098540210) (lf 864776895194464284)) (node (node (lf 2885984291) (lf 6493992581253686394892) (lf 2885984291) (lf 2885984291)) (lf 8634058124478159274122) (lf 3326223) (lf 954857684774584364))) (node (node (node (lf 13221666949) (lf 116554004594760) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 8781541983078813581350) (lf 7449485359) (lf 7449485359)) (lf 999920078253867162) (lf 3342673)) (node (node (lf 3288473613) (lf 1144037459110920278) (lf 3288473613) (lf 3288473613)) (lf 9076653869361651826838) (lf 13208400238163494748198) (lf 9329115176)) (node (node (lf 10671579283) (lf 855785093397463048) (lf 10671579283) (lf 10671579283)) (lf 13624713411) (lf 17047675062) (lf 954848888681562140)) (node (node (lf 11611185285) (lf 882786895388737556) (lf 11611185285) (lf 11611185285)) (lf 13893198023) (lf 3326235) (lf 123151745351732))) (node (node (node (lf 9740205152083120300038) (lf 1144034160575987784) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040583343) (lf 891820490707484740) (lf 16040583343) (lf 16040583343)) (lf 1008927827197329564) (lf 3408231)) (node (node (lf 1543675923) (lf 891803993939427366) (lf 1543675923) (lf 1543675923)) (lf 1581245) (lf 69826438324327) (lf 119852807815179)) (node (node (lf 990878240020267148) (lf 8781587002582412951560) (lf 990878240020267148) (lf 990878240020267148)) (lf 56629748359235) (lf 140204310388927) (lf 14227767336)) (node (node (lf 26940786663433) (lf 891813891356016662) (lf 26940786663433) (lf 26940786663433)) (lf 6107603027) (lf 3195179) (lf 139646433427508))))) (node (node (node (node (node (lf 155653) (lf 981884780365283382) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 738675003700281370) (lf 1400875) (lf 1400875)) (lf 14698569923) (lf 3391789)) (node (node (lf 614411) (lf 139646433280072) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 1071965575314260038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825498701911) (lf 3506539)) (node (node (lf 12013707411) (lf 5682227753418909384712) (lf 12013707411) (lf 12013707411)) (lf 12684992669) (lf 110621361574202983892762670) (lf 14227767307)) (node (node (lf 1302559) (lf 6124985642184786214924) (lf 1302559) (lf 1302559)) (lf 98531217785703672605851654) (lf 140204243140798) (lf 1144030862041055272))) (node (node (node (lf 1597573) (lf 981884782378696758) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 891820483057057824) (lf 26941055131685) (lf 26941055131685)) (lf 52232641372183) (lf 3277119)) (node (node (lf 139275) (lf 128657491050586) (lf 139275) (lf 139275)) (lf 1466531) (lf 1843297) (lf 3219847)) (node (node (lf 14295408773) (lf 7231799291609604079624) (lf 14295408773) (lf 14295408773)) (lf 12819292335) (lf 1007699) (lf 9329115238)) (node (node (lf 14966841503) (lf 7305604284502109274124) (lf 14966841503) (lf 14966841503)) (lf 5436416009) (lf 3178765) (lf 954857684640268332))) (node (node (node (lf 2483134469) (lf 1008911876090413120) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 882806693175001126) (lf 97318390243469) (lf 97318390243469)) (lf 50033349713947) (lf 3293511)) (node (node (lf 1695883) (lf 1144030862041071700) (lf 1695883) (lf 1695883)) (lf 135802505339063) (lf 1859779) (lf 10469212171)) (node (node (lf 101165137297544) (lf 828753600028393480) (lf 101165137297544) (lf 101165137297544)) (lf 106115557171377) (lf 8523817079) (lf 85767678918684)) (node (node (lf 15235063971) (lf 7305793435686459179020) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 3162391) (lf 94564845797420))) (node (node (node (lf 188423) (lf 1144030862041055304) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 855785096081817648) (lf 7449468967) (lf 7449468967)) (lf 6241869909) (lf 3277145)) (node (node (lf 3288604689) (lf 119854821326938) (lf 3288604689) (lf 3288604689)) (lf 12819341467) (lf 109412288176132714901618730) (lf 5771788299)) (node (node (lf 18143888236565) (lf 7305766411889671651336) (lf 18143888236565) (lf 18143888236565)) (lf 15235342531) (lf 1007709) (lf 1008892086491807772)) (node (node (lf 88858040197222780681601030) (lf 828753600833699860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16040845519) (lf 3277089) (lf 15033172020)))) (node (node (node (node (lf 548871) (lf 116560447045686) (lf 548871) (lf 548871)) (node (lf 10994736874783047434250) (lf 891797393312579610) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 5704818709) (lf 3244337)) (node (node (lf 1663115) (lf 119860995244116) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 8191246185913173721150) (lf 11879702701) (lf 11879702701)) (lf 140202833862875) (lf 3482023)) (node (node (lf 14161207443) (lf 6493884492663606050824) (lf 14161207443) (lf 14161207443)) (lf 69823350956063) (lf 17114718415) (lf 15033171979)) (node (node (lf 6375612447) (lf 7010429357724455305228) (lf 6375612447) (lf 6375612447)) (lf 113263053914246) (lf 3260675) (lf 123153356161064))) (node (node (node (lf 1204363) (lf 12885491776) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 1071965570347876384) (lf 59926672416805) (lf 59926672416805)) (lf 6510272585) (lf 3440961)) (node (node (lf 385031) (lf 128657893703776) (lf 385031) (lf 385031)) (lf 1387172460461588500) (lf 6510223393) (lf 3441021)) (node (node (lf 10256777031044682629126) (lf 7305604282303086018568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 17114325151) (lf 111830139851395718072385586) (lf 774704904660156444)) (node (node (lf 53330676293661) (lf 738667307118886924) (lf 53330676293661) (lf 53330676293661)) (lf 99740291233317385788735498) (lf 3293453) (lf 116559775957036))) (node (node (node (lf 10000343173) (lf 704584) (lf 10000343173) (lf 10000343173)) (node (lf 846773498580123788) (lf 999900283486847014) (lf 846773498580123788) (lf 846773498580123788)) (lf 122610379350219) (lf 3244363)) (node (node (lf 1433759) (lf 1053958869091172436) (lf 1433759) (lf 1433759)) (lf 105015642841239) (lf 1859781) (lf 327691)) (node (node (lf 10404098780955983101962) (lf 8781397851398063046664) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 106115624272048) (lf 8523800679) (lf 10469687324)) (node (node (lf 15235113123) (lf 828747003763834900) (lf 15235113123) (lf 15235113123)) (lf 6375989319) (lf 3293463) (lf 9371954890327439704108))) (node (node (node (lf 1237127) (lf 128649974693960) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 7674728336952530599984) (lf 12819243183) (lf 12819243183)) (lf 6241820701) (lf 3211615)) (node (node (lf 11879456909) (lf 123153356210272) (lf 11879456909) (lf 11879456909)) (lf 12819194011) (lf 130857656139978) (lf 12885426187)) (node (node (lf 51129505521677) (lf 8191237149027105013768) (lf 51129505521677) (lf 51129505521677)) (lf 1613893) (lf 1802428) (lf 426024)) (node (node (lf 819750800901554310) (lf 891795194289324054) (lf 819750800901554310) (lf 819750800901554310)) (lf 1513254010252492816) (lf 3211559) (lf 1008922871206674484)))) (node (node (node (node (lf 286739) (lf 12214648886) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 8781541976481743814682) (lf 129204227498147) (lf 129204227498147)) (lf 120960574963908) (lf 3391797)) (node (node (lf 9887652990688889487364) (lf 14228062292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 8781541999571487998020) (lf 11879686289) (lf 11879686289)) (lf 140202699612367) (lf 3252619)) (node (node (lf 1220629) (lf 5682263782215928414216) (lf 1220629) (lf 1220629)) (lf 11732696719070564040734) (lf 1144045712696787118) (lf 1138808)) (node (node (lf 4228112407) (lf 7674512144379207122956) (lf 4228112407) (lf 4228112407)) (lf 4899528773) (lf 3449251) (lf 94562832252972))) (node (node (node (lf 1597587) (lf 1008911876090298432) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 828759099465662500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8120967253) (lf 3195205)) (node (node (lf 81605370723245044590002182) (lf 17046683750) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 65425170161703) (lf 15101313244) (lf 3359103)) (node (node (lf 12282224791) (lf 891787497707929608) (lf 12282224791) (lf 12282224791)) (lf 1581121) (lf 1859795) (lf 85769960456220)) (node (node (lf 10625756967207516225552) (lf 891789696731185164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1053955576127045770) (lf 3244303) (lf 128654404042796))) (node (node (node (lf 11074117765) (lf 15704342600) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 7453376409769309945894) (lf 3288719403) (lf 3288719403)) (lf 122610245001371) (lf 3244369)) (node (node (lf 1187857) (lf 123152148201558) (lf 1187857) (lf 1187857)) (lf 7010591510958326464662) (lf 61029808136231) (lf 9328967720)) (node (node (lf 120407194837147) (lf 7305703361494888349704) (lf 120407194837147) (lf 120407194837147)) (lf 5033730115) (lf 7986798647) (lf 128653330300956)) (node (node (lf 29140078370853) (lf 738671705165398036) (lf 29140078370853) (lf 29140078370853)) (lf 14027448519) (lf 3244315) (lf 589876))) (node (node (node (lf 9740061023700435124228) (lf 119853613269064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 882809992917844030) (lf 16040452267) (lf 16040452267)) (lf 15101305045) (lf 3440993)) (node (node (lf 14027202705) (lf 91267719807008) (lf 14027202705) (lf 14027202705)) (lf 104466222497946) (lf 1071985919098699946) (lf 116557561364552)) (node (node (lf 121506572230797) (lf 8191246156226359771144) (lf 121506572230797) (lf 121506572230797)) (lf 14295801989) (lf 14093884496544902529086) (lf 589864)) (node (node (lf 819750800901554310) (lf 828753600967917590) (lf 819750800901554310) (lf 819750800901554310)) (lf 15101206735) (lf 3326247) (lf 123152148201524)))) (node (node (node (node (lf 1106053) (lf 8265096208204882935862) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 936839987327189024) (lf 15772016811) (lf 15772016811)) (lf 120960574849172) (lf 3522869)) (node (node (lf 702640716170477700) (lf 15704342614) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 8191291226307494019142) (lf 3691421747) (lf 3691421747)) (lf 1144037465621479582) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 7674512142180183867400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 17114341567) (lf 1712305) (lf 9060679766)) (node (node (lf 12819095707) (lf 6125012663782550487052) (lf 12819095707) (lf 12819095707)) (lf 4899528713) (lf 3227913) (lf 819749695013699628))) (node (node (node (lf 1409359877) (lf 12885884992) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 828755801064947750) (lf 97318390292621) (lf 97318390292621)) (lf 1549304248956272712) (lf 3162439)) (node (node (lf 1433745) (lf 1008922871206690900) (lf 1433745) (lf 1433745)) (lf 101717107957927) (lf 1859683) (lf 3473791)) (node (node (lf 12416360585) (lf 828752500516749320) (lf 12416360585) (lf 12416360585)) (lf 175926222913568) (lf 991349) (lf 864776898415689756)) (node (node (lf 2886000675) (lf 828753600296828940) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 3178773) (lf 8265096202707324796972))) (node (node (node (lf 13221798021) (lf 981901273039798344) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 7305703380186586021930) (lf 3154468903) (lf 3154468903)) (lf 999920078253801626) (lf 3391829)) (node (node (lf 5435957261) (lf 128650914381910) (lf 5435957261) (lf 5435957261)) (lf 9076653868811560468630) (lf 13208400242012120989734) (lf 11543085067)) (node (node (lf 14698143899) (lf 882806691161735176) (lf 14698143899) (lf 14698143899)) (lf 14161584323) (lf 206716307161204) (lf 954848890963263516)) (node (node (lf 94569074278532) (lf 891794094777696276) (lf 94569074278532) (lf 94569074278532)) (lf 14966972619) (lf 3391773) (lf 6845694004))) (node (node (node (lf 79174032212100) (lf 123152148201544) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 936856486981271620) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3457383)) (node (node (lf 1812111379) (lf 936839990213214246) (lf 1812111379) (lf 1812111379)) (lf 1548461) (lf 61030076833839) (lf 119856096297032)) (node (node (lf 990895282651873428) (lf 5534689831825006821388) (lf 990895282651873428) (lf 990895282651873428)) (lf 56630151028807) (lf 140204310257855) (lf 704552)) (node (node (lf 26940786647049) (lf 7305793441184017317910) (lf 26940786647049) (lf 26940786647049)) (lf 6107619411) (lf 3244331) (lf 864791192066850870))))) (node (node (node (node (node (lf 286725) (lf 1008906378532159542) (lf 286725) (lf 286725)) (node (lf 10994466657705893576714) (lf 747682203089240090) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14698569875) (lf 3457325)) (node (node (lf 1155211) (lf 128650914381896) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 7305793463174249873470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 69825364451415) (lf 3285391)) (node (node (lf 14161191059) (lf 630578716770140168) (lf 14161191059) (lf 14161191059)) (lf 1564735) (lf 17114718443) (lf 704523)) (node (node (lf 2214846491) (lf 6272559594774731063308) (lf 2214846491) (lf 2214846491)) (lf 98531217821735768226848774) (lf 140203706269886) (lf 123151745466408))) (node (node (node (lf 1204359) (lf 1008906378935009334) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 936856480001851424) (lf 26941055131661) (lf 26941055131661)) (lf 6510272597) (lf 3309887)) (node (node (lf 253969) (lf 14630715482) (lf 253969) (lf 253969)) (lf 1466515) (lf 6510338129) (lf 3375485)) (node (node (lf 954848892909928580) (lf 7305586267904576503816) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819292319) (lf 1007667) (lf 10469310492)) (node (node (lf 999903581552459926) (lf 7453178237092054122508) (lf 999903581552459926) (lf 999903581552459926)) (lf 1663051) (lf 3195149) (lf 94563771940908))) (node (node (node (lf 4630618117) (lf 105561170034752) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 891813892429758502) (lf 103915460010125) (lf 103915460010125)) (lf 104576584825608357357961290) (lf 3342663)) (node (node (lf 1302663) (lf 1008922872817385556) (lf 1302663) (lf 1302663)) (lf 101717107859607) (lf 1859747) (lf 10470121500)) (node (node (lf 12349259912) (lf 7231871349203642138632) (lf 12349259912) (lf 12349259912)) (lf 869299194305118384) (lf 8121147495) (lf 981870486714122268)) (node (node (lf 11476983971) (lf 7453376395475658784780) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3211543) (lf 1144008871808516140))) (node (node (node (lf 319495) (lf 119852807929928) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 891813893100847152) (lf 7449600047) (lf 7449600047)) (lf 6241869853) (lf 3359067)) (node (node (lf 5436088337) (lf 1053962167626055770) (lf 5436088337) (lf 5436088337)) (lf 12684976283) (lf 131407411962059) (lf 119852807651339)) (node (node (lf 18143888236557) (lf 7674701293364533772296) (lf 18143888236557) (lf 18143888236557)) (lf 14161633475) (lf 893021) (lf 9371954881531346681884)) (node (node (lf 88859811084653856798556166) (lf 6494019607249497178132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8781650092566125297862) (lf 3326241) (lf 15704342580)))) (node (node (node (node (lf 155659) (lf 12214517814) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 936833390257373210) (lf 11745468587) (lf 11745468587)) (lf 102762974726246480931749908) (lf 3260721)) (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 7453376426261984362564) (lf 12953460911) (lf 12953460911)) (lf 123710025195679) (lf 3359091)) (node (node (lf 12013756563) (lf 7231754255613330292744) (lf 12013756563) (lf 12013756563)) (lf 11732417495893667069982) (lf 17114718383) (lf 835595)) (node (node (lf 2080595991) (lf 7231790286609372577804) (lf 2080595991) (lf 2080595991)) (lf 13356253318) (lf 3285391) (lf 8053899304))) (node (node (node (lf 1335435) (lf 954868679756546112) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 6494001601647080685604) (lf 59926672416781) (lf 59926672416781)) (lf 8120967255) (lf 3522881)) (node (node (lf 385055) (lf 15033368672) (lf 385055) (lf 385055)) (lf 1499191) (lf 12986944728738600452128) (lf 3473789)) (node (node (lf 10256777044239291965446) (lf 747672307484590088) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 140200551833775) (lf 2023651) (lf 774704905868115996)) (node (node (lf 10625612834976808796176) (lf 747674506507845644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 129207314800843) (lf 3326221) (lf 11543429164))) (node (node (node (lf 11074084997) (lf 14630469704) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 1071957877524906022) (lf 846771849111306380) (lf 846771849111306380)) (lf 122610379350171) (lf 3342667)) (node (node (lf 1695903) (lf 1144030862041350228) (lf 1695903) (lf 1695903)) (lf 105015642742935) (lf 1859749) (lf 9060401192)) (node (node (lf 85232590831888008332066826) (lf 7305676339897124077576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115490054320) (lf 8523800663) (lf 119857237147676)) (node (node (lf 8338730055520019054755) (lf 7231817312605183361044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449731143) (lf 3326231) (lf 1144008871808647212))) (node (node (node (lf 1368199) (lf 8053768264) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 7674737344151785357360) (lf 16040468655) (lf 16040468655)) (lf 15101305051) (lf 3277151)) (node (node (lf 14026940557) (lf 1144037459111116896) (lf 14026940557) (lf 14026940557)) (lf 12013887643) (lf 130857656139946) (lf 589831)) (node (node (lf 10478164980977407000588) (lf 8781532959386884407304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 11953868501719538221060) (lf 2089087) (lf 105557948629032)) (node (node (lf 95668720124038) (lf 6125057705276382412822) (lf 95668720124038) (lf 95668720124038)) (lf 1513262256791076880) (lf 3227943) (lf 116555078336564)))) (node (node (node (node (lf 548883) (lf 128655075131446) (lf 548883) (lf 548883)) (node (lf 15772000427) (lf 792723697592205344) (lf 15772000427) (lf 15772000427)) (lf 120960574963860) (lf 3424565)) (node (node (lf 9887652997286160605194) (lf 139652204838996) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12953460881) (lf 8191291225207982391364) (lf 12953460881) (lf 12953460881)) (lf 140202699612319) (lf 3375481)) (node (node (lf 29139004465171) (lf 666607513789169672) (lf 29139004465171) (lf 29139004465171)) (lf 12953575607) (lf 1958097) (lf 116557292945492)) (node (node (lf 6375596055) (lf 8191020978444014092300) (lf 6375596055) (lf 6375596055)) (lf 40136939708425) (lf 3383707) (lf 11543150636))) (node (node (node (lf 1597603) (lf 105561169920064) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786243596) (lf 7305703376888051138596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 8120868937) (lf 3227973)) (node (node (lf 1187979) (lf 15704457322) (lf 1187979) (lf 1187979)) (lf 11437512784544503578662) (lf 123709958095056) (lf 3383707)) (node (node (lf 819742003734659206) (lf 936823494652723208) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738356162593) (lf 1859763) (lf 100066027552796)) (node (node (lf 1335331) (lf 936825693675978764) (lf 1335331) (lf 1335331)) (lf 1053962173398212746) (lf 3260687) (lf 11543707692))) (node (node (node (lf 13221601413) (lf 983112) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 7674737338654227218470) (lf 3288719399) (lf 3288719399)) (lf 120410684874907) (lf 3260753)) (node (node (lf 1140957193) (lf 1053965465221333078) (lf 1140957193) (lf 1140957193)) (lf 9076653869361651925158) (lf 13208400242012121219142) (lf 128652189450280)) (node (node (lf 120407060603027) (lf 7674638242969750470664) (lf 120407060603027) (lf 120407060603027)) (lf 5033746499) (lf 7986667575) (lf 10469965852)) (node (node (lf 10773096719422698307588) (lf 747678904554356756) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14966989007) (lf 3277083) (lf 116553870278708))) (node (node (node (lf 9740205138888510980100) (lf 1053962166686400584) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 891817192172601406) (lf 12819226791) (lf 12819226791)) (lf 15101304989) (lf 3514795)) (node (node (lf 936845489248239752) (lf 130849736343584) (lf 936845489248239752) (lf 936845489248239752)) (lf 103366039781530) (lf 7315742765) (lf 9060401224)) (node (node (lf 121506572181645) (lf 8781541966586139164680) (lf 121506572181645) (lf 121506572181645)) (lf 116561454579844) (lf 14093884496544902398014) (lf 119852807815208)) (node (node (lf 26940786663461) (lf 7305703369191469744150) (lf 26940786663461) (lf 26940786663461)) (lf 15101206673) (lf 3457321) (lf 123153356161076)))) (node (node (node (node (lf 1138821) (lf 954863184614424630) (lf 1138821) (lf 1138821)) (node (lf 15771984035) (lf 101166881308704) (lf 15771984035) (lf 15771984035)) (lf 6376054855) (lf 3359031)) (node (node (lf 774698310208405636) (lf 983126) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499315) (lf 8781587036667273412678) (lf 1499315) (lf 1499315)) (lf 9371954918371161129118) (lf 3473785)) (node (node (lf 14295408787) (lf 6051207670890045292552) (lf 14295408787) (lf 14295408787)) (lf 106115691372703) (lf 15973613744) (lf 9329115222)) (node (node (lf 14966579355) (lf 6272586616372495335436) (lf 14966579355) (lf 14966579355)) (lf 5436416069) (lf 3260681) (lf 100067101294636))) (node (node (node (lf 2483101701) (lf 954868679890862144) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 828759099599880230) (lf 103915460059301) (lf 103915460059301)) (lf 1794139) (lf 3211591)) (node (node (lf 1695889) (lf 116555078352980) (lf 1695889) (lf 1695889)) (lf 101717107957911) (lf 7181492323) (lf 3506559)) (node (node (lf 101165137297544) (lf 7305649318299359805448) (lf 101165137297544) (lf 101165137297544)) (lf 106115691421881) (lf 958549) (lf 9371810766343270563868)) (node (node (lf 11208532131) (lf 7305658327697637818380) (lf 11208532131) (lf 11208532131)) (lf 5436465227) (lf 3195157) (lf 954857687056285740))) (node (node (node (lf 7231862348606289805445) (lf 1008922871206674504) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 891813892698193962) (lf 4228243499) (lf 4228243499)) (lf 990912328639266970) (lf 3490133)) (node (node (lf 2214731785) (lf 139646433427542) (lf 2214731785) (lf 2214731785)) (lf 12953526455) (lf 1925227) (lf 11543863340)) (node (node (lf 14698111123) (lf 891813890416492552) (lf 14698111123) (lf 14698111123)) (lf 15235326147) (lf 1040507) (lf 85769960734748)) (node (node (lf 1368103) (lf 936830091722489876) (lf 1368103) (lf 1368103)) (lf 16040714443) (lf 3178785) (lf 8053653556))) (node (node (node (lf 106507) (lf 1053965465221333064) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 909835988728627270) (lf 35737416622121) (lf 35737416622121)) (lf 53332690034775) (lf 3391851)) (node (node (lf 1812127763) (lf 1071947979034574886) (lf 1812127763) (lf 1812127763)) (lf 1548445) (lf 13503516619794991923246) (lf 123154362794056)) (node (node (lf 990895282651873420) (lf 5682263784414951669772) (lf 990895282651873420) (lf 990895282651873420)) (lf 56630687899719) (lf 140203773386943) (lf 15033172008)) (node (node (lf 1333091880732508196) (lf 7674737329858134196246) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14698586323) (lf 3260715) (lf 12214403126))))))
set_option maxRecDepth 524288 in
private def p21740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f2296c6b70a5919e635b86788c5318a434546738c5219ca32dc6290cb518ee314863a8ce319c4344466f8d0e19ba332c6870cc9179634385e48c6b1a9431a45e98d4a17a22b4c6b30ad11ab635885688d531aa42b4468f8d5e15a22c6c6ad0ad114b6347852c8037163400d458b8b16006a5d9c19104be0c3a583c067160d2c8e07f8065164505360c3814c97070f545c14ae581162b92558c07115610ece04683b28147021c05143b5811a0ed21dcc08d077107d603781f483e301bc0f841f380de07ca110c08b044104de03681368137021c04d40a1810e0282553c089154d05860448160871f01c41c7439180e20e42564c36115912b060278ac0976303cc5974aa380de2a8a5d7c4c506d5053604080fd02ca0532306c4c90071181e34686068b3b167434a860d16612eb60fd8b3082f70c04124417982f615ac0bc4bab84b2039419b8282975307dc1424b518322019c1598b50974f0cdc1434ba58ca20fba5d1c259050d2e862e48622967b141c2c346278ce2189a3e0c4850f81193e314864e8ba31a8c2e84b1b80fe036c1158045012116c60728085167a12b458d85b0973f02240cf8b8e973b12b41f54b9b837e2e6613c81ef80de07ba5cbc13302252bde05d80bf094518f657b863c8bf717ec10645b784ea1452222c0cd0945110622284410b2d02d62db80b4972b04ec16e4b3d877e2cf22f5c0d90bd52e4e014802300f92e4607a83d501a52e3e07a8b8d87ae034a2c9c5930129170e34385c297170cdc0d74b8981062cfa5c3cb1f0b31164603180850b222da25c2c5d30c7d0ede04683b6970701bc1c84b6186ae2d82583c25d160d2e0607a8b7a96ff19441f84b7d8c7e192e352864a96f7022c13480d296f30a54069448b8ae2122a594c0b5165204b21ddc08d07752af655e83f096ef01bc13580d296eb0e841f54b6580c62d9239dc3370e752dce1eb84a28be70acc2f94b7187ca128a5b7c2b3167d0ede1e983b696db19c4344850296d30efc031835716d12dae0318b6987360e122dac5b501692d9e04683df076d16d62da8b4100f12d9600480768b7716ec05a4b6380c604b25b0c4e107592aee2558aba96bf2d0432a4b5d8b6202d2584cb0903cd1a4635586910a592d6e03181f9007e01d25acc29306952d5e5a0860c96ab037c0fd82570be52cc619b8288962712ac1f845f380c62cc433885f303ca00540038b129663018c2d085cd166118963438624962f02d458b81b48c0319c430046378d2a18da323c6290c8d164e2c980b496a707040ee45b38b6602d255dc0b507e22aec2d841ed837e07b25a8c0ff0255081e0418206968b14f45a24b4f85020cf25a6c29303b92d2e32d86290b5d2d2630086710b592d1e2ae85690d321aac35445f78d1a17da5a2c5450ab919a635586688d371a7434d45b98b7202d232ec6ab0cb916fe2df86a50b352c761f2849e8bf702d458e85fa8bf31a8c2fc45ef8d2a17ba5a1c5e316831a542ce4b3f80ca02d45948130967b03a405a4b05811a0eda04fc087013d169e35285a6955f2c1414245978a5a15a4557868e8aef165c2bb4b378d4a17ea592c067166d17ae0c38167016a024c2c9c5b10d4616922c8c647016a164c2dd45898bd617cc2c485910b3219145924b3b8b6a02d2592cb2500f1190634a8640967317cc3388644966f06f40f34b3586ae10941c44b3381fe163a598c075000a04aa597c04f157d2cb604683d301a52cae59480b48b1f163c05a45c98d2a1722594c5c90d2a16d22c7c58f0b6d2c9e05a85b9050e18462c88610964b00241c245c58d461712581c0750baf02d4581859883db09dc03782c103d9172e34385d68b1f163c2e5812a813b021c04e4b11962217aa591c18f02552c8635185ea8ba71a942e94b1f8d4618f258ec6a50b652c6e2c48b198bbe06c258bcb030bbd2c5605d82988be3172c34385f0962704ac03a85c516231a8c2cc4b0f8bc22c3635285be958f02345634b0b8b2217ca33fc6ab0cfd2c262f980b50b2216e2583c1bd03c92c1605a860916071a8c2d84b0180de09dc0df81ee95ff01c41ac838e95fb009401b81dc8d6b014455a46a78a9a15d42cbc6b50b2e1a9c2b44aab8a8a2aaa57dc1c9039614ea578c54515e12be634c86158d5618522cac69b0b2a18b419c4af78b1219441f64af5959600e2579c5510aed187e35b861e95e3157c2bb46938d2614b2333c6b70ccd2bbe33386b70d2d2bb617982f5054a088230bc69d0c2d2bae1a58ae9852e0a3c0694ae7860615b2572c27104412b8e010803506ed2b8617982f715bf022c0e0827304412b7618e82f295730d8455c4adb811a0f6c1b083ba95b30bf417b4ad7817602fc24d4ad587c2068c24d4ad3860215b21c5c07107152b463218acf8d0e172a566c0c5019600e2565c1c3038a14ea564c07107b60e2a563c3dd07752b161f280d295870efc1f74ac180d603c403e4abf80d601f255ec63d15771a8c3284ab9811a0f6c1d94ab7896215b2559c08d06b62aca24ec3d5071b01c41ac838c893312740678498956b01ac079807c95670f4c1d94ab187aa0e2a557c6b70d4d2ab62318448955715742ba869715531adc35a4aa782220582552c401080600e2551c1c704e207d2422c845085e10c441a4845906210e442248219546200c21c8820954710bc2188806908f211c424842d106d) (ReplayFast.packedGroup 6 0x640038c0e99ab010403b83710c6a166a1a7c30105260d3a669c39b074229ea5c8c29d172127be21189ee980b0d4c6024cd180e201bc0358949199f28cc0fe8a408dff01c4037806b07320e944a446f78dee1bfc21487188def109c21986f6999b2d5c142492980e201b40358927123e24a449186d389aa07dc3694ccb83d217c40984cc984720a62663c31d198b0bec1a54a3583f607e451a4cc3819602e41fc46cb88621b2a660c59f0c860e6c5b28382861f062c1874cbf84ae21122c4c58903cd32f614f8cbb85fa0bca65cc353072a0e0a65bc1b9196b09940f34cb388f21052658c3eb16632cc432a4caf959a0e2a656c3e3071532ae05f80bd0afe1452654c35b0765329e2ac8582994b110c0a84ca3831e03fc0984ca180ca065c2dc4c9f86d214ea64ec4551571326e12e81e899330824301862909fd321664284fe992f0dd402c84d298930bec6244c9580de07bc01780d299270bec2b64c9188ee12da647c4c3042213ba223c4630906111a646c0570145322e51e8a4909c2293a257c47d095d165e2aa84bf0b2d276624d8586939b27644e6816713151c2e233870a9913021c045824c990f0c04043808b0526093263ec29d05550c0e1818c7c990b19c42dc4c8393aa059c4c14711811a022c27b871099030234044847107fe117a388cbbd0e2131e630e8c7898ff120c2244c7d810e022423b817e935305ac0b289a898f7141c28f4c798d42157263bc27118eb071c0f74c7384d631ba353c55f09ee13ec3534c71810609542dc4c6f837e07ba636c35f060a02725bec3c706ae0e245be83ac98d70f2c1ab84d5071131a607f8b2898cf036c072890698cb12a4256897898c70f8c1c84c6198b2034c04482f69807300c1c144f5876613d262fc443075131761138c0898b713841d54b5580922d52280c4e10a013166045827301a516fe1d1840d0b7e01da62bc0fb01fe25fa2dfc5bf02392ca60328b2898ab017401c4c5384aa06ec112820898a3034405f8c4f972607ba626c19b021204da595c189165604ba625c307040a0bc2624c317053e0bc2623c1e31485311623a856c988711d420a4c4187fe105261fc361071530f6182856c9877197c3564c3988e20ffc20b4c3787fe106a61ac4c309d930ce18382f29863131c2628038985f0ffc22c4b79851a2de2616c2fd0ad9305e2328c169857143c0694c298246105a0b7c11b02dd309e10b84ee984b085c1784c23863a307a610c2930a3d307e2838582983b09d460dc1c1044130661eb83f701a5305e1fd844a8c8b019c322864116162cec00881e6982b02141e58648982700840ee4c1180ae0272607c385170e01e2568c065084a1aac5688130981b05ac048430f84b20cdc1874c0b84b20cdc2dc8627061d302606d80470b25301e23b8182980b01041cb838518072e1c03b4c01873a0e8c5354bff804202725fec453154d2f0e0488bc303612fee0788bf980a22afa5fbc057013d1836265860c97eb0f5c2504bf388f215b21b2c36506c614ea2fdc08304be17ea5f8c42102592fbe286858096b706e45ad8b1103c92fb61e1864897d701b40d080d2868b0d142b64be980760e845ef4be7874a01dc5f2c5a30cb60fc25f1c5110b012f8628384f097af0ccc17f8bd697bf2ed403b4bdd81a20fe25edc05301390916076805504892f661998bd7853e0bda5eac31b01a52f4e13681a5171d0916122809e97a306945624bcf86a60e0a5e6c50901a52f2e0808136979301741bb4bc7806a0e2a5e2c1b101262f0e2d385e097830b44166853a958b09ec5624bbf87c20e425dec4c309e52eee2e085a897730d645dbc3e107150d76072816b00860d725dac59b0b4e024a1f9c65b07e50d76113835c97230aa430a862b06712dd625681b080372b3c00d4b6b87aa0fe2123c2470ad92d8e077817701392d8602580eb157d2d7621281309633192458c4b55881a04725a4c02903b92ce60de85f904192cd602a809c96632d0403c4b1387c60e32584c04b01392bce2bf827b06652ab619a82e095570154077809c86bf03bc04f435d81222d2410442db86be0d7429d42d585aa14cc16d484796720e122c9c07f0b2521160338b088aef157c2bb4591878e16422c4c0690b111ade0718b748d670f0c58946b184b22cc2357c08516c1122e1e8848a8d570f2459a46a98abe2aaa352c845108d01f6038807c8d4701c45c8469d83122d8a34ac18916a91a4e1e08b6a8d1b01640ee468b8abe2bca03cc06300f101d6031807480ef018c03b407b80c601ea272c56109c9138e2b084e2888f158c22341e580ce079204ac07f012908260418208829f02040a74151810205421c2c0690709024603f8090875702141d5438380d20e0a1c4c06907110e1e034838683d3019c0f441e780ce079a098c065026104b6032812c825f0194097412b80ca04aa1d4c0850751024e03f8092812f01fc04b42ab8a820aaa156c5410559103e29f840e85531504154420d810608321d6c0850759157629e855c8ae7157c2b9444b8ac6112a224c56308911a262b18aac8aeb157c2ba420b8106082a343c69d0d25188634e86208cef1aac35446058d5618122eec6ab0bb9162e34a858a8cc71a5433145c18d2a1702324c6a316b918c635186488c5f18c4317461d8c621872335c6770cd5197e33b865e8d071a34341467d8d1a)) (q (ReplayFast.packedGroup 6 0x216e217843910b533e61fd844695df0fec223854515dd33de27d86a895df2bbc2ae4cf587be147a679cb25028d33c61bf84d689cb12fc27d84e499df070426945758d7a15d2675c1db09a533a634d8b4499cf14f429f87f0965719dc34c8b4490df01945954427886610d4213886e99bf14ac1554cdd886610d43ef45fb832217ea4ffc0e313fd1bde06c86f69983038c6604cd181be06c2568c19715a10c5612f831486bb09541ae459181c6164251dc087147517a602285e8994b064c6524c0d81ba024a5f4c04318192d6e06e8be8840f097c10346b381ce1aca358c0e50d611abe1e386ae8917066424546ab80d21aaa354c53d0d5107260e48b5a93d30efc4f44943833e250a667c19f122524be076892e8e37010c38d4af3834a2bca636c0ef18d9330e078807c95bb0bec56e4bfd833e2ff25b1c05316c532fe0118025196b088406883b4993713542c44c7182b2319e22d853905ed319605e80bf044200dc1da4c0f87ca09d40694bc5837e07d25ddc29f05ad1b9622583fd0dc92eae13581f296b70af40f84b49837e07c259cc3b317792c965e58148961303bc0504af9844a2eaa2c4cc0f0b112b961f281a50afe127a570c1bd19352b1602c8126955b1194236874e94d311d420b48f18aa615242a788f094c30bdc11c8ae0947701ac0758ac493ff0e945ce49fd8372098c0f249f781d62c224f5c3ff08b5164e06e83c50b2527a61aa83a892b30ccc17d82f6929b071c572471d999e07ec38e494387ba115424f494188ee30f249dc1a1066524e610b8248926f14bc29a8afb126709ac0f7492f847a015c04d492989aa32d2493c1fb04ae2c0a492c59900e924761c989788def010c37b4919837232fa0ebc1b103ae179a489c45502c1243e0ee84d28e33081c3008c708a07140c1a18718921b102429d490b832e2426212812c8e471c5c559471d83f228da00ec01d16911c6e0b580d901251c662b783328e2f30e41bb46ff8b82175237bc16b178900a6014811519b91b6602180d917751b3e4998937072624d2365c2b30d2917a6115809483af196c1f740b985fe0582030c06112be0e8c53d4061873a0e544ae4029805200ac00e806108ee11d41bb8027003a049c038806b0172246c1d189e881730e741ca891880c3330c014806108fa075c25c85e9017201c403686f707460e9454889ff0826108438b45e988fa12e403586f7073a0e6420f83950e2e104c4b5402980c200a436586cf0db211f40358399083e12cc2f446d980e201ac23e806d12e6249c253842109661c62367c07100da0e7437f83a513fe29bc21086ce8da7157457c82aa8da303840fd82570c922ca42cc800500e91b3e0fd86ce8d97330c030837d88fa12d2014c0290a3a075e03881d7073a0e944f541d780e201ac48e891a8053018423e806b005215b428e84b303ae0df405c841f073217a638c84a9126d0df61ce80710dfe28ec0fc86cf085a1b4205cc47d00e201b4035893518ca249c210871880c301841ce80b8818f06f442240b999ba1c8c030807101720e8c1d280c715210cfe12e8b2483af090c34640b980da01ac05c8146819307e45ad40b980c20e8c3918cdd03ae12c419f80b909a20df436c86cb0d9d02e607085170962032c038806f00da00ac51289fd14a22a5434a82b303f6095c05c856d055e2a1c4e280c9007612341718075076629842cc8a8f09c22ce219fc5170a3a01c4037806d180229044fb8a2114e615b426880df0312099451b81f916b617cc157833f14d10df613e81fb19a1075e03883a319d22a4a030c72319ba01c4035806103ae25cc1cf80c712d1075e0358399072a25ac063cce709750186036806b028e1c8c66e8ceb0e3a12c4038806b00c2031c05c8911072a243a063c07100de01ac05c89111216147428b84d1121a244c369890880c301c4037806d00d6018403f80c71292248449783950a3a145c211818901b2251c4a1894d09a2096c1e7893b165608ac1578aad164d031e038806b018e0df449a80d909a2147449f8955037201140fb822b04ae075c14285e90c150df6268851d0a2e24a4211871b00fe01ac030837d09aa24e44ac89410312036412b81f704562aba063c07100d6147428b8925018e25a426a896e818f01c40358395018e2552492c07100d6147428b89251787254c1ca8954924b023c03f807100da01ac030825718ce031c4b48925126625bc2118189079e2ca466d80170711031e035808f18ce01c40368029072a011c49389350312031c5e1822304561a3449f40c7818e01c40358027003a058c0b38127125a2ff462140b98172007466f4cbf83ee32fa676cc7918f933ae038806b12ea0e544b68ce9896a339e015801d08260dda5d2c649174933960ac8ce3853e0bca513ca250736289a670c52305551c8e38e872308621c6237fc07100de1bfc52b4a3b874a28ea66fcc6d0ad924761cc891c99bb01ac036814099b7190c3208acf1676003c09645eb810217aa66cc2630be531a630a82ac94fb0e5c53e4bbb82d62eea4dacc69141a05a44da4c6982d605944d2492b8a8a15ca48bc2b304c62caa38ec439085a1c7248ac3570751241e0c78c68819303240638906867f0cfc1704907867e0cca482c905122e240c0b38914920b24144838169125524160b5816512092eee0498bbb0239335e669895e981f) (q (ReplayFast.packedGroup 6 0x10cc40547ed90b621023efc28106711f5e3eb87df0fee10cc3f847d78fda337421c87d68fdb1f6c21b87ec90b710e4417481d903a10dc403482b90be109c42d882a917b0a94178485f9a1e22f4463843110bd20ae461842d10c515162a2854b0a8e20aa3ecc42f0fb133c617982f501160a92677c08901160bd2152c2a5054e00e20c0c089010e06020c1c18301d60502659c2f505e6022c2998cb28a4b149464f48e78ac615844734ce784d20882659c31d15da0bd413a8582961f047458781b0993f0c742c24c9186b60ed245cc2a5098e14ea3dcc8b909ee1ee2599c42f087221c2578c06516652a7645b84f70f6d2a5e0ea82a892f32b2c0ee48e98abe158c474481b853e0ca417941cd853e0ca4178412183aa31c2065c1cd15e2048406547ef952e2a741cb89788197032c45688b7096710bc44e40cb839a2bc4065812188ea0edc25940cb95e22c140658bef0a660734090879788f20d9e17f856c82430ee4582835b06d200d41ef83d3019e058448787ef15b1032e09087e915e20ee41ad8367039a32cc0654761914e118c45740cb95e22c141ef83d30f2e2bc40e680cb15e204843b083a70a82206a625c0ed0a3d1d96243848311b11d863b088e308ce1d923b0c46308d61d823f7c4d30472147a398c29f0fde040c17b44e585ee0bcc139822082432bc42728af1160a07346258af10e62073468280cb877211e401b80cb004a04825a3c53d168d1d9e06781608e63058c5788b050772033c01a836906b6058439882fd0ece2fbc67a853314c2134a625c4751a251d9e0b18766986714dc1784af195e207345ecc47119252bc60e6847115e12d9e2a288b58a8e22d2578cc2d0d052bbe3d487c388621f0a3f9c4310fe51cce3f2846b0e65205623883ff00ba016420d47f995e2052c6194447902a22320e6c1cd09ca111a3b1c7f90441139658283b907a60f7c610890e888f111c2728838888f111c680876309ca073458283b907be2fbc1b4835b0b0e150c269830703a233d413e8b91103e33d435fc27d0b2b16542ae4447839a13943b183a707720da41ad890f09a61afc0e88895112e2d1434c86150cd20aa4295888d088e223a452c29f05f12056231888e8ec71f84272c4e50ec6073418e8b670b0d1d8e2728d01039a2c141dc8cf5006a0da41ad84d305c22b043b147eb886a34323b1cd01019e04dc0a344e58fd613943b181cd076e32443aa47f9898e33ba291c61d0a451d8e0e684e5074e22e445288ad15de22da35fc3b705fa30b423b8b050772034406783df19ea00d41b4835b18421d8c39644e589ca073458283d3097113960e687f9102a139445781cd074e229c67c84830cd61afc459861789f615342b944e5886a07341d388a307f60bf429f88ab09ca13ec30b86a90536312a291c52305512b3667a8b0488cb119423488a2902b22c445d47f9921e0ee23f7c29f05ee33ec0b047eb82c6073458283d30fd62b3464984b908f51fae0e68163160a0f4c1ef879798420ee43b3c035019e034417e872d06b60da467a87638472134a396c1610e591cc64878acd07751cb65ec82f48d4f12142b9468f897e13ec678461b82960be20e6cd03039a186c341c90f0ff1186e17d861a839b340c0e68461121e324c3fc41cd839a224c0e68d03074e158444b86a70a821eb427b86770d1e1a6434184e3168a232a353c5610f2e1fbc67388148aeb015405141cd839a1fac2ba87551a0607343f58575121e0ed43ab853f159a0bec649846f08a20bd4183872d0e621a9c21a87628e6310d43b3472d8e6233dc3964c71853a0aa23f5c47305fe31c22bacd030fd6243c1da88b7159a324c23785748ff70d9c64f47eb839a340c3f5890f076a14fc1d387fb103715843db88bb116613dc40ac68f0d06138a3fdc11b0ac214fc68f84f70ad21a3c30e868318fa0e9c40d84e30ff6205240dc7fb1035347e5668c9308de347621a87b08ff7312456647f9959a0ed23f5c53f039a340c48783b50fd634742b5845105ea0c1c3cd87fb0d4e1fe23f5c7970ac214fc1d3868f0d061fac27184370fb934766498acc921f00dc012890e959b034405f8cb489c712fc27d84e28f2f13dc3cb41cd9a062b340e64cbf85f60a7c18b82f2996b0a6467a4acd806600d465a41cd997e073401b890f86d20d6c48741cd876a2b340e681c11a370ddc2694d199a321d2c235888e9a3311a423687509a2f1d5c688c42b0e99340e68888951a06341a68ac46f0ad9344e1e984b29a23340c2138d0f915e3436215889a9a17151c2ae4d09912a341e42d888e916310d44584d058ea210e43a04d0388de30b267ac3d319e9197e08d8cec8c370c742b6858508a214962998adc881f186c30e865f0ad214942074d01865215642c24cdf99be103a67fc47318592f660b08bd899f70a7c19382f099d32b64178819d02c12e5e040807f0e1e31dc26a899c91a310bc4684121811a2a9420a841706b6048401c48d7823e2e5a065c02b01951a4629582a88d0f152c2ae40cb81960eea30bc561097e151c34886168d0b33a435d4681885610dc4364575886a10ac46b44e58a9a13ec27286810d060c1c2ba468187f6158425f854d09ca1a0434286870cd60a6c67d8c1699fb0b64670c19b02120582595c55f1655185e34c855c8b1b19dc2c686990c2e33842ae4cfb829632ea61dcc3b081d) (ReplayFast.packedGroup 6 0xffc14f815f11ad360e238856c961f03ec0c48b0e9b0311bc23b81609a6315ac1264c9b809634c21afc05506bd282602d84149343326c50489a0993705ac4d0499d82d605944ce4a0b879e326a4d9c3d50721268e4d1816902ca26ca4d1c9a302d6282a4e5c9cb132126c64d8898493af2ac40128abe93a3273c0b389da939727740b389d09363272c0b389d6934326c40b289a0941305a45044d73807e35ca6bfc03f00ed35f60f981ef05922bea048c03b012135ee07f812c9af30f746544d77891203e421f81609aeb2d5c1414b1784b22c5a6b9c1fd00e935c6211843a9adf00ec03b4c9187a632426b6c3a708b135ae23a84ba9ad3020c040899e9acf1ad425d4d65948e0acc53b463b8c7616ba5bac0e716e9358e32283850033004c00c88449ab724dc63984d2973b0e645ce42bb87a2141200dc2bb1ab6019400d445b88de123422d4d6184f207ca6afc3bf07d935762a384fb0ae50da629a845b08be0da42cb4d5b856e0aec0ca812c9ab30f741d9450999ea14242764d578ad6105a6aac67d0d792d661808b589aa7110c508417182e205822dac0630b69354601e80fd02ca037c0a787ed00ed07260e4838b161a00dc16481f09a9f0f3465c4d4d8782108c65c4b8d81e601ac0d28b8c9a97022c13880d29a930f1c1ab83829a8f03f40c3814e97bf0e8c5ef4cd1895206346684d458212333a2dfc03d0b7d2d760cb8b5c9a8703bc1e9809d004a0eca6a0c4c309dd34fe28384ee93d711c44f54d3d83c6137269dc11519d934e617f82f2908f0f3c0dc88469a6f13ac1da4d35823631f2188c6250621336e06f81af168601da619c5071869309617e8c249477309c10b8c32862b064418a4939834a28ea2f4c2fd1271036e06d85e897d303645f4415788e6055a620c471188111062b18440922f019c48b458f80ca163a605c18b181533060328cda908f1354423892898070e8402080768d3b33041cd8acf0d3a005c0028c028523013c57a421990c20862145c2910516034a615c46f1a6914362868c2a97df12445f74d35891a12da699c089011a117a698c0eb013d1fb62e9859a886b10d43f64d21898e319a418c50b1a42147a417c82f085610dc4184d2f8a8e31e2696cabf0281218617f88609a57120c3d84d29912a11a44574d279a26147a687c08d1a1d34960d282f2907311a441c4177816e030c14c415782ae05da691c90f0769344e0688d129a4309a413784ee91d302ec4744b15819a2c5268fc5191869344e05f8298981b011c606481f817a034440f4c138066304a687c35b007134361ad8cf5076533ee1dc84c506b6134a633c023006e346a630c12d001e19225ebc90f0765238e149825091a70ba4476481d8f2e2f5a3b2c76511a612144714435903a10e421a4bd785fe2f56430882a94df1f340a0806d007128d60b8814892af09ec28a4951884a241a49ec0ed1161201e4ab8a6d072e29ba400c59708bd05560aa845a886b200440384351015069e09a81a68d771aec49e8a35146124ee0ea81fe91631f2428f47a58f5210d43d242a1854222c2467c05706bd1fde0d181468f9b04cc0a047c9817a02fc28a47c78f9a1f2423f87c68d771fdc35d48b1854600e241ac3d707f11b4603386d0903f0fe428f47f783fa07dc4a247f1919e22c43fb47ed8fe2207a219c7ed106e210c21988488fdb1fb421b84351069233e44488cf086623ba35dca3f146a2542310c6210d7524ae08281070a7523b62ad853a918306f42fd48b58f1a078c4764177880e116a0a9c55d168a22d2015c3050986085c2778153005605642398c6705ea09ec2bf81a517ad00ae0a984c3042e13bc27983df060a0ecc01585070a32142c1708c2d049a05d40bb8b6105ea24ec09f486188ee15b2342c685125502662fc85de805700ac10b8305053e33ec178832518c2146404c824c82a7230410b84c309e613bc1ef808d076600ac10b830510c20c6417a81530a16034a18cc31917a923062398ad290c30c1404c8291049920fe20283b48f771eec21b842b0f4d1eee3dd84310f491a06340886108622302417c82f086220fa684cc4d0281341605e80bb06651a1e1948ca68c3b18743508686985311e461447f9890e1fe2681c65b0bcd1fe634c86970cd22aa43fc84488c5718143154cf996960faa67bc0e907d9337631885a48e33095438c4cb3840a08ca3e0c4830f8131fe1ee849a961b0d941c548e9819e0fe2463c3dd1609216e586863e8f3f0b041784761806600dc204436788d21f8210cc36704311ae633b86b90ae51ab618e8cb286cf11cc1b3459787ba0ed2232c1c119cd111e299858287f71194223421984321e5c3eb421984321ab46878465086a239c45383fb153a150445b8819053a165c45946ad8f2e3422344c4f70f3d19ae44984f70f5908663cb87d7118e1e5c44a88e70ec22a742a082ff0432206c0a586ad0cd622bc680847d114e0fec34442198f2e22543b08a9d0a820a7c17f88af11d2216c2728023006e08641bb876290b7239c356866b10b523a654e854111ce1ab4335829f05ee216e0a588a710b622ea463c2ff118e206c0a988e891c3158c2b088e091d30ca46808ca71193143424d48c7918e15044588465165610d442048c78f2e341a42fc56111d1216e1fd8c7e908322b427b87b08de300a437847f7919210e443247f19052)))) (q (q (ReplayFast.packedGroup 6 0x18264c681c9130a18244818bb1130637944fe41858c12240c0e4898500ce061405a8acf134225f46298997034a067c4c68b5112fd314e4c081c9130a2fc462b819d131a108448b4bf1830a2fc2304c1c9130a019c0c28609131a06740d2898112fe265c06f808118a62644627851d093a26244c7825703f601045814c4f87a20f244cc8c4f1325314e304898d033a25fc04081a5132e06844be81c9130a06141e684250da2378a304c6091bc5313e1b08cac8c13313c4be898101be066c4bf80810346265c0e4898503f607244c2826300ce061428b86b1133236ac3044c4f8392261462781fb1bc5313e0e48985030a33640708de29727166403d4af985662632484c0e513010d960c281a1033a06944be8c571212265a0e4c3650392240c1868b928393313c1b2898101be018c0d18997034226340e48185019a01d42d08b410c22314c0fa8aa3037e261c4c18af90ede26241e883c31332146c4ca4c53861a0d92627c0cd0f0f00fc2e7cc6f13050d960a08b9302860af416485cf06ca37822e7c14312fa2e4c157898103922644211812f0b9e191c6278997079a12a462984b90f0d313e5c982bd058231dc0cf82f8972703340fa80bb1725072662781c89ba703946f14c4f8176033462741c9819a240c63781f31306374c4be898b058207244c0466f8cde190a0e4c0cd03920abc0f94e078a3a26520e4c90301be26340678e07130607f44c4898b0a32266470581c91321382e0c28267079e21bc2128997033e25fc62b80810b1d21be4378e09810636d2703c0cd18dd35ce6b989829c0b2a8c04189869c07146c4c449258c92001c4924e01884625f26ffc1a1026d37f612c82671312266407a83d916ed37ee6d6865b0b9d37e61358c7303e6374c4c14df786aa0eaa665c27b195a0f8c01880d283d30cdc0da4015832a01941598ccb16762cfc2f7801503d1332e0078011199537d613b84ff1309328e129826b04da26144c681bd056607a42f88ca29be7092c11281fd0ed537c612a8225050937be05f838a9bdb2b244c84deb86862bca6f4c18d13012aee1e18aba9b4306942bf84eb1b42128a6f3c0f3165e260c6f2c1f71bc714744c44c618caa19442e48c609bc331441c54ddf803e02dc55f4ddd80d603c40694b8d83160964324476f8106097c59d4135826a1dba5c0c25704ba26245c08986826b37644ca8135131a0b341688ddb13220f3c5c6827b133137661e083bf0ee336ec4c8476f877a052416582bf0586263409a899507822c344c84135930204d407a80f31312240c0a48337058e0b7c4c281fb0ee61dc4218876e826b04d403682af1342240c0a482c705960afc4c28dd91322376e1b28ab09bb302a405983bd073a0f1c1e7899313320234069827504de261c4c481bd03f62c460f28b1100f5375e1b08ab09ba707e46e7c98b058e261262ac2db18a92e760ca898b058e25f227ec39909fa374c4c444fd81ce0d5c1df806b01e2373c4cb84fd031606240c3898d12fa25fc0448bd1173a266432a8641070a135462682cf130913f60738357077e13f41c286410caa357a27ec0e706ae01a41df8085173a194c328864b0c920eac27e8dd58a3226626e7c0e7077e12ac1f586550c82373a6e9cdd3031226844be4dd398ea01a404283bf01ce19243288dd181ce36b263ac25304aa095c4c38c751309373e20f8d489b9b26240fe80e904b631dc1428dcb844a261a6e4c343131532e609b897c971b0f345c6899698a732e435a898e9753038c03c462981d20fc2301c225175114060f8830d858e262a143c4e104aa020c62982250c062cdc314860b0b66140418682869933098464c4dc78582262a591c2ed164625fa063c083018d37164c382ed12fd370e0fb81fb1306240c6d9c4ff1762265227fc26509aa0f3c07489811b5a0e6432a86590c8219c41c2838709fe0d441ab841f1b653706074826503f636fe1cd8a0a971b0f1c1e08993132a02345c64dbd89be13fa6ddcac9132517ce2f9897c9b7325fc6dbc187130136d663b89869b67137c4c98597132d36c64c58c6782760e7448149cd9302061c626897e934304ec4c5484389aa0d4c1e783888fa726844e6473d90861cf408d87d282ab11cc0aa4b3181c62cc46af41cb8396319a6d7c3e3173200dc1c5412f8312108c0974dad87822e726d5c3d10c9136a602981269b4f016c0934da58b46196c4ff4d7980e6051a5f3c0e317cd0fb65a583ec990731dc639824e8a0309842804ad996523304502c0170705278e29b84e912b127562268d788e1711b444846c78e161b1a114c229044e278a4e4cc83139126b64d68a0502d227524e5c08b01120a7c56c49af82d226ba4dac9b51395368e043808b05fa09326d0c4a108de117a6cfc08b01120ca44524d9d82ce06c25c2c08b01122e126cdc08b01120bf417a4b8585f60bd2355c6ab170a32926ccc2fd1b32084c45e4d998072057c6784d97898600d410b82a7184e2ef456c83df02be0eca6cac08b011a2ef2675c37519d517a610b82fd0bd2364e12780ed013924de63b893709dd36462a58c7918e1363e58f8660997f056465f4b87970e35226c6c5a70e35362e0718c029b130fdc25d46798c960ea22aac29d0aaa078c54b84d90cf2184a6c3c103199d2fce1828bf29a4b067c6924d8580c6038412a80b49aeb35cc0fe8d7491af) (q (ReplayFast.packedGroup 6 0x64406980d5030a26345c0898500ce04244bf8081015603e401a82b5133213546e183cf1312377407a8903130226540c3898b016a16e42c882c30686172c33889931a0a05442b7843f0a0a137c1dd42b5805a2e044c28191004e04bc0698185131a0ad44c383ad0a2a146428b84eb131226544c981fb120613f44c043ad82160434019857b199614ec11082e3052a133c12842b5806a0424085810d032200b4013812f01a62e044c2848b01aa06144c6806712fe02040558205062a14ec1d6857f132e064c2dd864f056a264c220c4e707690eb60978959070b0b0c4c543158af60b444ac42b586ae317a158c3dd132506460c88387132a374c4c04191830a26340c8898b058627320c8c3bd17022614033810912fe020405580b50b72172c338819113320ac41ed83dd132213546de80ca856304244bf808101560ef45c0898500ce02d42e5819113322cec32080f9132632944cb83e1132213541ab8db10709064607c82b0830b04244bf80f9030a17fc2e5819105630f941ef8a61132d06460168027025e034c2ff85cb030a0aec084897f03222e044c280f9006a122c46082b1132619bc56d8ac6856300d40c288c1195a264415d810912fe0204055819117022614033810b021a00b4013812f01a6122c2dd864f0b7218042ff86250b960c1c07c803311e60d5c1d68d730a2a261c2b78579037a0c54103853b0bf6054415a82b1097a13dc22043ad80ce04bc26f83ad087e2eb429d84e90c1d2eb62bc84a29183061415d810912fe2e044c28035005a009c09780d3091617fc2e580f9132e29844bf83b50cdf019c26f84eb0c1f23044c3448b8c1e122c4cb460f825e32b44c883c1132a183c1e389928c1f0fdc2cb8507094117fe0c282bb021225fc0c88b81130a019c04080ab016a376401a8185021225fc0c8808101562e044c28067057602d40168027025e0ef4069848b132e183c4ca8b8f01e626044c48bad1205122e1e680ac8577009c016812f01aa0e1c06983d913290616084897f17022614013802d025e26640c280d5070e034c4ca83d507ae0f4c4c889971326110c20f8c6b0cde122a0c2c999021225fc04080ab03222e044c280670ee216e43388035030a265c15d84d517e10aee2b880ab0576137c2ff41858ee200d45db899113162e044c284d500ce04244bf80810156064459d8b410c8204ec633818512051dc61e783cb0ee12b6e21f81508bff04244bf8191060e2e044c28067021602ac0198d73130e06f42ff8207041a262c11184e10276264c4818adb018e07e4609898295b700d41de83b48bff020405580f90bfe2cdc2e585b302a20f3c1e5843f13222b6c4c94d73997608825c0c30d006607d2530cca5132502ae0558253129b00cc0f7458b9976253417c40ab84a6009c0168033025e261412b825d1312261c055858b16f208822c5c98504ba261c131898d05da02ac1328999025e162c2edc9970afe368420384a28b17261412e898704ca2664275899309be098c4c682ed12fe02cc07c8035088632942ed864f075a0d5c056ccad132102ae4c2826513320f7c4c983e313220d5c1f28997004e2e044ca825d130e095c4c48263131a02cc05680ab01f200d4010802d054a0bb4171897f088632942ea85db0c9e0eb44f484df131e29844c181b90b1600fc5fd8902970309944cc812f07b22e02665c57b09d214ea661c199139a0b0c4c64c579682300a627c037071d1a8e0c68aba8c470f141e783cb132a26444c9808d0d450c4e2b7898103120abc06a80b7131209e4097807301ee262c160898d1bfa0cdc1898623168231bc6b94b65832a01941c38b65189e16645a085c50256003c57c89991b5e26441e08c538ede36d2627c3871806263c16d807707362fc61c7899096cb00fc639898295f30f141338b3a922f26340c58980920f0f8c097826f1bba007c6614673810a0f0c1c3898100d604bc2108917131a16c44c480f1199516c62108067010a06341e184ad070e04bc12b85b10b76241c59481630ce635dc4bf4aaf81be01da0e4caaf0332065c4c6897d07360f3c57c8387083e129c0e44af989aa26141678baa955f0e6c1c383cf00d2098404180b50c9216ec56785990c8e2abc26a898518e62eac4c182af007e01e46fc897d084a28145ae4aaf810609841e78069070e16ec32386490b320e6c5b28692908f31dc4c2422581060894557476b81e60f5c5df899100d604bc5d889830ed626245fd8ddf131e034c5bb8353072a09bc4c289991bce211a3b5c6b5176203cc1eb8bbf132201ac097898f06a60e5457c8993011a034c4c58c751302039413e8983027625f40c4842316a20f3c4cc827904ea26144c3824b03ee1daa5a8ccc107052be65df8991131e0e5463a898101ca02141e3898b027625f40c4842315b11dae112876a957b04bc129825b1bba26224fecb0b15c118266ea8988870f039c4c0412f825e2644067839086cb0e344c7418580ee00241c2412f830a2654097897d1302068c4cb84ab09720e6420f886883932af41c3412f930206144ca80e71bf607244c2812f06ca2be22f8c9a1120506164c081c9130a14744c4825701ca07244c28609132e27f40c28081001e25fc0cd819d12fa26345f882b30be1182630481a312f918260cf897f034a26340e4898505662d442f8c5f10c1127f61e68c4f1321) (ReplayFast.packedGroup 6 0x26244c38dc31bea0cfc4ca85f50c8e31ac42189931566263a053c0d1032204ec4c280a5132e0ad44c8807d12fa03e40538387121226544c483ad04de09a40988999130e173426a89fc8547064409d898500fa25f405580f904f609d44c68987032a0acc5c44151832204ec4c280a5132e02b44bf807d12fa02ac07c8455132602140a882a3133209ec4c6819516dd0a8e0a880ad12fe02944cb8455132610fc0c8813b130a0ad44c8807d12fa02ac26a801516fa26342708273130d05460688191014a265c03e897d01f2029c1c38909132a26241d6826f04d204c44cc89870b8e192c0a84191856a264403e8e0082a302b44bf82b5132210fc22a86af132504ee03e897d056a2644211894d04d62624484807d12fa09dc4c6819504e2261c04180ab01f200cc09d414b87ba044622a83b2818f009c016812f01aa0e1c06983d7132902960528985018e09dc4a640c7814a2614019814b131a044415a899101f201f44be80c716ba17240528985032e1094056897f021e01940558033167e1dbc4c38271022607d44cc82d90ab215c43904111856a264407c807d12fa031c5ae85c9014a26140cb806518a602b44bf8111121226241358d7c818f02944c282af006607c2052c2b513220a8c4cc84d500fa25f421280ad12fe02ac0638083014a261c00a82ed1319031e0a889890322031a151c151131201f44be8197056a264421280ab01f209bc15d8b29022702b44bf80350225054603e897d032e0ad44c88425015603e448489811652020c4c380ad12fe0ad44c8807d12fa03e4176898d05662d745d0830e8227020c042898713260f7c275815f0775031e03e897d0156065c15a8991084a03e459440198c8a00641c440ad856a264403e897d015602042208989121202b44cb83cd12a102b60638999056a264405683c10a2e2652056c0c71332044c4c6857f005a11044c480ad004e04bc484831501a601f44be818f0102019405580f90b66174c0a8843f15ed044e22089890226261403e897d05660a8a220c0c71332044c4c2807d12fa063c04082b5132202ac07c8027005a04bc13782bb062a034c07a89950782262c4a8858f132e0abc1598deb13190c56063899900fa25f40c78081056a264403280ab077a0f7c1f283d90b76264c4cb89950c8e0d5c212839907050a8e05689090226261422082b5132201f44be8027005a04bc1de83c101a6265407989030d962602056c909018e2664089898500fa25f40c782b5132202ac07c8035025e034413d8275131a261c15980ad088205441e683c7087e265c4c983bb0a26128a063c113130a01f44be818f01020ad44c880ab09aa0f3c15184e91312242418a848b12060acc063898c89d30a8c15a89910226261426a807d12fa09a44c3842319450a8e15a89910226261426a807d12fa03e4013802d025e0a8c06a838701a626541eb83d3132e1aac4c942a3856a26441e78113130a01f44be818f0102019405585b916160a8c4c48dc3062a24a44928902854701f44be8113130a122c4c582b3131a0ad44c883cf031e02ac04080650b7219c415184d5025e140a245c2b509162642151c2b513220f3c089898509aa01f44be818f010202ac07c82af0b1e0ad44c8807d12fa03e4013802d025e03541c380d3132a0f5c1e9899715a2264a089c0330226052e48489331311044e0a58113006604342204113856a264403e897d004e00b4019812f077a0f3c1e683c11332265c4ca8279171e07d406982a301e6044c481840706262bda25ec57f15ed122e1e7844180fa25f4040818f01f202ac2c740c784da09cc4c48987121207ec06343ad80fa25f4013802d025e0eb215ac035056a0e2a1d6cbd301ea26345bb82b313090ad603e897d015603e41de83e107b60f544cb8993132a065c0428387165201f44be83e10842265a103c189130104ee59f810d855e07c2056c5d90c4e18042ea85ef037a0acc10381e505022eca03ec03500fa2664056810d00fa2664137898904f2261415a827b131a2424055898b0276240c633807b0b3a260215ac1fb0be106461c38e0680fb0ad4086807d131209ac4c28067021225fc0c8808101561dc42d989a11206037c4c042b5821225fc086807d131209a44c3826b130a06f40c880d1015603e401a8b370ba608340a884df09c210fc1dd899280fb01f44c280330a0101f608680bd00420ad40fd8dc3120601f44c843159212135448c8db313050ad601a82b5078a0f3c4ca8ab113210ad6033890903220434084897f010202ac01a85b90c222c2c15a898d0d62260215ac0d104e6261c0de8929075906460848db8830b0e74505410d806a06441d6810d13320ad40168027025e064406980d517022614084897f015613541e7848a821b0ad40978185131a2e044c28109021a042c0558441097a137c18a853b09d2278c4c382af037a2c1c2f68b3704190c562208191025e0424085810d030a263425e850513260ad4016802701a603544bf80ab01f20b4418a8333066a2ba44c482890c16174c65285da8a0b139c27583150a7512f62208191030a255c4c6448b9b6e36c46b14441805a009c097819101a603540c2898d17022614033810912fe0204086810b015603e401a857b0afe14ec4cb81930882264c1e480b50b96329215ac191006a0ad41d6c38b13210ad60168027025e))) (q (ReplayFast.packedGroup 6 0x4bc6378983007e07f415a85a10c2237340f78131192900764c4801d018e261413580a4818f378c4ca8989003a01c40978269018e0f141df8999132609bc04680d2818f26246ea8989038e06e44c3825d1bc626541c3810d1206018c1588083167617bc57082af04d200740388015025e08ec4c9808d01a609b4063898c847726240e381b9130e09746f18995070e0434481806304760ac613481b9130e06f44c58989003a01c40e3812f0162245c136834301a6146414c808d1332088c4c984e1193109a60dc898704ba0434481898b1bc626541c38989003a071c03183bd07c20f6c1f189971326266411d8cc3032e25f211dc4e1010632120dcc10d120606e44c581f91306378c4ca8387131200740388063025e2dec11d84d107c20f6c1f18343131e265c4c98999130226341d0808504ca062c55d41b99bc626541c38989003a01c40e3812f13160ac45bd8269077a0f841ed83e31306265c4c989990372021465b826516160aec42242b19316378c4ca83871312007403881c7021a240c031812f130e020c12e833f0bde2c2c15886d501a60ef41f085b9132e0aee6618ca112f90ac64c38083070e0434481806304de09b44cc898d122e2be2134cde3132a262400e8071021a240c0978b7b09a20f6c4c789930082089200ec51d1322071c0868903132a0e1c1cd83c1003a264c31e8b6883930abc4e6897c818f0acc65c401d818e04bc0468b77130a26544c8810d120614644cc8265057607e44c181c90526007457441c9821a240c28c8999132a099415d81f9130608ec4c381c9132e09a42b6824315fa35042cb4269821a240c13282bb03f2260c11d89870392265c1e08387038e2754602898e847709a466440c79322071c11d856b018e146428e8999132a0ac464189848563088c1de810d1206099415d81f9130608e44c381c9037a0ac215dc10d12060e1c6df40c7838e14644cc810d120614744ca839b070e344c1de806305762614639898313160d0c4c0898d018e062c55189871afe2d043b742bb821a240c1cd83bd04ca262c1a18981131a062c2c8899307ba265c359857116da196211dc99104760aec689423b8446071c1de810d1206146428e8999132a15b411d8243130e260c0dd81c9056332644cb84e105610aee1a2898a856b0e6c5d4422587422cc20e3ce07044a14644cc81c7130a13544c88ac913260f2c038810d120604bc1c382b504d22dec14c83e10472265c4c181f9007e0e942538cb0856b0e1c28c8999038e261426a89911592264c0868903130e0a8c57f898e85470f2c1aa84e10756315c3264225838e261428c851d051e26644ca826509aa26441c3812f0c460cd4086890300c6089456483e11326265c0428dc9131a15c40cc83110169089603880d300620e2a0e3c12f04d632540e38d1305fa320a0e3cbab18ee31220c8cafb03dd054612d8b3a821b04344ca89a112fa071c4cc8151132232b45648037177e264c5cc89970ce626120a8c191131231d44d0897d021a26544c0838700270f040c48399084605440098ad8838f06444c48c75021a26541c38981134225f40c48065078a071c4c88dad084631820a8c39902a1071e11281c7130a36ec0c88989021a26544d0897d0b6226020e3cc51072106466ef8191038e26620c8c10d132a260409789070322264427e8992838f377c5fd898f134225f40e3842308422644112cbbf132d071e0868995073e260425683c5070e26844be818910d212e45df899109fa0d4c5a8899307ba2af2086cde3021a03cc4eb410d98ea242428b8999134225f44c0876b132e0f440c48991156a109401180511982263c4218985021a21ba0c8c3df04de37720a8c18908462d4209dc991130a095c0348387077a13fc4cc83df07ca264c4cb808506ae0e646f48b3b0c82107c1c1413193320f944cb8069070e0ef40df81c71306261c12a8de90449044e5d580f5132a04464c580c7855e0b1c16082c9057a25f45b2898c816707ec4848b4100f502b64be81950be501f61e7825b12120e7403e8987010602ac4c28dc3141502ae1ce81ed16922634163897d0846065456c407d84b6242403e8c771b862612053c4c309a501f61ce8a0b108d009e13b807d130e009c4c880a5989e07ba03ec5c515460abc1678b2312f9009e1ab86310796316a00cc981120600640138e02803300a4097801904de2e3a014c015005e007c018808d13260f1c6578990804f02a4058812f00de261434a86cb03f600a4157898d00f62bcc2cf83350bca06d4252802680332604481898900320ef409780d300fa261405280a7062630641de812f0941029e4c683371206006405480b3178a260c6ba8aa31b9502964c08903077a04bc00c857f094204bc60c407d803204bc365898d1832009e2bf83bd0941006613c827b130a1b2c4c64015806a0ad44c880ad12fe00541de83cd078e00644cb4015802a260200cc1111325005600a80191332044c0528997018e064403e897d015603e40c48b28803302944cb8015018e0644056897f056a264403e897d015603e4013802d025e00644c48b9f132a26040c4869d120637741ee8993010a2ca200cc2b5132204ec4c284d5014a265c00a80c7032201f44be80ab1b86081c00c4015832204ec4c282b5132201f44be80ab02a2029c151899909aa00544c6826d04e6) (q (ReplayFast.packedGroup 6 0x198c58f85e3070602c405481b082e30f34254841f0706363c21d415187a60eca0a2c3c90952122209dc3a319a22d0c557413581fa16fa098c3c918bd04be031892682570bf410b8d97005633a2089c5b712ae0bc2088c3011b050436081816081930f7c65440c78eca23ba05cc21705fa093a059c50b179902b61948582815701640278144814b02e4178407d85f60d2203dc19f18fd01e65cc84ee80e30dfc26e406f85260d1a036cbef1b12034a014c3fd0ff1009e2e0811c803b06942504019842e13ca00ac10302e100460728150801f039c5f64005800a003c4c2825704ca1822007c0050022263412c806c800b00140868027003a03dc0078993003237b2007c01512fa04341e583c9001d009e00280191322007405f80f5132a0efc61f8992803300544be810d07820f3c1e68995001f266400c8996800b003c00289850023371c00e80bd03e50016007801512fa01bc10380111312001400a897d003a035405f810d1206018c3248b3b16061b442cc85ef000e01ec0f3837f07222642008c005001e01bc00a897d003a26040c480f5132a0354086890300c619242cc8026800b003c00a897d003a035405f810d1206018c0fd898901ea26544c0818900de192459d85990c82300c008898f001200142c781e30d2600a2037c08301023712008c01d01aa043448183a500ed003e00a897d003a035405f810d1206018c4c681950022262407a899500de261415980c9001e260a037c01100db2624086890302260072008c06d021a240c00881fd03f601e44c181bf1309004600e80d5021a240c00a897d131a06540088cd913090046036810d1206004401f8983037e007405e81f4802300544be898d032a04344818063003a0354581806d131a00544be801d017a020c0018011130e01bc4c181c100f201c42cc8b2100fa2f144c2407d8566079203cc01d017a043448181fb03ea2612038c01d01aa043403a890280df01b400a897d131a043448181fd00de261415986c880df3814036c98d00da261470482af00de007406a810d1206018c4ca80f51302302c4c4406f821a00741f480f7021a0444481406d855e00544be898d032a007406a80bf021a240c0318cd9019207ec4c1898901ea2654007c00f0c92163c2cc8005180601dc4c7839b00530e344c8400f803a03d44ca801512fa03540868903001e04ac2688acf131e167c6014027874a01ea00ac015025e04dc6e78029004e264400e810d00da01bc07b406d8052262412b810d120607ec0138991002a04bc09b8135003a03546d8858880530054097813700520e144c64029804e264400a812f026e04d41578029130a01b426a8dd480db007406a810d1206098c0648983180a13444c74029802a04bc1868136804f043400a812f026e007405f814905960afc586401d80da2644014801d07c237a44cb401d80da26440868903003a009c4c281fb005201e44be8195131a04bc0388c59130e095c484807d0b42184414286030446260c57e838a80f301e44ca806d13220074013898504ae043448181fb002a04bc09b82af00fa166459081e5000e2b241c68993044a263a03ec079132a01b44c8810d12060074013898503f601f41b2402980f22654014806d13220074013898504ae043448181fb121202944c78041074216d40428dba814b01b44c8835900da2fc203ec04107422ea203cc06d13662642014c06d132200a44cc83cb1b7500a603e8997003a009c4c282571212043448181fb00f202b44c6806d132201c40148bd080fb0074013898504ae2424086890303f601e4056898d00da2644038812f07860f441e489951332264c13d8b2c80f300540978135026d01be26a807880db01b44ca806f00f3145c4cc406f821a240c00e8027130a095c0fd8909030901b61bc801d004e261412b810d120607ec484812f1b8204ec1cd83c1133201bc4c3808b04ea034c036897d040e1b0c03c406f804e26140868903003a095c1cd8dc113320de409d81bd00de263413d807d040e25f45f5808912fe064c4cb857f12ae02cc26f85fd041901f6013898501060f0408689030736007412b81fb121201e6031807880df009c4c281bd01060f0408689030736007412b81fb1212018c03780798c922e4a037c10d12060e6c00e8027130a095c0fd8909162206540e44027821a240c00e8909004e094c13c899904e2261c037899500fa26441cd807913060f1404180ab131501f60378995004e09c44c382791332034400e8909021a240c1c6898f15920a8c4c94079807e07f403c85a10c2237c2037c06f17062642037c02704e209e4037807d13263504648407d804e09c44c38279133201bc1e78277131a0074484810d1206018c2688287130501be0868903131e0e5c0138271130e007413e806f169237cc4c1406f821a240c4c783970082009c13c8999079e09c44c3808304ee2634129801d00de07f44c1807d131501be484810d12062e742da402780de00740868903025e02944ca8b2d1326031c4c8802703fa173a063c0a5132a01bc09783d501a600c45584027814a2654037812f074e009c4cb83d71a96034c4c385171332138428b84f10dad009e0868903073a0f1c04280a5132a0074484810d1206145c4cc825b004e1e1c2da4027821a240c0cc898d004e2e4a052c0a51322007413e810d1206) (ReplayFast.packedGroup 6 0x14ea16bcb9505ad1a4e19780d28ceb0c9419380d28cdf282420b4577834a034a03ec31700f908de17e8a3a82db05b411b44878cde1d021bec37d0aed0fa61f4884a865b0cb44324483850a120c24388688c8f191c3a14673863a307c64f8495033e2d6414342dd853e068c0cf858b05b919c667082dc8c17141c60f8b3d0a6614bc30582f28cdf119c42746638e8211ac42845858926161232ccaef085e1e9a327c7d90fb5193643e842f10d5125618e8495193d191e3a4842b0e8919162a48b4688231bc420844858de212122abc6f10aad141637885048adf1bc42b742758de209d208fc6f1023d09e6378827884d31bc413441858de20612036c6f100d902ce37880b28c7b1bc4596463b8de23152316c6f11b31189e3788c308c4b1bc445e428b8de20a2a286c6f10a19188e3788d0e86331bc418c42a18de20a82152c6f1054918763788cf08c1f1bc462c460d8de22de2304c6f1183115963788bd089eb1bc45e944e78de22ba2069c6f101a500e63788038895f1bc4552445d8a0e085c22e44959192160a22ec4410b01116e2468d0086770cec6134459891a116c41f845c884f2c2462580a082bb141c246815d084e2cf42988d3f05da116a220cbe1092a34fa1f4c42b10990296052855f10b1028e0518c8d00aa029a196c42b10e102961968561014a1a0444340a5865a20ac05283e9084f11bc24685350a5e1164273815c87d30294237848d0a0e161c69f82e30ad90cf62618d3e865b0cb461c80a486771bc4306432d814a0cb4195c47106550cb619e86f1014a3204196844108e20ffc19d845f05ce13ca19dc6f1014a3204196844106750cf66c180a486770ec408f821f1a7d0cb62b0888710fe10bc436432b891a12d20aec48d0b0102962b1856110ee0cac052887302ba20cc2b2833d0c5a19d4196827d0a3e0fa419d8307066e12bc59e433b867a18b42b180a510e60574419833b035a1d1c3cb842710b90cf62b185210d36157443c432d8ac6158443b832b014a21cc0ae883306720cf418381ad183e2cf43a385330a5e182c69c432b8ac615842838876814b158c2b088770a0e182429785330ac6158443b832d019a0344195821d09ea00d4052432d8de2183c2b186fd065a161c24980d301aa18241c8856110ee14bc43a8559100a12940ae88330df61be44308d3f18321d1c551877703c623fc47d88f511f223f41e781a904ce2e92196c6f10c1e158c0ae883310f21bf4290832c8c1f158c2b088770c1214bc613815d017e0a6428446098ac6158443b860f0c1212445f1460f8656144c2c146098ac621e4378856302ba20cc2b088770dfa14842838c1f065b0c1c19680d30d7e13a224ac4c91ab10576378815d092a1244249831d170a0bec57544958ac612542b0887702ba1824299852f0af22b74305c07b09d918262b184950ac2308c43b449582ba0c745c282fb092a125c3788aea8c07212c292c11b0e81057618e86030a4a0574378831d0b0e2e1417d850d052e0d2a301c5610ac62cf443b4601872e294a2ffc397145117f64a0809e8bf70c745ac45f588e230da2f9c1f913e517c617f8ce48bdf03fc2ed45ed87820e0a2edc43f029d0da614e83688bb30c2462345cf93f2108c53942af85de14ea155c2af0556149c2958c3a8b9b11e420e44119256104413a45c78652307a2dfc04d157d16ee2dd89c882d316fc0b4816713bd16fe0028165136d16ee4d6816b02ca266a204c46f08ea10222dbc3591bdd16d62da8a7304c229722dac25504b6298a2d8c07f010a269a2cec08115e1164614f80a48b1f0bf4178458d877e0fac5a580948b13020c03f8085138115be08f84188aaf14ec282c407080a00e2281cd170e950f161e083c5077e2a6a280c3c507e113fe0838ac489fb2b146d384d289e300641ef8c2689d30fdc28f44cb86fe26d21ddc2bb0fda0eea10ac4cb042a13ba245c2fd042e0932052c0a505f112261ef8d36890b022c6074473890611fc43844418992132c08f440f863a0bec17843e381960aca1edc89508da1d5a1dec3e50a3d08a61148004877700f406f8074875b020c12a8b3a874f085c6a043898a7a16321c3c2e102850e161ef83b286d318741554365868e05021a4c25701d2362c0fd8ccc849707bc63b826b04950d1e01a8025024d0cfe2f185c904d90c565718da684c715ac26980a706d1097e131825f14790c4e0858dfe86231d94475411f823e049401c430f99de2bb2138c18704e10c360c38d508277010409d401381ce004a16cc54f0d4d0b3e0418d8485970f1467b416f88da05ba163c3c712290b0606b8d6e82f70a4c0bd42bf883e353a15dc1651a8d0ace2388c2e856301fc6b4429181de3042035c06b05210abe29f840e85470c04471428785f61ab2142c86710f61214439427985f633c203dc45500f509d602c8af484e303646ce426d831e35ea048c227012109a60ce8c5884bb0d042b6424f849e0e741cc839512d5093e12783a3073e25ca127ca91074a25a211dccd7150108962ab837f1a7908362ac881b053e0ca467e420788ee12ea0fac53d1655079e23a84b480df0c0403741e589761ad40a041c985fa09420e3c21f039d06f62a58b468373011c1b7863b0125061630684f282ff06942bf818502fe0f940ac84a2832b06240d8417f85fe05fa0c2c47308ee2b92054c43b0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0xc74305401b8bd21514112865d0cb2151421c88410e561e8437087cb0986029c2a5829d19da342c08a8119022e1a6461c86151a1a31c427681d309f2006a112c64f03aa089421c86d105121d440518a2f045e26e2112c813115634bc090401b83c61a5c30f869f0cfa1374112837b003506f63d88439014a198c0de879c8cbb1e5421c87988bd315142cac77f0ae710bc3be454582ba11d46494435837a209c21c8808870f1f7421c87f4845b0e1c2188486830b02e4053415d824a029c0ae80b98bd2015c05c415d824a029c3a882e106da36542ca8d2115c608b40ae85450a4a06143a184350fae07546c841859a2a11bc219818500a21aea292c6fb0aba1a6430a865d0a4a07d43ba84370f0910ce28e84ba82bb0574415422d8b2a049405386230a8a15cc3f88d190e8610cc21a87d703ea3644184822c8ae7049405388011a1a2ef42ca84c30fe613e431185450fda2b8c18a8c8d05c2157434b8aa90f0e12e4177847d0fa615cc3ac45258ace1dec3b684370a4a337a2cac59518720494053837506e6130c6ca811f054a1fda2cac125014e188c6ca84c306e60dd415285948c47141c3f94185830a188c28282e708bd200628c87f28ff3156c34a45958fee12bc476422d845a1652338c67119751fde3a881c68f0f156c3c3479f98ee1e7a213cbfb11622fe2050c0a10f92109a335c6d1086e19aa3f9cc350fda147c6898ca88fdb145c5598c3483cb12d40d181e48fcf145c12747e38c4e155a3d2c5190f4918060f186008fc31c744a481f712a91eb64fb81408f4b145c07b850c8e8f2b7c3a3462b846618ac3ef445d842e1e9422e4513843a034a288c5130a22034a234c4690f59119e3ab8467114d1d6e1d98c348d13201c3ad868889c7138c30b47db87220daa3ecc8c311960dfc43146c38d860d6c5de47bd9346274400247a58a5e34fa15ac03f05691e8e11489e08f0f0b6c4864781816613ba0c2c03907620612367c7c909d117fe3678a27074217fa110c0cd04420bc40ce82f68eef2b2458984ec8ecb1d94543839d12c51dc63fb8cf28ecb0e8c1ca89648ea703dc069436b8a6214bc1b547118e220e641d289768e2325ec1ce8a9e8d73157c35c46df9a4a12e2124cd93049111ae38886de862311ac45140c78eca031c188847f11bd07fe34f85f7051207fa2ddc5bb12090e5e3b88753072e0e8454547719512258c1cd8a8685130a243ff4755936a24141cb89a3000a1d540b389ce8ed72b246568c348eb70e841cd8a6a8eab276c1cb89dc8e4f131c26945bb8b7607e4393475392ca0e4c4b34751954635846a0474d92da24744ba470b89a2093a300c60112960e644a44601873a0e9452b428983c6214a03ac0e103f60a245ab807489071a0446e88cd0852221a239c60108e5119611c846488e71c2c4a5428589060a1423988808e17251c1c989488c0318041d0839b14a118063008a568d13254c1c989548b63037c0da423b847616c453e896088b311bc22c45b199a60e4c4ae44b3885610dc42643879132119c3a6416d8ace2d3c14081d502d908662a4889a83070ffc385835b08bd05f62338750824b05f440b812502fa203c215880c824b0e1c10c817d030604942d8438782fa0e1c344856109662d1a1c3c387043112ce2a4880e843320840bec2190fce152c0be855d0d3218543da812104321e020bec21902fa12cc2a5855d0d3218543a987e689670e1c10c84b28ea71d5469a8892896712cc456417d84321d4c0be86808ea71fac10c8bf311251d3e5b089448e8f30742c3421984321ac2327c64f09b710e43f9432b8eb610c4323421989b6086419545cd8862222a195c54b0aba1a6430a869f0cfa0cac69a8d1089b7136c2a5855d0d32185463e81150b99136e364884d085e214210cc4db04311cde21c843111a9136e1828bf317a90cae448884b11160cac25f84da865722440f1877a824b320461c83ff188204941b986af11720cac2ad45cd85c217320bec12302f91ac63ea84310fc5173623a86b108390e1e23a8c2c83070bfc0c1417d88ee0e1c626817d02f212d425d81a318da008409b418388ee048c0be85cd189a0dd40c18d2c8e170ffc40089ea89b70dfc26d46cb975607cc6b0881e8b631b2c39b45018e161d3a0adc0d70e8d00b6016815a85bb0c9c16e40e981d21402048c0d70121072e0df81ca862702042d842cd859a0c4a3a5c063160504be070812e8e8f011c5ef4145831a05123a2c0e51719003e0c6800e85632e5c158462d9b3618b2312ccef0c491d0e3d28d1d08721ef2196c32d086210dc462469b8d361dea281caad0a06119c446470b88c61d42353c70b0ea5187618086a702f5056e17e80350042189430e820f02b6034a393c9b1133a26bc503436786ce1f92390c81308d2203237ec73708d6204a236c75908da225a37dc77b08da1c9a37cc7e10de310ac3f146d7835a2d3a36ac6a704911b463d184f710a91b2e23388108d9310e4218889a80db0cbc2ac8475066201b2361cd41177a14441d9428b85160c041a5432f865e143c65346bf88ee2b9a271c4e308fa35b2358cd6702911ab623786ac8d5f12bc08f8a688d5b123c25b46ab87ee0fd45f5407998ee01e22cbc59701951a9e59a824c8b0b131c08f43318ab20cc42c2469d8286051c0268ab48d3711a43bf449f817602fc24f469587fe) (q (ReplayFast.packedGroup 6 0x2b7409b82e1015513c622684c30a0e139460f833d0ab22cf41ee808d09a6006c65489d5092e123427884e705c21dc2278cc1f0ab22a8c2788c9305c113c635d84f083ef07dc44f44f18ef21e24216878c899713c43c787790e52132c3c444f18b761ce439787350ebe1d243b481d506fe078c51944e589ca134c35a8bfb0a3d13965d88ac10a3d113606583dd118e348c2268c2c8693256c53a8a7914ca0d2452144dd9106222427d888689b7239441281e30f1513662b8896e898f15642514425877e1ada1e6c5c5163e10941e68a051215118e02080771b16037c50e41f788c6131c26c81f70fc2108c49044d9927e108c48f44c78e3a07f40fd89ee88c7118c21189f10be6248a214cb0d1bb610a2262c2810c5512ce3fd8d150765120e56b8834844308840b084e488d702f45ee4469895e1062231c7e1146d0e6e4828169073626d221ac06300d2257a219cc79055910c652383cd149910a61f084b6884f227c2148856882f26cc1c88c631a4d0e4e3de89b5072605a60b48a0f02d226a44e943bd8f7a0e544da43af98ee07bc6ad80bd0da9017e02f84d287431fbc3a6839b07422a4a1c4c4c703b2134a1c3c53519d612ba1bdc4750d5e12bc1b98414866324ac093432d962a344c25141cb839607ba195c54f0c2e355434742a187fe20544bc415d87fe31043378373054205720dfc1bf00f1017e02f8626832307bc3b0819085b306fc16c42298f7e046c3974005800a08a411589e6864b11a43d842d38ab20b4a016c67500590c4644f837f116505f6280817d06210b7639b864c85b32e64639851e845b0fdc11686aa85af0334067851485a70ca45dd428b8c622dfa139c03502c1098e19885590a22160465384910d2508b606682730f0105f6231817c843f02dc145421388de12ea106c0e70d4507ae149861c83cb063c2ce41df8a32161a0e7c01909e20eca0e3cd250941060e68186b282db0ebc065415f95ae1212099c5590b8d006e40e801a823303742c640718ac6158446888e080db156414f832905fa18b4338879f0419006e0368071003605b408c813282bb14ec2c284168267156414f8d9f0652340465382dd07ca126c1ff88d70d2a22e43f184c506ea060a036c07102da006c6cf806c8233006c038855902da365405384c306ea0dcc150853b0d2a12bc10f86c280e301c40b6801b02ba2d9c0e9855f02320a5c5a386c90cc504664e5811909a61c9c29a84c50add04664e582fd06ea0dcc1248213023e00e409987cd0f5a04620aec15d114210c442c415d82da006c0388b450d3e19f45b38475185a073c0ef815f045a07d4368843102ba22720afcd1506ea0dcc0af86af0c4e071a0efc4d30a6a310a0e3c225038d060e08f85f482bf11c40af8182839f3204363846b03e9071e14f847507fe060c34a82e7039e07ac1698d7d028d057627b87af0d1e1eca038c18502da006c2618d95014e0dcc1ba82a116ce05742ae86990d3e18542fb81e50d4a193c2ca80710502075449d82ad0406077c08a8073038e29ba038c01b014e0dcc1ba81e50c9e074c0ae80710fe613e434287c10f860a12038c4c31b2a029c1b9837505422d9c2ae869f0cfa235c61c8039022a071c10f86d303be350429484f909b201c43e241e588ea0792064c4c3019107966ca86af043e350428b84ba80e31a5c554869f0cfa079416c87cf00e21eaa0f2c7a900e21f2a064c4f3019235020b6c01b02da0794690832f03de156414f82fd0652206c6808c2d089e19c20f2c1e504031fac68341e582da006c2598b670aba0a7c17e8c2d1a2a118444688970052222a0b6c82b02da006c22d81e50cd6120c2b082010a92151c4358437117d08062818b4682db05b418381e50cd6120c19681f50d5213ec353416d905605b4269852f0a6e07940ae801b04c601cc16b81df105e19ac3dd832d168a07d434f86fb0bee0a04100426384c60794050816d00be045433584830df21eec196856107122d1437d869903aa31a2131c16d16ce34840f2826310be140c3358b4684c7134c29785370a6a345423782631a66057c3f1416d86da07940ae8b67105e19ac24186f90f760cb42b08b45168e149434c86a109661814317816d06550796415801b03ca0c941938329060e029c2618d9502ba0dec28480d3065a13a427c86a886f714644008d41062f0b8c68a429d88de10ca0f2c4c3014e0c546ca829d0ad612ec25a81e507ee182410e878085e70dfc15cc71d0fc224fa14ec01b053e029c5718d150ada0bcc3f686df1b01074e59981d311010a5e42084390da10a262508bf5077908be16f831700dd089635a842683ff0b7c1a641d38862236a0aec01b00fb0b7c03e401b903a006c0ae85cd1095057621584371006057437841bd83ea0cb20aec01b086e191c2a5865e82332fe407882508037006c0ae83010a8a0464151829316c20d2c18388210a960a742ae86970c3e0ae40948d3b028104662a2864e803717a42a2801b04fa046421c842f0c9e06f40ea87a6837b07fc68588528233006c5d5815d052e17a42a281190aba1a6430a864f037a210426180a70eee2fe428e881302421ea430087ca803715142f4801b03a606f60de82250a42151c2a586fd086908962ae86990c2a048454b86fd0a4e2d1a0e9c54500360e1c2a38733168e136c05241198a8e152c413411785f6) (ReplayFast.packedGroup 6 0x16dc5234009812a292c1e08a1901d626f400683251ba2195432986410c96169c38d89e5012e00241c18423027227d204bc0eb137a286438d89e501aa02ec049809702c6036e0b3843f017b0434508409781aa02ec38d8093058e0bda008c4d10d75003e0758945148e0c9406a804100ee16642d18b410cb602545258a1901da28fc1e08069064a03546af83f11492129403d8a110102061c3a28011075a290c52781c51479003604a8a4b149a129c526800d148e003c4de8a1900fe01a404a8a4b064a0834077809514960f0c1e7894501e228fc12c8255148628f41c686530c96169c04b8a4906ae04c41d5409781aa02f427580db1462306c11182ed07f6025a089c325022503be52780ef147e03c44a28a19064a025452586b30caa044e5a082c081df01fc034809514960c9412d820d1431003e0068a47149a003c524835701d6251404a8a4b149a0c9408980ef1489044e02084250caa18dc1b840ef81da03ac04a8a4b01de13444a286bb056a28c2077c5a30cb603ba007c09514960f0c19280d5001e0fc2077c325012a292c1e18366801f28640758945012a292c19280d5001e03b451f80bf04b2096c12a8a43149e28f427583b518ca1fec120857b02250036526800d01de29241b08489137a03b42084489949a00340778a4906c20f3c4a280f1082328fc12d8255149e122451e43cf812a292c1e1832501aa2f941e743fb82ce28421e7c325058103be04a8a4b07860c941c686550ca62d0432583cf147e03b407880ef13790f3e04a8a4b04b2096c12a8a43149e28f41e78b1314890f3e4f4844307570bb4508438d864a0254525836781aa0faa006c095149629341e1800d137a03ac0768a3f06ce251450c809514960c9406a800f80c619543288b41001e000c03b4367864a02543148a4a801b286403f8095149629341e18325017a0d9c318800f00c60004006894501e228fc5648a4902320eac111822b044e137c5188c1b14790d9e1928095149603545bf4325812a292c05f839f073229141c68a4685ef2794141c0f5149107162758caa812b025428b8a4e83530e8c1ce8a451626291a07ac16302ce2844081891281e7333c50840ef8582251204ac1a9148a03d451f825b01e6251403180ef137a00ec03f8a1901aa0e8c5578599012a29341e8818d0c91025607980ef137a28640d48a45128a00ec1d18aaf012a28440b3815a812b166c2d3859901ea28fc079894500c603bc4de803b00fe286406a81c50e8a290c04a822705da28f20e2c3cf0796291c64e8a48835303d451f825b01e6251403180ef137a00ec03f8a1901aa127452383cf073a2abc2cc859b0b421d1432485a70c22290c0c681870312293450889f5038a28c458d822b03521aec14141c581e6052408480f3017602dc59282cd05a218ec16d81c515961044229876082b319444ff4121864a1a6c09081d506cd04861b383250a06140434d83fb1a32159c090872105fe0a7c0ac85f105ee0c1c10284c482430c9428185010d360a041fd8d190ace04845c88619060e181c17f815919660bd2281cd2907f6346465f8721003607446c88366864b0c942308c2c8a0320e441d44cb83161922155c53f0555083e107824c892f095410643df81be2c621cdc7830fd207543db4349884e2252184c03d17cd0b7e1aa813119ba024a16ac3d70aed001600287a282ff24e40bf422984521e6a15bc5690a462d1a0c2c02b030909e62a882b70c421a2a0b4c169046f006c42b416982d21f520dfc1db0c5905a642b84cf09a20744055881d01921a6430a8169034e243c2cb82ad037e045405385f50c05069e268881d03b20bf41d78d15039e32f403741698156032434c881d0e8202ac40e86630c2a150426784d103a2029433b82a9055a0a6c08a811b02d21b440df80a70bea212a0b4ccbb184a250c06540e3959a038c2b684b7047e145c6a040e399ea02346988211034e034a064c55d168a151c44240a780de243c0a883b3014e0f7c05f80d10a3e0b7c14c40a7903a0b54670849719c501be055881d1592023406480a709a2133c0378afd0aea05441dc83b3017e033c597878116a6016440e824f0e821ef40b489b5120a038c1a98cd480df0e6c11b80a7103a01bc0928279166a13c214ac5190472350213cc23700de0494055881d017a02ec05f83b3006a085e17e82170e5908de05384d101562b2413c80bf07662c14487829507360c2428b8236861301bc111881d061227dc27843098476202c444883706120d221cdcb5905c109e605384cf09a202ac064881d159202345978b3504f22bf40a883b90766033c3c08b5300b2215c1cd84730e721da40f1872884f3029c59784d101562b245ac82e104f208ec40588890ef220dc2ec888284f3207459a851d09160eda053c81d19f6029c05c8cfb014e02ac40e8ca9017e30445fc835b01922b2413c805b0036132a24bc0bf01a20bec65a4279817e034413c8cb4819320740e78cfb0986029c65480c9019e2a9c2ad82ae839f133c24b81cf006a058405d8b3509e2333c06544f185fa0e9c10b85190499073e0e783b8892f2bf46098767076511360ed81d9007102ae226833d09e2130c28384e5183e2cf42ac8533015631ec24b82e1022e12c42468ad315fa356224bcc1f0ab21dc459e40ab838208e46098afd03ba20746ac8ccf092e))) (q (ReplayFast.packedGroup 6 0x6c4668818b149a290c1eb826909ea28f40488a3e81ff28640778945007e291400984a504e2178c5a082c1040e00261ce800881df00fc5228045800604e402240b1949e096c51f403f807e036450c403f81de27d4058803f01eb284400984a507460b042cf85e501e309c450c40b181de27d40b180b1148e0e5402380ed007d02c650c8089008e058c00984a50006024c2d285ab0c6217940d880b1031a062c5268a4307c2327413485651492322c6fb40ef8026011c0b184a5012616ac2f28195143103b616080d7176903ae58f85c50706005c09640e997b626f2009c013105502f60d1869c80231474008404597f2051a009c013008a051a04bc421012b2edc5264045800616fa00ec003073e0e94522894500b62afa009c013149600741d2803f8272251200ec013149600745238045149a129c0918ac9007d01165dc8c4115a900fe5248a4d056621cc6708d52803b004c5258399109a107c2118a4d13ea068c5e58a19095a1c0400e887d007e128444083dd07ca293c27d8c3510fd00fe238855902b900761698498802b374450c40138006004c5228b6b106a29345238395083e2132009c00316d6291c209805b11d211ac41a863d149a292420f856d18da26f40078abf1289003e1ce8b870581003628d8a3e80131274523400781ba0fb40494003800e26f4075894501da28fc0008a4d1432025452583250012000c51e400980c6020c24b4003800e26f4075894500c603b451f8001149a28640c68095149612ac1e180030a6e14cc29c80d5055e0ba45088a4301020cdc58b40078002293450c818d012a292c25583c3064a03541f586570bca06c400489e51432001c05d816302ce02f2004c095149600045268a1909560f0c19280d5008605ac67c8092800f00240038a11001a26f40b38a18801b0004001800713d628440048163143205944f281051b51001e04a8a4b000229341e1800305d6290c1778199147a001c4de80eb01da251451f8a19059e12ac19b85e50b61001e00182eb14860bbc51e8001149a066404a8a4b078603540038a3f01e2251403181130edd001e00182eb148600045268199012a292c06a8a190956001c0f4400994320004526818d012a292c25580d50362001e0008a4d012a292c19281828003000c19280951496035450c804500022914003894508c601042cc859b0b3e17442d385e5001a28440048c0d19b606c44de84a501da2b5c51f843f066e053c52180ff007d00260008a45064a0254003894508c6168c32d859f0bca000c50c80451496035400789bd01da28fc0048ad7094a03a40da8a4f066e12f45214009801e26f450c800d142205944f28003020a00040048c411b5100360008a45064a0254003894508c6166431880090006292c05d810f02c2333c006400f800229141928095000e251423185990c62002450c8003149602ec0b38015142229240878161087e27a2003c0090002286400180bb01d626f4003816702d628444f2810f02c201346208126800f00045228095149603ac4de80f1147e000c50c8045064a30342d285af0ba2196c1658a4f000e0b3417584bd13ea17bc508400781e200241928006801300045228003143201141928095149603540b1800901e203ac51f89bd181a16ac2d785e50cb60b2c527817f14860cdc25681b2801300245088163000229140018a19008a0c9404a8a4b01aa2514231804116b616642cf8cdb137a17442f280ed036228fc252833715ae290c21f82cd029e03fc4fa400982c6000452280031432011429b85330a720c9404a8a4b01aa00244a2806308c62d6c5a089bd01da003c51f82af193a28f452483bf075900260b18001148a286419280951496035407880eb147e26f460680090b5a16bc308865b0596293c0bf8a43066e2e8a003ca3f1432290c1a6873a8003004c4a280eb137a03c451f80031432011419280951496035405d84ad003a059c00a8a11149200241df811905de0004003871914790076009894500062864022809514962dd42f3865b012e00741ac8dd1148d025e04a8a4b1432000c0228b750bc2169c009894501d626f406a8092808b062c0c48a43007f0b344fa401d81d626f400185330a7202dc022804314622794082806a802701cc0098146802b05ac04b4013800602ec085829f026d003621f800c8013000c29b85330a72089c004400d93d22922004c2af1479000e07a8a450012251407789bd1432025452584ad01da28fc031800d064a035405d80b7021a291c1e0801d149e096c074801317ce19444fa8003007a00fc3a28649164a27945188a43030e04041688a1105b609d42298014803b0254525810d148e0f0407789bd0012251450c80ed147e003419280bf02622abc0018159148615fc25e821300390566031874502b104c604a8a4b021a291c1e08009128a369450c410d81ea16dc52240f58012251407789bd1432025452584ad001a0c9400784630b46196c2128a4906c22eda077ca190012251401d800d064a025452584ad155e166c2d185a70cb60c9404a8a4b01aa02ec38d809307d627941df8282812f03d44f24009801a0c9404a8a4b01aa02ec07589bd143212b40048a45012e058c0b5816713ca284407a810d149210fc1df828b13d1025e07589bd012a292c0048a45143212b419280d5181a0fcc2d740098012) (q (ReplayFast.packedGroup 6 0xe8c06f85d7008900260078149001e27940048a45081a29340018027149e24e42b289bd01121b6407e8a10804f003c4f28009148a012452681a5000602341eb860f147a098401384f50112021c50881790fa626f436085ea804f005c5248a3d09c2003c4f28003147e2ec451881bb06ba26f401383f880130234048808d0012003c4f2803d149a0234557808f137a05ac049408f8b3217e40d2800307ae183c51e8017010e233c2b282d50446322c129820a811b003c4f28a4b095a02341848944811b001c01f407b873e0e6452280539772291a01fcb611379001e00789e502d6001a013c9f71282326a00bc00f00a626f4076804b002e00fc0138a44807f025c047401780a626f4076804b000602740468a4d148e107c076800f13ca01ec50880fd02c600fc52280d71496005c426408d801e27940468a4507ba01ec5088053137a0264012804b0766251421f83a3061a286204cc08d148a014c4de8003013a025e0b18a19001e279403d8a1101fa2d542e080ea811b014c4de800317ee275461e8c1080f7014c4de8003012e293403d816317fe333a03dc07b1496025c52683dd08aa32a4522800f13ca02344fa80fb16aa16f458f8d4d01d1023604b8a4d00a626f46a28a3500a626f40258097149a115408483dd033e02340018c9b160a0cec2888b70812f01ec52584a7012e28640c680e70362179c32d80170d65023e029808f1379025e0298097137901ee02989bd00f6025e0b1808f93ee03b203dc08f08ae000c02989bd00f6293404b815513ee0a4450c89450276291204bc08f001e30e40018053137a279431e809705222cd4522801b081a1d7204bc08f0006014c4de807b149a0f4c04681571432063404b83b501da137c129804b193600e41118211036e085451e82090132036a04bc4a9001e27941a8835b06c22914523840d072a107c054408f8006014c4de807b149a0f4c00789e519522ae41d98a45148e0d4450c840d072a05c203dc08d08aa067c0a583b71a8600942648173013e309c55b85111639014e00789e50006023c0218a1901b205ac0298007149a025c5088455033e2acc31e8a45081a03c44fa8b0f094a01ea078c45507a6351458282ff043a301c2208942812f286400789e502d6001c07e818701d617045aa8097148a178455985d30bb5014e076800f13ca03640c6816b0952001c0d880d70bc6291432082bf00a503b60078148812b28c41158a3f0a3a001a049c0070122003c4f2804301d9009e1ad87171571005e1cc8ac9148d001e52580dd001e27940218007148a0e7c2068c0d037216a400b8026800f292c06e800f13ca010c003835901e229241df80930b5e196c1f784a7012903c656480079496003c4f28043148e0e641e08006812f003c4f2816501fa025c5aa894501ae2912075c00f13ca17540a640e99572291a06dc26f04f628fc0268a4281af0d6c0288722812f003c4f2818716ea292c06f8cd1026a29345228bb91566291c21f839d0619014e6eb8a46809b03945c5403f857e216c5aa4015801e27940d1819f13ea286450881650329004e6c58b5f0849003e009803f009a27d4080800f149635ac09c8945020a014a007c00f148e0f541c5800f148e005401f801306c6310c1a3404d809a025c0078a47002612e41f08bc6812f013401a800f1562291a026c129001e291c00a803f002635e44a2804d024e11d420a85310a72376c6b540539b5226f2022c041155d003e00a8a45007e004c2528395001e102c23a8415020e01144fa84231ae2198458f85c5079a35241368a4d01e62922022c013001e00546208a45072a00fc252800319c228645088139128a010406f80770b3e179413880e8801f00545228395007e000c5ed89bd008a292402989f5027225140ad82c1001e166420f8631149a0b1c50c81a301b5014e0228a49078e000c01f8bdb137a0054522804706a60e542118bcf0c7e18d41b84045800600fc5ed89bd06f2004c252805313ea108c02284311432025c6c38a10812f0cfc1384053802a29141ca803f027225141608599163e0afc5268d4501e9011601f8015148a0e5400984a508462f3c3218acf0cca09b421e8a11003600760818ac4802b00fc00984a5000600745238069002a292c14889bd00fe014c52483c7012e01144a282c101ae003c2cc859f083e108c2f28a4d13ea0f5c0d18a190ee209c4508808901a619d412984cb1485025e00e8a47002a292c1ce809080a70054525801d148e1ad44a2839d002a292c35a8945007e0a444de801d148e016c16085990b3e17142f2866500a6102c0938101020627d4508842304d9014e01f8013094a35c421d89f5083e04040788a4c802b0074523803f00060f041cc80150caa19445a08bdb137a0b044a2813913ea2864211818901d5005600e8015148d00761ac8053128a04e44fa8097093a292c00e884c80a7014c24e8a4a80a7014c4de80f9020b0e9416085a30cb6167c2f280d7007e004c25283eb07860efc5268a4901e3333c0788a1081f300fc00180e906b204044fa81031422063c07c8013094a025c09685c90bc603c207fc51d147d03be0b382de80a7000c5ed803f802600fc4de800300a617f2048c6b5128900fe009820701fe284450c80ef128a00fc52280130112035c0b184a500061274523839d0582166c2cf85a70bca) (ReplayFast.packedGroup 6 0x3dc0598045001612dc23a824f109a00343dd400b8a2e03dc27c881d1b2a11f400585650d0a01bc426800d0f5501be34485ff07260e5c19b873e80d3130c00c805100ba01240278509072201a428b824f10ad01a600c80490986014402e881d009e016402a80250a120e446a08c350766345442b875705ce1d52032c019004a130c0248509067a141c61a83b3062e02aa028c049098614241c880190036008c03c84d300a21e0c15c80618622215a029c5bb007226d2026c01903b6061200cc04900322afc55a8c7b009a084c57b404d80322ad425c404388de324a006c8f10eea1d0406486a10c5e1a7c33e85f70dde20b442c86f310a60a043ef8b4f0d0a0034101830b0356083466a8a6c8033006402684c3008605a42798b53046d010e00c804900c22074051851f009a130c2848d9500ca010c27e806901ee12dc059846f033a014c00d8d210ef21d2403c85ba80cb012440e80a30a3e3654032806981ee1592032cc450092130c28482e305ca2ef44f58bd680c3006402684c30a2e350461a8b5302d2243c68d82e3188900660268049098614246ca89410032145c6a08c3502d208b41718d15188a0d941d9401980c200640248c7b0986142402280688033018411b804918f625042618019091604ac0d3809d053e3412030c2371b2a004a029cafd16a62ce2026c049009a12ec28b8d41186a0fdc25a84c30a12365402983b1091e034c647821b00c20dec1bb406189862d4c26940538a2e30d46a0856d09861fb41d984d3047e243a026c049098614242b5847708de01340298d41186a147c2748c771a1a350c1d984b100ca365402484c30a120e44037826305c20182037c4c3009214246ca867505d2156c25940659a1a134c57e81cf01c601ba029c47508de11dc02484c30a120e4428385170972128c0d180530281013623a846f08ee15ac02484c30a120d2c02680650a0e145c034c4a30971019626185091a8213a43074053862a0d1c3f3875a809b0c8c18f81a10ab60cc40a0404b92ea0f244b840499a3e130c0248293121e146449b804b1a82008403e82fb1926345420480a7063a234a025cd1f0526243c2618d950a3a146449b804b1a3611d412e84b7014e0f7424784e6809714646a0829516a5012668f84c30a32309c689829d09860ecc654890f052a134a022c31b1989010e01080351826346a01fcd130a1100f63da84fb0f6500e6459878906fe1de2013c6751149005e22382f8802b113400d4013898600640ec81db1b2e0ec401c401186521642007c1e3000500361c084c109ad002e0cf814b016630d2004c78303c62062003c3e50afe255a001ca190006001c4de800900c61d3a004c0090006292c25580e7002e29241e4818d010a2e940018007137a002c5228009149612ac073801714920f240c6800d001e2c4c527825b04c228fc51e892f02c6075a007c0031496291c1cc801714920d5c3208003149600542f6400d8006002452584ab01ce005c52486551585002e0018007137a002452584ab002e2924009874e8007005c524800d148a002400789e5000600f450880890016066c01f884d072a291c1ea80d308d6003452280171492003c4f28009007a284404283c9031a004401389450016010c21f8ce105fe2d846034043802e2924004800d148a0f241aa803f028a19e4336403f883e26cc523403d81fa05942218b550dfe0aea00ac41f0011004628e851701610036007800d0d6a04fa006c017149200241e4818d010a003c4f286b5128a00f406f800d1422066c00a80110e950056044800304a6034c1ec8a4f04b603fa006c94501be003c4f28063001a005c524800907920634042844307760aec2e585d1016a177c0d7827f01fd003600789e502c605ac14889bc8013005c5248009078e291c1e58c63149d002e007814280132934004800b00f6292a005c03f149e00240d4894500161ad4522400b807e293c004839518c6291a004c03f149e0024521818b149a005c5248085001e2794001800b128a00f406f8aaf011a167c12c825f0bca28fc242800d002a067c4de84ad142208f45258165026a233c522400b807e293c0048a43149a003c00180430016011412f84850346050a005ca4d001e2794032800b00d227d45238bb9148a1034024404381ce03940214045949a00fc52783e50012290c0c580171492021400789e5000616e432486110bbe00344de8087009601140b1816501362844111819f01a609bc5d38a3e808b062c00b8a49010a19242ef804d16ea010e51f851b149500360c5800f13ca05ac003804d001900fe0048a430316005c5248085001e2794133803f148a01144de804301b2001c0298091011b018c0464053807e2914526808f128a0e74029408f808a26f4003800f13ca05ac06c803f148a002452182670316293400b8a49010a2ee452380690b66169c5d8809517d102362eb8aae808b00fc52280091486099c52680031772291c034804514960f5c4678291060a2adc1fc40458316005c52480850006039c2568b1902c6304201fc0091486099c0c580171492021400789e5081a009c4a2804500161b6401f4049802e29241aa800f13ca01241b786330c7218c42e183a9023a10fc0b1816519c22842022c017149202140048a430316099c0138945001e27945b089bd01b236342d9402780c6)))) (q (q (ReplayFast.packedGroup 6 0x318c4d9851e80472e6c6908b98800f009c0038348803b07ec3c140078002007401280070a2e1474018802301c2037c510403180620f241e88a9a80632a641e58aa08047006c01280070076147400e8063000212940188023145629645388b01151a062c19b87450bbe16c2018c01b004a001c01d801d094a000426885170a3a00c4020800b006602bc01b8a2b14e2062c0c4807515062a3450083350586049201dc07f010a02044e38a1315560d7c0ba8246806704bc019826514e500de0c68193032e28344f6886119c100ce0318649025e1664600807680471294000801b09a2007401280070a2e147401884cf002e002c0198c7718de2d2458085b5019a20745558023057a0b2429d8aa70b1500ce020806314aa286c5208a5b010a063412d8c1507be1d2c2ef81630b622aac1408c09137d00c60318a8f152629ac5128a95010a0f24072818d04b630541ef85df02c616c45558337138a2a1c53d803b03da04bc52840258002002c065401d8036134400b8001001624d44ba8969031a00741db8acd07722c144b9851908ca09146398037004a034405f8977129e24444a48b4d0532098402380670446164a00ec017126a00044ba818d0036002c25289710096021400e851d0a3211941228c7312e625dc4a78911129203741308048803b005c4aa801b002e25c449a80e5002e24d40008975031a13444b48027094a12e425a83f708ee2cd448880470dee03bc48d801d1259009e00081e68047270c53f843514462a0c52f8a6714f60f240c68c5c80431d543ab40178002005c5d884b8802f001c28b800109ca207455a85370042008c28e8b61001612d42b58251044100361de8756800f12e4000c0010926002c00382d7001a147c2588c2c801b0004249800b05ae068c0cf80cd177e005c00688c70a3a01e445984bb0f06227c23a81cb10ae0dfc5168a9f14b6285450183c501ce07840f181e480032efc00b800d00022bdc5b88b73006201e4459889f10ae0dfc54f8711073e2fe454a4001800e005c248860d004e147c286857f043e0bf400580070a3e00042bf85790a1e2504622819100130a7c3384001824a0b846b08001001222ca013c017000e2efc006800b07ee12c402c851715a6049440c82e100d222cc542800303c600e2003c027000e005c23e8033092620f4026850f0afe182445388b30016227c2a98a9d11ce0ff43c187e9116e1edc1cd8541097e0a0443084670eae0144156811b1ad62252028c6190c26181c333852d0466112414d82050c350136003889f001a001c01988b3009a12fc3c187e90f6e15543438818809b00cc5df800b001a001c01388b3110e0dfc542868705c100ce0058007153a009c006847d065a20742338783177e22cc022889f006206940d182d70a3e12c42e7883d050200cc3e8890106f900ce19b828111ee1ae43e8403196e22dcc28f4027800e00340138031177e00cc0d28b730a3e0d041a18c45150a109c3ec4033801620746628c9305f60a3c187819f02c201540198ce68063009c0058030804f005c0378cc6800f005c0138051009a01bc0034051804e1184005800d08fa0494342805110be2d9c3dc8b4680a3006c01384770aea12c400b849109260cbc2ac80d318262bf4204806b01ee1e9403c40278016324c028832d004e00c428f40278016014457b801b1926049400b83f516e603340cf8c1b004d01460058c93024a006c00b84910926016419780d31836014465580790a3d01466098590809b005c005805100ca00c616b8b70800f002c2b584b10696001c28f4017818a030405b808b0112002c2518017060607ac1434017803e00bc00b817703ba021a00bcda305fa03144a080310716007c0458c45156e092403d804c801b0034061802f018a030425181ef09f2022c044800b002e367c18e82e1024a1bac001872503c61b6a043c0c3005e07bc01880c5071602dc00f8abf00361c9438f86db05e61c0a006c4f9001a01e404384bb08ea0d22046c26b0395021e28e800c80f72b0438540798016006c2328ac100f2090c14989410ada2adc2688087034601ec0a040878526006c560800b08ca09f4306849107c2093c5b3855d0d4218bc4168339060e015203dc731024901e600580511a26049458a84c7015a128a028c01b15fa2edc0378ac100161474268805100362bf45db824f0da211d423081bc80a3006c268851d0d7e2b04005834500a101be248849309cd003627c851f0962324c00640658a3e12c4649400d89f2147c1fa84e90016231c00682e1024a22cc0328493136601a400184d514ce288c53f883d066e29dc3078a5f09c21e440f1881680d307c40118abf0ee1019627c800d05c2147c1fa80bd0945003627c851f096230b427c851f00b20fd422284f909d2147c02c83f508fa002c06982d5033e068c4d988a5001a1d8c60d8225003622cc26e81f70f221e4c195878880b3124c197860880ab15ac17882f5054e3602028c23b0da2121c0fa8858809b213437a842b0e0501260338ba4808b15342a988de8033030c0628514801b07cc63b88a48017130c6ca80490a1200640288055009e002c00688310d5a1d4a006c00b0092130c2848d9507ee145c6a0846f096a123c289400b89860064028805d004a012428483b3186a145c27c804d00d2019440e804f00b201540e883911b2a) (q (ReplayFast.packedGroup 6 0x8440e800100220c0415184d30a6a15b45b1841908f5008640e84d105220a8a00bc02109a20a8c28b85fb103a005c05c893c80430d3c40e80110602321c0008389004204f45b082a303b615b4234847a8043007c63187e6803f0004010884d085e215a006c001004200442fd829306020cd4111817b049a2d84006881d09a22cd45ac8aab01aa127c49e83070a3e2ef40958ac90536007c3ba87ff109a0a1421788b31112078c13c401f89f21a2423985ff0742095c03380c7031a007c3548481115100460888052801f01140078033007e000420b80490096304c150802f0a3e0b6428787630072093c59780bb002200a60928028807300e43cb817c809700cc20b803f0d06012402a801b09a61c9c29a84190e2a047a024c033008a105c268801b0002215c45987b70f06011c3f2884911b207540254047885a227a022c00f006600fc00085190d06344c58a85830b02126c23883ff1b060b9422f4039909a0294368864510ad003e0198417007e1564092853100021a0c022847108be0acc626857d0d960b84459800f0006011c01c837f03c6202a023c9fb1aca2062022c03f006614bc20b855905c204940008045116615642bc8d6110ae003c001837f00922a0a022c41705c204942728045169200a2022c8b3113e215c3c1837f1472257c0fc81fd00062eac5334033800200cc298853907fe011a019c045099a0dd41b980510a7600cc17d831d0c4901460288045007e156402b8d09050d015e26684e517f615ec6ab834a80a301142098c92808b2f640008051007e1d8c022405588022eba022c40f0a6619ca01fc001022e014c01f862308e2011201fc0531866243c19e84c309a600fc5a988150765014e000882a80a3033406883210a1e2762026c439111d010e0a981330009007e00f8b268083000417e856d00860102025c28106fe28da024c8b309b6008c23f800f9046003c3c44047993e125417d8d24808b15b419e8c3305c602aa00fc713003e1a64024401f8dc6011c33486150c0a0204042807f0106013400f804503a20ab415481150a5617d436e823500961c2200fc01f0e250136023871305fa1c1c2178c450e19011e02387048097159c2254047808e02140408669182e177403f87090dc605bc67f86c4808f011436e81d10c0a011c03f808304620a043664047808e1c4c024cd0b0e1d011e376871300fa011c02480070009012634c866919261184025871300360744024404b8102021437286e6809319a430a8081010a31c437486910895011e02384c3103a324c040807f0106028c024890f00960054228899e8097012440e80a3192613ac5518ac900960bb422880a68097020403f89a5056226aa024c81d0146130c2768bbd06260bb428c8cc4808f011c389881d0092012c00d8adf08ca3312025c08500fe020c05089c08093243c2cb4047903a324c00082fb063a045c1438713003615d40558c130b120bbc0e08747089e0882022c01b0e25010e40d844f1a0100ee312827305e900a6170802791661e0c0078818802b13bc1c284f280271dcc39481ad0f1900160008201007a004c00a81150c9e006c0e8800505b9005601e87e5053e30e4038803b003600540e880271082272c0ed81d905fa11a41b9821900da15740e9889b0052228a00acc2908f230e4038803b003607443278027052e0c140c0840308020052020c55905fa206c19481cd1a02067c0af85828077000401d803d887210bc426403b807605f40908461190230e408a87e506d2208400d815d03a2150c219403b82421184091801f083900de6008bc2800f3654003403381160a92018c3dd02d900be28b84830b01009e29e82b6804722d44144021802622ba00bc4d118220a8a009c7e5003607446c88812801b2d24551817a80170bf4146820e800f004c0c240058a8e10ca000c00b000234540028c2b091a0fd428b845905ca161a002c00710ae001c18880071176002c00388b7000211bc61680071166011425f84fb09ae19f435e867b0cfe0004237800500162a742714005800e21843ab8001000e14e423785310852001429a840507fe003468d84d300ae002c112805b10c2014c5fe84b4801b00041ff886108de13fc00682470ae900362688539000211bc2988429000e218425a84bb17fa2ec40108856800b14e4000846f0a6210a41ff8405080e14d400388610016023401186cf0a3e0fd425a848f17fa325406180170142001426884fd001a215a002c53509a6000420283ff1a36016c69081f110c2002c203808d0046147c1fa86cf08de12d42478c950186005c0508007153a09dc2728c7703fe001200bc44d1a42092c14884d2800b0f6c3c1805f06da005c00287570e7a0a041cd8a1702d626ea00bc79b0f7e08a41554007903a00042378c2d000211bc25a800b0002009c092845b002e001c2b0853d08fa2d9c2ae86990d2e2aa4017867709ee1ee401e8684805f11b46ae86a6804f010c0004017802e000200fc4d10035001e0008007002f0ffc00d84d11885001e0058680800300cc018801b09a2001c01380170002002c25c83f507ee145c28e84b50ad6007c01d8036803f00bc00f8c8903b900ee18c8675024900de1bc83e9086e0e541ce8765112e13644b64033806200040058d01024a331c18e81de80630184003c001000e009428e84b8804b) (ReplayFast.packedGroup 4 0x4c5df836b037e2f040a34013800e00041f1882a802300c40e380ca80172ec456088b1165d002600c8007001a13440ec881d05fa0ebc0144003800602fc05b8391000e2c14000882b0032076426880208007006426881d9103a0bf41d78007001a000c06080cf160a00a4193802d00121f6c22640038032207459a800b165e13440ec82fd075e001c00681db0002004417081250666000c01d8013047224c400e8a1e8023006440e8b350016004417e8007001a00044e580d30932032c00b82390a3a1cb41f38035071d005e00c80070002272c0ec84990196207426882fd002e2dac2b6847b00430e1c02a856e802f147c008c81d05fa001c00087c90ada004423d4007803200340158007074e13c46cb845d0a162cd405d82168027005c009401980360004457801b10ae006c02340179166008c0f187fd035a1ce2008c00d002204941708d61004d004616b851900020a241f18c6305ae14640008289103a145c56680110036031c42b801716c2072200bc3a118220722008cc63002e14640ed81d909a212bc02a811f083615ac00840179b2a0062008c001105613442678c8903b20e1c631829f025614ec566836b0add00361178b59001a00442fd881d060215b400b8c21005e133c01083890002321c174847b070e23b2017c0171842))) (q (ReplayFast.packedGroup 3 0x13c00983a0802315cc008401789a23102008c0010efd003e0088d2b0f8d002e127800c80070034000800b001a000c00780050986006c57e876b002e325c3468b5303861fe400a401789a22bf426185f5002a2d4c027824f0027145c0a88c3480230004451803d114d003642b801f00861a84317800d000220743ba874110a201f436b882c801b000442b80030cb1002e21b804c801300fc001c00d0032001c0018041169200a2001c0070032134426781d903b6000417e80030012272c14f85570022002c162862d0b1e0dac11c80248017000400c800705fa000c004829f099e272c0ed81d900221414005855709a2) (q (ReplayFast.packedGroup 2 0x22bc001c003000e0012001c6b1002200240ea800f0006010c34f85f70026006c57e8005002220bc140820300e600343b58bc9006e147400540138036005c00d8afd000a1dac261801516a6017402780130015003e03e80028013000400d8743000a2bf43b58017001a002457e84c3002a003c24c8b5306ea) (ReplayFast.packedGroup 0 0x2000c002842d0019000e001889e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21740 : (runProg 6 (evenMask 217) (s21740,get4 s21740 0) p21740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h80 h84 h90 h93 h102 h107 h114 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5444 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z7275,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u121 Z2117 121),Z3524⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5692 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z7749 u28 28),Z1193,Z1193⟩,Z2403,Z3805⟩,⟨⟨(R u65 Z415 65),Z6597,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 Z1541 126),(R Z2849 u56 56),(R Z4488 u100 100)⟩,⟨⟨Z703,(R Z6886 u80 80),Z703,Z703⟩,Z1779,(R (R Z3258 u125 125) u128 128),(R (R (R Z5144 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z5474 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z7437 u80 80),Z1072,Z1072⟩,(R u44 Z2196 44),Z3575⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1276 121),Z7831,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2452 u107 107),Z3864⟩,⟨⟨Z473,Z6751,Z473,Z473⟩,Z1588,(R u57 Z2938 57),(R Z4619 u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z6922 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1831,Z3357,Z5215⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5610,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z7581,Z1110,Z1110⟩,Z2304,Z3645⟩,⟨⟨(R u71 Z324 71),(R Z5757 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1372,(R u57 Z2521 57),Z3898⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z6805,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,Z1634,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4991 u38 38) u100 100) u102 102)⟩,⟨⟨(R u65 Z843 65),Z6976,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),Z3415,(R Z5277 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5668 u100 100),Z88,Z88⟩,⟨(R u7 Z1145 7),Z7660,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2348,Z3725⟩,⟨⟨(R u7 Z340 7),Z5819,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),Z2735,Z4227⟩,⟨⟨Z647,(R Z6843 u28 28),Z647,Z647⟩,(R u65 Z1698 65),(R u62 (R u57 Z3129 57) 62),(R Z5034 u124 124)⟩,⟨⟨Z924,Z7083,Z924,Z924⟩,(R u71 Z2021 71),Z3470,(R (R (R Z5363 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5449 u100 100) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R Z7297 u28 28) u80 80),Z1046,Z1046⟩,(R Z2131 u107 107),Z3545⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5707 u100 100) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u56 56),Z7771,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2423,Z3824⟩,⟨⟨(R u65 Z424 65),Z6717,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1560,(R u120 Z2854 120),(R (R Z4523 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),Z6890,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1791,Z3318,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5492 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z7469 u80 80),Z1082,Z1082⟩,(R u44 Z2244 44),Z3613⟩,⟨⟨(R u7 Z306 7),(R (R Z5731 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1310 u28 28) u30 30),(R u44 Z2461 44),Z3874⟩,⟨⟨Z493,Z6763,Z493,Z493⟩,(R u93 Z1592 93),(R u57 Z2946 57),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z761,Z6927,Z761,Z761⟩,(R Z1893 u38 38),Z3375,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5636 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u118 118),(R Z7591 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2318,Z3661⟩,⟨⟨(R u71 Z328 71),Z5773,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1376,(R u121 Z2550 121),(R Z4131 u84 84)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z6811,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,(R (R Z1655 u80 80) u128 128),(R u57 Z3021 57),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u65 Z851 65),Z7054,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1992 7),Z3425,Z5291⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5673 u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z7698,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2360 62),Z3735⟩,⟨⟨(R u7 Z344 7),Z5834,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1484 93),Z2758,Z4339⟩,⟨⟨Z657,Z6856,Z657,Z657⟩,(R u65 Z1704 65),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨Z943,Z7145,Z943,Z943⟩,Z2030,Z3489,(R (R (R (R Z5371 u38 38) u90 90) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5456 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1053,(R Z7322 u28 28),Z1053,Z1053⟩,Z2171,Z3550⟩,⟨⟨Z268,(R (R (R Z5712 u38 38) u102 102) u115 115),Z268,Z268⟩,⟨Z1222,Z7798,Z1222,Z1222⟩,Z2435,Z3835⟩,⟨⟨(R u65 Z431 65),Z6724,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1577 u29 29),Z2865,(R (R Z4540 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),Z6894,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3326,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5589 u100 100) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1097 u30 30),(R Z7491 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u44 Z2250 44),Z3620⟩,⟨⟨(R u7 Z315 7),(R (R Z5737 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1352,Z2482,Z3878⟩,⟨⟨Z519,(R (R Z6783 u28 28) u80 80),Z519,Z519⟩,Z1598,(R u121 Z2956 121),Z4936⟩,⟨⟨(R Z780 u12 12),(R (R Z6936 u28 28) u80 80),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1914,Z3382,(R (R Z5261 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u118 118),Z7605,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2330,Z3689⟩,⟨⟨(R u71 Z332 71),(R Z5792 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1386,(R u116 (R u114 Z2602 114) 116),(R Z4162 u84 84)⟩,⟨⟨(R Z625 u29 29),(R Z6829 u28 28),(R Z625 u29 29),(R Z625 u29 29)⟩,Z1659,(R u57 Z3031 57),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z864,Z7061,Z864,Z864⟩,(R u7 Z1997 7),Z3441,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5679 u100 100) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z7715,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2380 126),Z3756⟩,⟨⟨(R u71 Z366 71),(R (R Z5868 u115 115) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u93 Z1495 93) u125 125),(R (R Z2769 u118 118) u125 125),(R (R (R Z4470 u38 38) u100 100) u102 102)⟩,⟨⟨Z683,Z6863,Z683,Z683⟩,(R (R Z1735 u38 38) u50 50),Z3231,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z7204,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R Z2055 u56 56),Z3503,(R (R Z5380 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5462 u38 38) u102 102) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1060 93),(R (R Z7413 u28 28) u80 80),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R (R Z2186 u108 108) u122 122),Z3568⟩,⟨⟨Z287,(R (R (R Z5717 u38 38) u102 102) u107 107),Z287,Z287⟩,⟨(R Z1229 u84 84),Z7820,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2448 u107 107),Z3859⟩,⟨⟨Z457,Z6740,Z457,Z457⟩,(R u93 Z1581 93),(R u120 (R u116 Z2911 116) 120),(R Z4594 u107 107)⟩,⟨⟨(R u7 Z725 7),Z6900,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u44 Z1823 44),Z3351,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5598 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z7524 u28 28),Z1103,Z1103⟩,(R u44 Z2259 44),Z3637⟩,⟨⟨(R u71 Z319 71),(R (R Z5749 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1364 u28 28),(R (R (R Z2505 u80 80) u108 108) u128 128),Z3882⟩,⟨⟨(R u76 Z574 76),(R Z6792 u80 80),(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2963 121),(R Z4964 u124 124)⟩,⟨⟨(R u1 Z814 1),Z6946,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1922 u102 102),Z3388,(R (R Z5267 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5662 u38 38) u100 100) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z7615,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2342 u125 125),Z3694⟩,⟨⟨(R u7 Z336 7),(R (R Z5800 u107 107) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1390,(R Z2635 u52 52),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u93 Z635 93),Z6838,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u65 Z1689 65),(R u121 Z3057 121),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u114 Z897 114),(R (R Z7072 u28 28) u80 80),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u71 Z2013 71),Z3447,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩,⟨⟨⟨Z164,(R (R Z5685 u100 100) u124 124),Z164,Z164⟩,⟨(R u71 Z1174 71),(R Z7736 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2393 126),Z3784⟩,⟨⟨Z387,Z6415,Z387,Z387⟩,(R (R u93 Z1499 93) u125 125),Z2825,(R Z4481 u100 100)⟩,⟨⟨(R Z699 u80 80),Z6875,(R Z699 u80 80),(R Z699 u80 80)⟩,Z1765,Z3254,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z973,Z7247,Z973,Z973⟩,(R (R Z2078 u100 100) u102 102),Z3517,(R (R (R Z5410 u90 90) u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5445 u100 100) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z7277,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u121 Z2119 121),Z3525⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z7751 u28 28),Z1203,Z1203⟩,Z2404,Z3806⟩,⟨⟨(R u65 Z418 65),Z6713,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u126 Z1542 126),(R Z2850 u56 56),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z704 u80 80),Z6887,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1787,(R (R Z3259 u125 125) u128 128),(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z5479 u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z7446 u28 28) u80 80),Z1076,Z1076⟩,(R u44 Z2198 44),Z3609⟩,⟨⟨(R Z298 u102 102),(R (R Z5725 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u121 Z1277 121),(R Z2453 u107 107),Z3866⟩,⟨⟨(R u76 Z479 76),Z6753,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1589,(R u57 Z2941 57),(R Z4666 u124 124)⟩,⟨⟨(R u71 Z749 71),Z6924,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u44 Z1833 44),Z3359,(R (R (R Z5247 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5615 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R Z7588 u28 28),Z1113,Z1113⟩,Z2310,Z3647⟩,⟨⟨(R u71 Z325 71),(R (R Z5759 u107 107) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1373,(R u121 (R u114 Z2538 114) 121),(R Z3903 u84 84)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z6807,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,Z1637,Z3018,(R Z4992 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z6994 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),Z3417,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5670 u100 100) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z7672,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2351 62),Z3727⟩,⟨⟨(R u7 Z341 7),(R Z5821 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u93 Z1475 93),Z2740,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨Z652,Z6848,Z652,Z652⟩,(R u65 Z1700 65),(R u62 (R u57 Z3130 57) 62),(R Z5037 u115 115)⟩,⟨⟨Z926,Z7084,Z926,Z926⟩,(R u71 Z2022 71),Z3471,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5452 u100 100) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1047 u29 29),(R Z7299 u80 80),(R Z1047 u29 29),(R Z1047 u29 29)⟩,Z2136,Z3546⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,Z7777,Z1210,Z1210⟩,Z2427,Z3825⟩,⟨⟨(R u65 Z427 65),Z6718,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1562,(R u120 Z2855 120),(R (R Z4524 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),(R Z6891 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1813 u100 100) u107 107),Z3321,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5502 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z7471 u80 80),Z1088,Z1088⟩,(R u44 Z2245 44),Z3615⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5733 u38 38) u102 102) u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1311 u28 28) u30 30),Z2463,Z3875⟩,⟨⟨(R Z514 u12 12),(R Z6764 u80 80),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u93 Z1594 93),(R u57 Z2947 57),Z4930⟩,⟨⟨Z772,Z6931,Z772,Z772⟩,(R Z1894 u38 38),Z3376,(R Z5257 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5653 u38 38) u100 100) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),(R Z7592 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2320,Z3663⟩,⟨⟨(R u71 Z329 71),(R (R Z5781 u115 115) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1377,(R u121 Z2551 121),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z599,Z6813,Z599,Z599⟩,(R (R Z1656 u80 80) u128 128),(R u57 Z3022 57),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),Z7055,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1993 7),Z3427,(R Z5293 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z7705,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2364 62),Z3739⟩,⟨⟨(R u71 Z361 71),(R Z5837 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u93 Z1485 93),Z2761,(R Z4364 u124 124)⟩,⟨⟨Z663,Z6858,Z663,Z663⟩,Z1706,(R u126 Z3209 126),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z954,Z7153,Z954,Z954⟩,(R Z2052 u38 38),Z3498,(R (R (R Z5372 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5457 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1054 93),Z7377,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2180,Z3563⟩,⟨⟨(R Z269 u38 38),(R (R Z5713 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u120 Z1223 120),Z7800,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2437,Z3837⟩,⟨⟨Z436,Z6730,Z436,Z436⟩,Z1578,Z2866,(R (R (R Z4547 u38 38) u102 102) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6895,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1819,Z3328,(R (R Z5192 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5590 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),Z7494,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u44 Z2253 44),Z3632⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5745 u38 38) u102 102) u115 115) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1358,(R (R Z2501 u108 108) u128 128),Z3879⟩,⟨⟨(R u76 Z522 76),(R Z6785 u80 80),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1604,(R u121 Z2957 121),(R (R (R Z4941 u38 38) u90 90) u102 102)⟩,⟨⟨Z782,(R Z6938 u80 80),Z782,Z782⟩,(R Z1919 u102 102),Z3384,(R (R (R Z5263 u38 38) u102 102) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5658 u38 38) u100 100) u102 102) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z7607,Z1129,Z1129⟩,Z2334,Z3690⟩,⟨⟨(R u71 Z333 71),(R (R Z5794 u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1387,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u93 Z628 93),Z6831,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u1 Z1663 1),(R u57 Z3032 57),(R (R (R Z5007 u38 38) u102 102) u115 115)⟩,⟨⟨Z866,Z7063,Z866,Z866⟩,(R u71 Z2007 71),Z3443,(R (R Z5350 u90 90) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5680 u100 100),Z141,Z141⟩,⟨(R u71 Z1169 71),Z7717,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2384 126),Z3757⟩,⟨⟨(R u71 Z367 71),Z6029,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u93 Z1496 93) u125 125),(R (R Z2770 u118 118) u125 125),(R (R (R Z4471 u38 38) u100 100) u102 102)⟩,⟨⟨Z686,Z6864,Z686,Z686⟩,(R u114 Z1746 114),(R Z3232 u64 64),(R (R Z5125 u84 84) u124 124)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z7216,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R (R Z2056 u38 38) u56 56),Z3505,(R (R Z5383 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5463 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1062,(R Z7416 u80 80),Z1062,Z1062⟩,(R Z2187 u122 122),Z3569⟩,⟨⟨Z294,(R (R (R Z5718 u38 38) u102 102) u107 107),Z294,Z294⟩,⟨Z1235,Z7822,Z1235,Z1235⟩,(R Z2449 u107 107),Z3860⟩,⟨⟨Z459,Z6741,Z459,Z459⟩,(R u93 Z1582 93),(R u120 Z2914 120),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u71 Z742 71),Z6918,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1825,Z3352,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5601 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z7547,Z1104,Z1104⟩,(R u44 (R Z2264 u12 12) 44),Z3641⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5752 u38 38) u102 102) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1365 u28 28),(R (R (R Z2506 u80 80) u108 108) u128 128),Z3883⟩,⟨⟨(R u76 Z580 76),Z6793,(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4979 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6948,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1923,Z3390,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5663 u100 100) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z7617,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2344 u125 125),Z3696⟩,⟨⟨(R u7 Z337 7),(R Z5801 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1392,(R Z2637 u52 52),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u93 Z637 93),(R Z6839 u28 28),(R u93 Z637 93),(R u93 Z637 93)⟩,(R u65 Z1692 65),(R (R (R Z3069 u107 107) u115 115) u124 124),(R Z5012 u107 107)⟩,⟨⟨(R u114 Z909 114),(R Z7074 u80 80),(R u114 Z909 114),(R u114 Z909 114)⟩,(R u71 Z2016 71),Z3449,(R (R Z5356 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5686 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1175 71),(R Z7741 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2396 u102 102),Z3786⟩,⟨⟨(R u1 Z389 1),Z6423,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 (R u93 Z1530 93) 126),Z2836,(R Z4483 u100 100)⟩,⟨⟨(R Z700 u80 80),Z6877,(R Z700 u80 80),(R Z700 u80 80)⟩,Z1768,Z3255,(R (R (R Z5138 u38 38) u84 84) u102 102)⟩,⟨⟨Z976,(R Z7250 u28 28),Z976,Z976⟩,(R u57 Z2089 57),Z3519,(R (R Z5417 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5446 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z7293 u80 80),Z1023,Z1023⟩,(R u121 Z2126 121),Z3528⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5701 u100 100) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R Z7753 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2407,Z3808⟩,⟨⟨(R u65 Z421 65),Z6715,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u126 Z1546 126),Z2851,(R (R Z4515 u38 38) u102 102)⟩,⟨⟨Z705,Z6888,Z705,Z705⟩,Z1788,(R (R Z3260 u125 125) u128 128),(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5486 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z7461 u80 80),Z1077,Z1077⟩,Z2207,Z3610⟩,⟨⟨(R u7 Z302 7),(R (R Z5728 u38 38) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u121 (R u93 Z1279 93) 121),Z2454,Z3868⟩,⟨⟨(R u76 Z481 76),Z6756,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u93 Z1590 93),(R u57 Z2943 57),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u71 Z751 71),Z6925,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u44 Z1836 44),Z3372,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5618 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z7589 u28 28),Z1114,Z1114⟩,Z2313,Z3649⟩,⟨⟨(R u71 Z326 71),(R Z5760 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1374,(R u121 (R u114 Z2541 114) 121),(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z6808 u28 28),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1643,(R u57 Z3019 57),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u65 Z847 65),Z7009,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1987 7),Z3422,(R (R Z5280 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5671 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z7688 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2354 62),Z3729⟩,⟨⟨(R u7 Z342 7),(R (R Z5830 u115 115) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u93 Z1476 93),Z2745,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z653,Z6849,Z653,Z653⟩,(R u65 Z1701 65),(R u62 Z3182 62),(R Z5040 u124 124)⟩,⟨⟨Z938,(R Z7097 u28 28),Z938,Z938⟩,(R u71 Z2023 71),Z3472,(R (R (R Z5366 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5454 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1049 u29 29),(R Z7300 u80 80),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u44 Z2151 44),Z3547⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5709 u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),Z7779,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2430,Z3830⟩,⟨⟨(R u65 Z428 65),Z6720,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1563,(R u120 Z2859 120),(R (R Z4527 u38 38) u102 102)⟩,⟨⟨(R u7 Z714 7),Z6892,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1814 u100 100) u115 115),Z3323,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1089,(R Z7473 u80 80),Z1089,Z1089⟩,(R u44 Z2247 44),Z3616⟩,⟨⟨(R u7 Z312 7),(R (R Z5734 u38 38) u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1314 u28 28) u30 30),(R u44 Z2472 44),Z3876⟩,⟨⟨(R Z515 u12 12),Z6772,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u93 Z1595 93),(R u57 Z2948 57),(R Z4932 u115 115)⟩,⟨⟨Z774,(R Z6932 u80 80),Z774,Z774⟩,Z1897,Z3378,(R (R Z5258 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1126 u118 118),(R Z7594 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2323,Z3665⟩,⟨⟨(R u71 Z330 71),(R Z5784 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1379,(R u116 (R u114 Z2589 114) 116),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z620 u29 29),Z6817,(R Z620 u29 29),(R Z620 u29 29)⟩,(R (R Z1657 u80 80) u128 128),(R u57 Z3029 57),(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z7058 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1995 7),Z3428,Z5297⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5676 u100 100) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z7707,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2367 62),Z3752⟩,⟨⟨(R u71 Z363 71),(R (R Z5845 u115 115) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u93 Z1487 93),(R (R Z2766 u118 118) u125 125),(R (R Z4427 u38 38) u102 102)⟩,⟨⟨Z667,Z6860,Z667,Z667⟩,Z1712,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102)⟩,⟨⟨(R Z964 u84 84),(R Z7195 u80 80),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2053 u38 38) u56 56),Z3500,(R Z5375 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5459 u38 38) u102 102) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,Z7382,Z1056,Z1056⟩,(R (R Z2183 u108 108) u122 122),Z3564⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5715 u38 38) u102 102) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1224 120),Z7802,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2441,Z3854⟩,⟨⟨Z440,Z6732,Z440,Z440⟩,(R Z1579 u29 29),(R Z2877 u115 115),(R (R (R Z4548 u38 38) u102 102) u124 124)⟩,⟨⟨(R u7 Z722 7),Z6896,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u44 Z1820 44),Z3333,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5591 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z7512 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u44 Z2254 44),Z3633⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5746 u38 38) u102 102) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1359,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3880⟩,⟨⟨(R u76 Z525 76),(R Z6786 u80 80),(R u76 Z525 76),(R u76 Z525 76)⟩,Z1606,(R u121 Z2961 121),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z6939 u80 80),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1920 u102 102),Z3385,(R (R Z5264 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5659 u38 38) u100 100) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z7612,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2336,Z3691⟩,⟨⟨Z334,(R (R Z5797 u107 107) u115 115),Z334,Z334⟩,Z1388,Z2632,(R (R Z4172 u84 84) u115 115)⟩,⟨⟨Z629,Z6832,Z629,Z629⟩,(R u1 Z1666 1),(R u57 Z3033 57),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨Z875,(R Z7068 u80 80),Z875,Z875⟩,(R u71 Z2010 71),Z3445,(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5682 u100 100) u115 115),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R Z7733 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2386 126),Z3760⟩,⟨⟨(R u71 Z370 71),(R Z6299 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u93 Z1497 93) u125 125),(R Z2771 u125 125),(R Z4476 u100 100)⟩,⟨⟨Z687,Z6866,Z687,Z687⟩,(R u114 Z1758 114),(R Z3233 u64 64),(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102)⟩,⟨⟨(R Z969 u115 115),(R Z7217 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u120 Z2064 120),Z3506,(R (R Z5398 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5466,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1064 93),(R Z7418 u80 80),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R (R Z2188 u108 108) u122 122),Z3570⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1239 57),Z7824,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2450 u107 107),Z3861⟩,⟨⟨(R Z462 u12 12),Z6743,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u93 Z1583 93),(R u120 (R u116 Z2923 116) 120),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u71 Z745 71),Z6919,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u44 Z1827 44),Z3353,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5606 u38 38) u102 102) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z7568 u28 28),Z1105,Z1105⟩,(R u44 (R Z2267 u12 12) 44),Z3642⟩,⟨⟨(R u71 Z321 71),(R Z5754 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1369,Z2507,Z3884⟩,⟨⟨(R u76 Z586 76),(R Z6796 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u57 Z2966 57) 62),(R Z4989 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z6961 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,Z3412,Z5270⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5664 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z7636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2345 u125 125),Z3708⟩,⟨⟨(R u7 Z338 7),(R (R Z5812 u107 107) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1393,(R Z2638 u52 52),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u93 Z641 93),(R Z6840 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u65 Z1694 65),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5019 u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7075 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2018 71),Z3452,(R (R (R Z5358 u90 90) u100 100) u115 115)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5688 u100 100) u115 115),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1182,(R Z7743 u28 28),Z1182,Z1182⟩,Z2401,Z3789⟩,⟨⟨(R u1 Z392 1),Z6431,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 (R u93 Z1535 93) 126),Z2838,(R Z4484 u100 100)⟩,⟨⟨(R Z701 u80 80),Z6884,(R Z701 u80 80),(R Z701 u80 80)⟩,Z1771,Z3256,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107)⟩,⟨⟨Z982,Z7265,Z982,Z982⟩,(R u57 Z2095 57),Z3521,(R Z5441 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5447 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1044 u29 29),(R Z7294 u80 80),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u121 Z2128 121),Z3531⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5703 u100 100) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),Z7769,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2413,Z3823⟩,⟨⟨(R u65 Z422 65),(R Z6716 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1553,(R u120 Z2853 120),(R (R (R Z4519 u38 38) u102 102) u107 107)⟩,⟨⟨(R u7 Z707 7),Z6889,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1790,(R (R Z3261 u125 125) u128 128),(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5489 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z7463 u80 80),Z1079,Z1079⟩,(R u44 Z2243 44),Z3611⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5730 u38 38) u102 102) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 (R u93 Z1280 93) 121),(R u44 Z2459 44),Z3873⟩,⟨⟨(R Z491 u90 90),Z6757,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u93 Z1591 93),(R u57 Z2944 57),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z754 u80 80),Z6926,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1871,Z3373,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5623 u107 107) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z7590 u28 28),Z1119,Z1119⟩,Z2316,Z3651⟩,⟨⟨(R u71 Z327 71),(R Z5772 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1375,(R u121 (R u114 Z2542 114) 121),(R (R Z4080 u38 38) u102 102)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z6810,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,(R Z1654 u128 128),(R u57 Z3020 57),(R Z4994 u100 100)⟩,⟨⟨(R u65 Z849 65),Z7016,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3424,(R Z5284 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5672 u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z7690 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2358 62),Z3733⟩,⟨⟨(R u7 Z343 7),(R Z5833 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1481 93),Z2757,(R Z4283 u90 90)⟩,⟨⟨Z654,Z6851,Z654,Z654⟩,(R u65 Z1703 65),(R u62 Z3191 62),Z5041⟩,⟨⟨Z940,Z7107,Z940,Z940⟩,Z2024,Z3475,(R (R (R Z5369 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1051 93),(R Z7302 u80 80),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2161,Z3548⟩,⟨⟨Z247,(R (R Z5710 u38 38) u102 102),Z247,Z247⟩,⟨(R u120 Z1217 120),Z7797,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2431,Z3833⟩,⟨⟨(R u65 Z430 65),Z6723,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1574 u29 29),(R u120 Z2860 120),(R (R (R Z4535 u38 38) u102 102) u115 115)⟩,⟨⟨(R u7 Z716 7),Z6893,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3324,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5588 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1092,Z7490,Z1092,Z1092⟩,(R u44 Z2248 44),Z3619⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5736 u38 38) u102 102) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1341,(R Z2478 u64 64),Z3877⟩,⟨⟨(R Z518 u12 12),(R Z6780 u80 80),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1597,(R u121 Z2955 121),(R Z4935 u124 124)⟩,⟨⟨(R Z779 u12 12),(R Z6933 u80 80),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1911,Z3380,(R (R (R Z5259 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),(R Z7596 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2325,Z3670⟩,⟨⟨(R u71 Z331 71),(R Z5788 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1384,(R u116 (R u114 Z2590 114) 116),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z621,Z6822,Z621,Z621⟩,(R (R Z1658 u80 80) u128 128),(R u57 Z3030 57),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z859,Z7060,Z859,Z859⟩,(R u7 Z1996 7),Z3430,(R Z5306 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z7713,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2377 126),Z3754⟩,⟨⟨(R u71 Z364 71),(R Z5852 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u93 Z1490 93),(R (R Z2767 u118 118) u125 125),(R (R (R Z4469 u38 38) u100 100) u102 102)⟩,⟨⟨(R Z677 u30 30),Z6862,(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1734 u38 38),Z3211,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z7202,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R (R Z2054 u38 38) u56 56),Z3501,(R (R Z5377 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5460 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1058 93),(R Z7400 u80 80),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R (R Z2185 u108 108) u122 122),Z3566⟩,⟨⟨(R Z271 u38 38),(R (R Z5716 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u120 Z1228 120),Z7809,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2443,Z3858⟩,⟨⟨Z446,(R Z6733 u80 80),Z446,Z446⟩,(R u93 Z1580 93),(R u120 (R u116 Z2910 116) 120),(R Z4554 u107 107)⟩,⟨⟨(R u7 Z723 7),Z6898,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1822,Z3341,(R (R (R Z5197 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5596 u100 100) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),Z7515,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u44 Z2256 44),Z3635⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5748 u38 38) u102 102) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1363 u28 28),(R (R Z2504 u80 80) u128 128),Z3881⟩,⟨⟨(R Z545 u107 107),(R Z6788 u80 80),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1614,(R u121 Z2962 121),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z811,(R Z6941 u80 80),Z811,Z811⟩,(R Z1921 u102 102),Z3386,(R (R (R Z5266 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5661 u38 38) u100 100) u102 102) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z7613,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2339,Z3692⟩,⟨⟨(R u7 Z335 7),(R Z5798 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1389,(R Z2634 u52 52),(R Z4176 u84 84)⟩,⟨⟨Z632,Z6834,Z632,Z632⟩,(R u1 Z1672 1),(R u57 Z3034 57),(R (R (R Z5010 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z887 u50 50),(R Z7069 u80 80),(R Z887 u50 50),(R Z887 u50 50)⟩,(R u71 Z2012 71),Z3446,(R (R Z5353 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5683 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R Z7734 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2390 126),Z3763⟩,⟨⟨(R Z386 u80 80),(R Z6345 u80 80),(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R u93 Z1498 93) u125 125),(R u62 Z2781 62),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z696,Z6868,Z696,Z696⟩,(R (R Z1760 u100 100) u102 102),(R Z3234 u64 64),(R (R Z5130 u84 84) u100 100)⟩,⟨⟨Z971,Z7241,Z971,Z971⟩,(R u120 Z2076 120),Z3512,(R (R Z5401 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5471 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1067 93),(R (R Z7434 u28 28) u80 80),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u44 Z2194 44),Z3572⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z5723 u38 38) u102 102) u107 107) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7826,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2451,Z3862⟩,⟨⟨(R u76 Z470 76),Z6750,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1585,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u71 Z746 71),Z6920,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u44 Z1829 44),Z3355,(R (R Z5211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5608 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z7578 u28 28),Z1107,Z1107⟩,Z2295,Z3644⟩,⟨⟨(R u71 Z322 71),(R (R Z5756 u107 107) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1370,(R u57 Z2518 57),Z3885⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6799,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1633,(R u62 (R u57 Z2971 57) 62),Z4990⟩,⟨⟨(R u65 Z840 65),Z6964,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1981 7),Z3413,(R Z5275 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5665 u100 100),Z87,Z87⟩,⟨(R u7 Z1143 7),(R Z7645 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2346 u125 125),Z3713⟩,⟨⟨(R u7 Z339 7),(R (R Z5816 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u76 Z1426 76),Z2719,(R (R Z4212 u38 38) u102 102)⟩,⟨⟨(R u93 Z644 93),(R Z6841 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u65 Z1695 65),(R u62 (R u57 Z3125 57) 62),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z917,(R Z7077 u80 80),Z917,Z917⟩,(R u71 Z2019 71),Z3469,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5689 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R Z7748 u28 28),Z1187,Z1187⟩,Z2402,Z3803⟩,⟨⟨(R u1 Z398 1),Z6447,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 (R u93 Z1536 93) 126),(R Z2848 u56 56),(R Z4486 u100 100)⟩,⟨⟨(R Z702 u80 80),Z6885,(R Z702 u80 80),(R Z702 u80 80)⟩,Z1773,Z3257,(R (R (R Z5141 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z7273,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u121 Z2115 121),Z3522,(R (R (R Z5443 u38 38) u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21740 ok21740)
