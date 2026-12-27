import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s28568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060122664) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 1026922976333217832) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9371954915616207143002) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 15570763808) (lf 2023669) (lf 2023669))) (node (node (lf 84122371432581) (lf 9060319304) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719399) (lf 1026926274868150316) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751184) (lf 675614713043927048) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249067201) (lf 936857586492899398) (lf 17249067201) (lf 17249067201))) (node (node (lf 14026940553) (lf 1116976278525018136) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 1144030862041055284) (lf 101717107859607) (lf 101717107859607)) (node (lf 794653) (lf 7010429357724455305228) (lf 794653) (lf 794653)) (lf 3424553)) (node (node (lf 12416393365) (lf 1116978477548339228) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117039) (lf 954868679756546112) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407277777123) (lf 8191237155624174780436) (lf 131407277777123) (lf 131407277777123)) (lf 3375461))) (node (node (node (lf 1597573) (lf 100059182366731) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 139646433034280) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224663142137864) (lf 1103472078591655956) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8121147495) (lf 1044931881579446308) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 136348770959436) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1026937269984591916) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 882780298318970888) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 14161207443) (lf 864774696171208728) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 864791189114060854) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862863) (lf 891789696731185164) (lf 140202833862863) (lf 140202833862863)) (lf 3522869)) (node (node (lf 8043492070650799079562) (lf 1026906483658948636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 116553870311496) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394278) (lf 828753600967917590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 102263909990452) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 1026943867054456872) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 909828290939273254) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 1116992771199516724) (lf 105564995960976) (lf 105564995960976)) (node (lf 14161600663) (lf 828759097586614280) (lf 14161600663) (lf 14161600663)) (lf 3326223)) (node (node (lf 7822122132367603810436) (lf 9150566928849641881624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916399583387) (lf 1144014369366573110) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 828744804740546580) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 5100634152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 1026937269984591948) (lf 4765294659) (lf 4765294659)) (node (lf 16040681643) (lf 1044949472826228758) (lf 16040681643) (lf 16040681643)) (lf 85770966892555))) (node (node (node (lf 1105927) (lf 981884783653765174) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 100060390408236) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 7231754255613330292744) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 999900284157935664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 8412417942723020161048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 125351037042740) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 8781532959386884407304) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 12282224791) (lf 837755296490553372) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 1116994970222919738) (lf 69823350956091) (lf 69823350956091)) (node (lf 195719848296484) (lf 7674584206371291693076) (lf 195719848296484) (lf 195719848296484)) (lf 3342667)) (node (node (lf 12819095703) (lf 126450682724392) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8265123246295321624660) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911023) (lf 101166075904032) (lf 16040911023) (lf 16040911023)) (lf 981868290710913048)))) (node (node (node (node (lf 548869) (lf 102263909990440) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 954868679756480552) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 9372063002007264231514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 936856480001851424) (lf 2023651) (lf 2023651))) (node (node (lf 83572548509830) (lf 123154362794056) (lf 83572548509830) (lf 83572548509830)) (node (lf 4228243499) (lf 119852807815212) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 828744803935240200) (lf 1745107) (lf 1745107)) (node (lf 1157564758855778496) (lf 936859785516154954) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1543675923) (lf 954846689523826712) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1035951066443415604) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 7674512144379207122956) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 50031738724379) (lf 7822239228152575868956) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 954868679756578880) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777095) (lf 1044943975133790228) (lf 131407277777095) (lf 131407277777095)) (lf 3359079))) (node (node (node (lf 1597575) (lf 105557411594251) (lf 1597575) (lf 1597575)) (node (lf 15302172834) (lf 125351037075496) (lf 15302172834) (lf 15302172834)) (node (lf 14698537163) (lf 1103490770289606676) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098442) (lf 1008922874092453972) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 1026940568519524396) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 127552475889672) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 1220629) (lf 981868287690866712) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 9371810780636921724982) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17114587295) (lf 7674584201973245181964) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1008922871206674504) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355080093924) (lf 7674638250666331865110) (lf 136355080093924) (lf 136355080093924)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 116557561364532) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1144039658134208552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 134702926594110) (lf 5302214727) (lf 5302214727)) (node (lf 16712130793) (lf 1071957877524906022) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302673) (lf 1117015862219309152) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1008908577555300404) (lf 3959857203) (lf 3959857203)) (node (lf 16577519767) (lf 1044931879700398088) (lf 16577519767) (lf 16577519767)) (lf 3162391)) (node (node (lf 954848893111279748) (lf 9150611964845915668504) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 102816351084699) (lf 8486457137089800208438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876195) (lf 828747003763834900) (lf 1876195) (lf 1876195)) (lf 3342661)) (node (node (lf 2214846487) (lf 125351036813352) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 1026940568519524428) (lf 6644359235) (lf 6644359235)) (node (lf 130857723052202) (lf 6125057707475405668378) (lf 130857723052202) (lf 130857723052202)) (lf 123154362793995))) (node (node (node (lf 581639) (lf 1035927976698888203) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 1008906378532012076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 5682263782215928414216) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 7674728336952530599984) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288473613) (lf 83566373699608) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 116553870311476) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 7674755336560062316552) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 13745439023113) (lf 981870486713892892) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 1008908577555447866) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 7674593213570546450452) (lf 130307766132933) (lf 130307766132933)) (lf 3244369)) (node (node (lf 35736342732825) (lf 864791188308672552) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 9371927890719907987540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203773452463) (lf 891803990382395424) (lf 140203773452463) (lf 140203773452463)) (lf 1143997877296545816)))) (node (node (node (node (lf 286739) (lf 9328721960) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1116998268757737512) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 9372063005305799114848) (lf 13893165251) (lf 13893165251)) (node (lf 1859763) (lf 6494001601647080685604) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 136348502523976) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 116553870311468) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1044917586049024008) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 130857454469230) (lf 3227907) (lf 3227907))) (node (node (lf 3422740499) (lf 1143997876691959832) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932668928030) (lf 7305586270103599759372) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457325)) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371810785588751548590) (lf 1144019866924712000) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 128108608413863) (lf 101165136347158) (lf 128108608413863) (lf 128108608413863)) (lf 3342703))) (node (node (node (lf 1335443) (lf 116557561364524) (lf 1335443) (lf 1335443)) (node (lf 15302172804) (lf 981901273039798312) (lf 15302172804) (lf 15302172804)) (node (lf 44535388921869) (lf 134705744871444) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 828755801064947750) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 1117009265149542484) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 1117018059967332396) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827015) (lf 1044925282630533128) (lf 1827015) (lf 1827015)) (lf 3244301)) (node (node (lf 46732801187861) (lf 1143997876692123672) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1008906378532159542) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 7305703363693911605260) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 2214830101) (lf 8412724189696705167388) (lf 2214830101) (lf 2214830101)) (node (lf 141300197695665) (lf 1117012562409111624) (lf 141300197695665) (lf 141300197695665)) (node (lf 16644907238) (lf 936849887629803542) (lf 16644907238) (lf 16644907238)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 123151745187851) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 5100699692) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 134705745264708) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 1044943976341749798) (lf 2105589) (lf 2105589))) (node (node (lf 1433739) (lf 1117019159478976523) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 981890277923356724) (lf 12550856883) (lf 12550856883)) (node (lf 1745049) (lf 936849886690279432) (lf 1745049) (lf 1745049)) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 819740897712603164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846779546229620890) (lf 8412724203990356328502) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007363) (lf 792714901499150356) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 4228112411) (lf 102258474123304) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1026943867054456908) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 828753601236353050) (lf 1957999) (lf 1957999)) (lf 83571943735320))) (node (node (node (lf 1630343) (lf 954865384912748602) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 102259682132012) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 828743704423596040) (lf 5436448785) (lf 5436448785)) (node (lf 140203773386943) (lf 936853188446388286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957257) (lf 1008889885857480728) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 126450682921012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 5534689831825006821388) (lf 122060489179290) (lf 122060489179290)) (lf 3227941)) (node (node (lf 84122774184073) (lf 819740897712701468) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251527134608588390430) (lf 8412670162993851039802) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9003074085041039229124) (lf 1044931880505704468) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162463)) (node (node (lf 87045020344130017658339344) (lf 1008906378532012072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 24696963120) (lf 101166881308704) (lf 24696963120) (lf 24696963120)) (lf 837755301926486044)))) (node (node (node (node (lf 1106053) (lf 119856096297000) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 119852807815208) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1103496267042521096) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 1044926384021225508) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 123154362794060) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 136347495530540) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 738665108095631368) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 1044949476047454278) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 837753098406936600) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 837769591349788726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 6493947545257412608012) (lf 140202833862875) (lf 140202833862875)) (lf 3375413)) (node (node (lf 120409073885339) (lf 1116978477548503068) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371806279240076607646) (lf 9371900858127027437632) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 135805726941351) (lf 828752501456273430) (lf 135805726941351) (lf 135805726941351)) (lf 3457393))) (node (node (node (lf 1089541) (lf 123151745122315) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1144030862041055272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 16443179040) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 1044931881713664038) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 1026940571136852058) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 100060658843700) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1630359) (lf 7674593206973476683784) (lf 1630359) (lf 1630359)) (lf 3211535)) (node (node (lf 86321931657349) (lf 8412670144302153367576) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414164371814563866) (lf 981884780365316150) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821471) (lf 127555697999884) (lf 17248821471) (lf 17248821471)) (lf 3375425)) (node (node (lf 103914386186389) (lf 100059182366760) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151792) (lf 1117018059967332424) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906660523) (lf 7305793441184017317910) (lf 15906660523) (lf 15906660523)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 837769595577647158) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508168) (lf 126450682724396) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966989007) (lf 134706148212846) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 855785096081817648) (lf 2007229) (lf 2007229))) (node (node (lf 1695879) (lf 6715317487938654404632) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 5100863540) (lf 12550824083) (lf 12550824083)) (node (lf 16711950549) (lf 7674701293364533772296) (lf 16711950549) (lf 16711950549)) (lf 3195163)) (node (node (lf 10268893331) (lf 981870486713860124) (lf 10268893331) (lf 10268893331)) (node (lf 12953559197) (lf 864793388137316410) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 936830091722489876) (lf 1876069) (lf 1876069)) (lf 3490121)) (node (node (lf 6375858207) (lf 116553870114856) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1117018059967332428) (lf 15235375299) (lf 15235375299)) (node (lf 8523735087) (lf 891813891624452122) (lf 8523735087) (lf 8523735087)) (lf 83571943997464))) (node (node (node (lf 79790579942186610048679940) (lf 1116994971498381370) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351104630041640972) (lf 105557948629036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15034097870) (lf 7674512142180183867400) (lf 15034097870) (lf 15034097870)) (node (lf 1153061708313116862) (lf 936856486981271620) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 9731940489) (lf 819738698689380376) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 1008922871206674484) (lf 101717107957911) (lf 101717107957911)) (node (lf 745549) (lf 6124985642184786214924) (lf 745549) (lf 745549)) (lf 3260711)) (node (node (lf 10268893321) (lf 981870486713958428) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117051) (lf 8412724206189379584058) (lf 140200686117051) (lf 140200686117051)) (node (lf 56631493189671) (lf 127555698065428) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)) (node (node (lf 87046201075363972785569808) (lf 864793387331960872) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125357547602052) (lf 9372062998708729348180) (lf 125357547602052) (lf 125357547602052)) (node (lf 974899) (lf 107764488110112) (lf 974899) (lf 974899)) (lf 981870490002604060))))) (node (node (node (node (node (lf 90117) (lf 3489988619) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 1035930175722176552) (lf 3422871587) (lf 3422871587)) (node (lf 56629748359235) (lf 8486529214475047567450) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 130854232637472) (lf 2007267) (lf 2007267))) (node (node (lf 684626317392527492) (lf 116557292929096) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 1116998268757737516) (lf 4228259887) (lf 4228259887)) (node (lf 15034097808) (lf 6051207670890045292552) (lf 15034097808) (lf 15034097808)) (node (lf 17249018081) (lf 999907981276201030) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 1143997876691894296) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 1008926169741606964) (lf 135802102669479) (lf 135802102669479)) (node (lf 696397) (lf 7231790286609372577804) (lf 696397) (lf 696397)) (lf 3457321)) (node (node (lf 12416393353) (lf 1144000075715215388) (lf 12416393353) (lf 12416393353)) (node (lf 140200686117023) (lf 981890277923422272) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108608643271) (lf 1044942875622146068) (lf 128108608643271) (lf 128108608643271)) (lf 3391845))) (node (node (node (lf 1138823) (lf 100064886702124) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 116553870311464) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 134702523645972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 891813892295540772) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 981901273039798283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1035944469373550636) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 891787497707929608) (lf 14295916693) (lf 14295916693)) (lf 3211529)) (node (node (lf 12013756563) (lf 864774696439644184) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 7822284278442500816950) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202833862815) (lf 936825693675978764) (lf 140202833862815) (lf 140202833862815)) (lf 3359031)) (node (node (lf 8043618172539944263818) (lf 1116978477548535836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 123151745384520) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076843046387410583718) (lf 7305658333195195957270) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 105557411659787) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1117015860944044072) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 134705745018918) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 936849888703545382) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886352016) (lf 1144014369366392884) (lf 12886352016) (lf 12886352016)) (node (lf 16577716423) (lf 7231916385199915925512) (lf 16577716423) (lf 16577716423)) (lf 3178773)) (node (node (lf 954848893111279762) (lf 9371927857734559154200) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015911276715) (lf 8043735279319965663286) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806339) (lf 7305586274501646270484) (lf 6778806339) (lf 6778806339)) (lf 3547567)) (node (node (lf 103364630315148) (lf 116553870049320) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033730115) (lf 1117009263874179148) (lf 5033730115) (lf 5033730115)) (node (lf 15235375275) (lf 8781587010278994346006) (lf 15235375275) (lf 15235375275)) (lf 9060024331))) (node (node (node (lf 73735) (lf 1008906381149601846) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 100060658843692) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 7305541231908302716936) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640414) (lf 127555698294832) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187857) (lf 9150287705672744402968) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 126450682888244) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 7674737322161552801800) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 6715326495144419672198) (lf 864776894657429532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211759) (lf 1144016568389795898) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474425541) (lf 1044925283435839508) (lf 128108474425541) (lf 128108474425541)) (lf 3391821)) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8412697198885266473044) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114718415) (lf 891802890870751264) (lf 17114718415) (lf 17114718415)) (lf 1008889888475185176)))) (node (node (node (node (lf 155659) (lf 105557411561483) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 981890277923356712) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 8486529217773582450784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2023635) (lf 936857579513495584) (lf 2023635) (lf 2023635))) (node (node (lf 83572548509828) (lf 125353386082376) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449468971) (lf 123151745351724) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 7231799291609604079624) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 999913478834339920) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1008889885857579032) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1117015860944044084) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (lf 3309867)) (node (node (lf 85231410240267290920763402) (lf 8264961085922410414108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 981890277923455040) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 1044949472692011028) (lf 131407277777063) (lf 131407277777063)) (lf 3162479))) (node (node (node (lf 1204363) (lf 9060286508) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 126450682921000) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 1103492969312894996) (lf 14698504387) (lf 14698504387)) (node (lf 17114800375) (lf 7674737337554715590692) (lf 17114800375) (lf 17114800375))) (node (node (lf 702640716170477700) (lf 1026937269984591883) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 1026943867054456876) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827027) (lf 6493992579054663139336) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 29139004497941) (lf 1008889885857742872) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475160) (lf 100060658991158) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161129118) (lf 828753600296828940) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391803)) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 1026937269984591944) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 1044931880639922198) (lf 136355080093924) (lf 136355080093924)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 119856096297012) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 100059182432300) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 134704134553680) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 7305793449980110340134) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433745) (lf 1144037459715145824) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 105557948629044) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568218308758) (lf 855785093397463048) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211543)) (node (node (lf 1237015) (lf 9150620972045170425880) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 9371900852629469298742) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 4228128799) (lf 136347495268392) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1035947767908483148) (lf 13356277955) (lf 13356277955)) (node (lf 129757540335786) (lf 6272631660065350516762) (lf 129757540335786) (lf 129757540335786)) (lf 126452897726475))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1026920777309929516) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 666607513789169672) (lf 5436465229) (lf 5436465229)) (node (lf 141304358887615) (lf 7674737344151785357360) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5435957261) (lf 83567715876888) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 119852807847988) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 8191291192222633558024) (lf 120410684874907) (lf 120410684874907)) (lf 3326241)) (node (node (lf 18143619768329) (lf 1008892084880769052) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705567) (lf 1026922976333365306) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307766132901) (lf 1044926382947483668) (lf 130307766132901) (lf 130307766132901)) (lf 3260753)) (node (node (lf 53328528777241) (lf 100060658843688) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 8412724220483030745172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144045712428351662) (lf 936839987327189024) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85771235459100)))) (node (node (node (node (lf 548883) (lf 9060319272) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1144019866924613672) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 9371981942711529554020) (lf 15503777987) (lf 15503777987)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 139647037456456) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 119852807847980) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 828747002958528520) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 7674737355146901635140) (lf 3252619) (lf 3252619))) (node (node (lf 5570224147) (lf 7084369463003828371480) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 1144039658134208564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577569822) (lf 7674521151578461880332) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178801)) (node (node (lf 120407194837147) (lf 864776895462899740) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588751548574) (lf 8043735284817523802176) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 131407143526599) (lf 891795194289324054) (lf 131407143526599) (lf 131407143526599)) (lf 3375473))) (node (node (node (lf 1597587) (lf 119852807585799) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1008922871206674472) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1103512760522489876) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 828759099599880230) (lf 17114783975) (lf 17114783975))) (node (node (lf 385041) (lf 1144030862041055243) (lf 385041) (lf 385041)) (node (lf 3288703017) (lf 1144039658134208556) (lf 3288703017) (lf 3288703017)) (node (lf 2023647) (lf 828753600028393480) (lf 2023647) (lf 2023647)) (lf 3260685)) (node (node (lf 46732801122309) (lf 1008889885857775640) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 1116992771199664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 882806691430170636) (lf 6510223393) (lf 6510223393)) (lf 3277119)) (node (node (lf 2214830093) (lf 9150593952646429409308) (lf 2214830093) (lf 2214830093)) (node (lf 869299194305118384) (lf 1144034160575987784) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16644907236) (lf 999900282413105174) (lf 16644907236) (lf 16644907236)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 125351036878859) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 116553870114860) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 134705745281094) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 1044949473899970598) (lf 2105581) (lf 2105581))) (node (node (lf 1695883) (lf 1144040757645852683) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 1008911876090232884) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 999900281473581064) (lf 2040033) (lf 2040033)) (lf 3326231)) (node (node (lf 10256524826167014998022) (lf 85766739132444) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 9150593966940080570422) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 101165002129428) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 6375596059) (lf 105557411659816) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1117015860944044108) (lf 13624729795) (lf 13624729795)) (node (lf 8523735143) (lf 6494019610548032061466) (lf 8523735143) (lf 8523735143)) (lf 83572212269080))) (node (node (node (lf 1122313) (lf 981886982677020730) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 954865381221548076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223433) (lf 7010429355525432049672) (lf 6510223433) (lf 6510223433)) (node (lf 1153061708850118878) (lf 127556101013566) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3288604689) (lf 1026904284635398168) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 136347495530548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 5682263784414951669772) (lf 120410617757850) (lf 120410617757850)) (lf 3162407)) (node (node (lf 101715094462613) (lf 85766739230748) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251522628260181950494) (lf 9150539925943575281722) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074085041039229092) (lf 882806691967041556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244383)) (node (node (lf 87046200935750735069642768) (lf 1026920777309929512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 202317522141232) (lf 891809487940616224) (lf 202317522141232) (lf 202317522141232)) (lf 85771235721244)))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 1138821) (lf 1138821)) (node (lf 55528088969251) (lf 123151745351720) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453641) (lf 134705744773128) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 828759099465662500) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 125351037075467) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 139646433067052) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 747672307484590088) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 1044949476315889738) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 837753098675372056) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8043618185729653817398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 828747003226963980) (lf 123710025195679) (lf 123710025195679)) (lf 3391797)) (node (node (lf 120409073901723) (lf 954848888547278876) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 8265123235300205346880) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 7305649325995941199894) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))) (node (node (node (lf 872488965) (lf 125351036813323) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167947789) (lf 16443572256) (lf 5167947789) (lf 5167947789)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 1035947767908483083) (lf 647179) (lf 647179)) (node (lf 105564995960976) (lf 954863182198259764) (lf 105564995960976) (lf 105564995960976)) (node (lf 2023575) (lf 1044926382142177288) (lf 2023575) (lf 2023575)) (lf 3244303)) (node (node (lf 117108525703317) (lf 9150539907251877609496) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414162721943142426) (lf 1008906378532192310) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821457) (lf 7231979437793722482700) (lf 17248821457) (lf 17248821457)) (lf 3408193)) (node (node (lf 86321998758028) (lf 102258474057768) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231119024) (lf 1144050653250650184) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906463915) (lf 7674728322658879438870) (lf 15906463915) (lf 15906463915)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 100064618414134) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732491784) (lf 136347495333932) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040730831) (lf 5460866824533992112136) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 882806693846089776) (lf 1941693) (lf 1941693))) (node (node (lf 1433759) (lf 702645109585575960) (lf 1433759) (lf 1433759)) (node (lf 837769598262853778) (lf 116553870278708) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101239449) (lf 7674728314962298044424) (lf 15101239449) (lf 15101239449)) (lf 3244315)) (node (node (lf 12282175639) (lf 1008892084880736284) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365660) (lf 8265006138411358617658) (lf 105565801365660) (lf 105565801365660)) (node (lf 195719848542276) (lf 127553281196052) (lf 195719848542276) (lf 195719848542276)) (lf 3162443)) (node (node (lf 10671579287) (lf 119852807651368) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 1144039658134208588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503584176538181550126) (lf 936849887898239002) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 83571944030232))) (node (node (node (lf 79791760533807327459983364) (lf 105562176553024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510409228) (lf 105558217064492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123159329751184) (lf 8191020976244990836744) (lf 123159329751184) (lf 123159329751184)) (node (lf 1148553160883421374) (lf 999906881764573252) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11879456909) (lf 83567715909656) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1026937269984591924) (lf 105015777091751) (lf 105015777091751)) (node (lf 745501) (lf 6272559594774731063308) (lf 745501) (lf 745501)) (lf 3309863)) (node (node (lf 12416393367) (lf 1008892084880834588) (lf 12416393367) (lf 12416393367)) (node (lf 106115691372719) (lf 8486511182484352008250) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 7305766418486741418004) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)) (node (node (lf 1335331) (lf 102259682132008) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 8412724223781565628506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 108863999754272) (lf 811059) (lf 811059)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 155653) (lf 100059182333963) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 105557948629032) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 9371972930014716657754) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007251) (lf 891817184522125344) (lf 2007251) (lf 2007251))) (node (node (lf 79174032212100) (lf 119855827861576) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1144019866924613676) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 127556637884486) (lf 17249018049) (lf 17249018049))) (node (node (lf 936845489248239752) (lf 819738698689445912) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642841255) (lf 1144034160575987764) (lf 105015642841255) (lf 105015642841255)) (node (lf 696349) (lf 7305577262904345001996) (lf 696349) (lf 696349)) (lf 3162411)) (node (node (lf 828746454143238280) (lf 819740898920677404) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911309487) (lf 1116998268757803072) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643239) (lf 7674737328758622568468) (lf 128108608643239) (lf 128108608643239)) (lf 3424613))) (node (node (node (lf 1204359) (lf 102258474057739) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 119852807847976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175202411205714526218) (lf 1103486372243030036) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523800679) (lf 936849888569327652) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 981901276328181844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 1117009263874179116) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 936823494652723208) (lf 117112149942421) (lf 117112149942421)) (lf 3227913)) (node (node (lf 14161240211) (lf 9150449835259330035736) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897432) (lf 8043645207327418089526) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587355) (lf 6493992581253686394892) (lf 17114587355) (lf 17114587355)) (lf 3408183)) (node (node (lf 8043618172539877081226) (lf 8043735265026314502172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421881) (lf 125351037075528) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 7674593214670058078230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 9060286516) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 1144037459110920232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 134702523875376) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 999900283486847014) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 1117015861950873696) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 102259682132020) (lf 1466419) (lf 1466419)) (node (lf 14966907031) (lf 7305703361494888349704) (lf 14966907031) (lf 14966907031)) (lf 3195157)) (node (node (lf 954846693886673028) (lf 9150593950447406153752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 8265096208204882935862) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806307) (lf 7674521155976508391444) (lf 6778806307) (lf 6778806307)) (lf 3195205)) (node (node (lf 1302559) (lf 119852807585832) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1144030862041055308) (lf 5033746499) (lf 5033746499)) (node (lf 130857723248842) (lf 101165404782618) (lf 130857723248842) (lf 130857723248842)) (lf 9060286475))) (node (node (node (lf 188423) (lf 1008906381418037302) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 954863182198259756) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 7674476113383164837896) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640382) (lf 1071957878195994672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1140957193) (lf 9371648634557661675544) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 136347495497780) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1044943974328483848) (lf 122610245066955) (lf 122610245066955)) (lf 3211553)) (node (node (lf 1253401) (lf 85767007600668) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 954865381221695546) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108474425509) (lf 828753600833699860) (lf 128108474425509) (lf 128108474425509)) (lf 3178833)) (node (node (lf 14966841503) (lf 139646432870440) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114718383) (lf 936838887815544864) (lf 17114718383) (lf 17114718383)) (lf 1035911486239457304)))) (node (node (node (node (lf 286731) (lf 9060286504) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 1008911876090232872) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 9150612004428334268512) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2023603) (lf 127556636950560) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 126452897726536) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 136347495497772) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 7305586267904576503816) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 127557308973136) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 1026904284635496472) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 1144037459110920244) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 1044916486805815308) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789)) (node (node (lf 85232590831888008332066826) (lf 9150404801462079504412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833759) (lf 1008911876090331200) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805324288199) (lf 1044957169273520148) (lf 135805324288199) (lf 135805324288199)) (lf 3285391))) (node (node (node (lf 1335435) (lf 5100634123) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 136347495530536) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1103496267847827476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 1044943976207532068) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174300680324) (lf 1035944469373550603) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719401) (lf 1117015860944044076) (lf 3288719401) (lf 3288719401)) (node (lf 1728711) (lf 828752500516749320) (lf 1728711) (lf 1728711)) (lf 3178765)) (node (node (lf 46731190542357) (lf 1035911484024619032) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780440) (lf 954863182198407222) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 7305658327697637818380) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 15944730714125) (lf 9371900838335818137628) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 1117009263874179144) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638249700) (lf 882806692101259286) (lf 15638249700) (lf 15638249700)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 123151745187847) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 105557411659820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 16443572408) (lf 7449731147) (lf 7449731147)) (node (lf 16712016057) (lf 7674728331454972461094) (lf 16712016057) (lf 16712016057))) (node (node (lf 1695889) (lf 1117018061242564708) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 105558217064500) (lf 3557187603) (lf 3557187603)) (node (lf 1843413) (lf 882806691161735176) (lf 1843413) (lf 1843413)) (lf 3227927)) (node (node (lf 30238247673875) (lf 9372062965723380514840) (lf 30238247673875) (lf 30238247673875)) (node (lf 855787295844221082) (lf 8265123229802647207990) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 7674539170375017906196) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 6375612447) (lf 139646432804904) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1117012562409111628) (lf 13624713411) (lf 13624713411)) (node (lf 130857051963562) (lf 6493992588950267789338) (lf 130857051963562) (lf 130857051963562)) (lf 702645113813434392))) (node (node (node (lf 1237127) (lf 102263641669690) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1144014369366392876) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 6124985639985762959368) (lf 5436448841) (lf 5436448841)) (node (lf 140204310388959) (lf 1044943977012838448) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214731785) (lf 83567984312344) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 123151745384500) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060489244874) (lf 1044949471886704648) (lf 122060489244874) (lf 122060489244874)) (lf 3178789)) (node (node (lf 18143619751945) (lf 1116978477548273692) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 1116994970222952506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108474179749) (lf 7305676346494193844244) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 53328528744465) (lf 954863182198259752) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681115943859833552900) (lf 9150593983432754987092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449747505) (lf 127554489204768) (lf 7449747505) (lf 7449747505)) (lf 85771235524636)))) (node (node (node (node (lf 548899) (lf 116557292929064) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 5100863528) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1103463281693196296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108019663920054450) (lf 7305658340891777351716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 614411) (lf 116557561364556) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 123151745384492) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 7231817306008113594376) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 1044943978355015748) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 819738699897421848) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1144050653250650164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321435) (lf 6051225687487578062860) (lf 15101321435) (lf 15101321435)) (lf 3244337)) (node (node (lf 102814874558611) (lf 7822284264148849655836) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371810785588751483038) (lf 8265096213702441074752) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 127008828350631) (lf 936831191234117654) (lf 127008828350631) (lf 127008828350631)) (lf 3408241))) (node (node (node (lf 1597603) (lf 119852807585803) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996941) (lf 134702523662358) (lf 5167996941) (lf 5167996941)) (node (lf 2089207) (lf 7305703377987562766374) (lf 2089207) (lf 2089207))) (node (node (lf 647185) (lf 1008926172627337306) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 1144050653250650156) (lf 4362477613) (lf 4362477613)) (node (lf 1826967) (lf 7231871349203642138632) (lf 1826967) (lf 1826967)) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 1116976278525280280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 1144014369366540342) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 891813890684928012) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309887)) (node (node (lf 1946329101) (lf 8486529180390187106332) (lf 1946329101) (lf 1946329101)) (node (lf 9445602264933595545776) (lf 1026943867054456904) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960227) (lf 127555698081814) (lf 16040960227) (lf 16040960227)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 126450682724363) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 119852807651372) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 134705745363024) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 828759099868315690) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 1144050654123114616) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 1026926274868150324) (lf 12282388627) (lf 12282388627)) (node (lf 1843353) (lf 127555697967112) (lf 1843353) (lf 1843353)) (lf 3424537)) (node (node (lf 10256632915856673923078) (lf 85767007567900) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559227) (lf 9371954895824997842998) (lf 12953559227) (lf 12953559227)) (node (lf 1859779) (lf 855765297221861396) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 4228112407) (lf 4832264232) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1144037459110920268) (lf 15235342531) (lf 15235342531)) (node (lf 7449927727) (lf 828759098794573850) (lf 7449927727) (lf 7449927727)) (lf 819738704125280280))) (node (node (node (lf 40134926016521) (lf 1026922976333217803) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068262641749675245580) (lf 981886979388424236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436416017) (lf 7231790284410349322248) (lf 5436416017) (lf 5436416017)) (node (lf 1153061708850118846) (lf 891820490707484740) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 5436088337) (lf 1116976278524985368) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 139646433067060) (lf 105015777091763) (lf 105015777091763)) (node (lf 794715) (lf 666609712812425228) (lf 794715) (lf 794715)) (lf 3211559)) (node (node (lf 10268893333) (lf 85767007666204) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405495) (lf 8265123232001670463546) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074083391570215076) (lf 891813891221798932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151)) (node (node (lf 87046201075363972919820304) (lf 1035927976698888232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125358554259650) (lf 9150621005030519259220) (lf 125358554259650) (lf 125358554259650)) (node (lf 24696717360) (lf 127555160375328) (lf 24696717360) (lf 24696717360)) (lf 954848888546885643)))) (node (node (node (node (lf 1204357) (lf 136348770959400) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 125351037042728) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1103463281961631756) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 7305703376888051138596) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 126450682920971) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 981901273039798316) (lf 12819226795) (lf 12819226795)) (node (lf 5704818709) (lf 792708304429383688) (lf 5704818709) (lf 5704818709)) (node (lf 3547567) (lf 1071984268622544976) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 7822257240352062128152) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719513) (lf 8264979114614571089974) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321423) (lf 7305604284502109274124) (lf 15101321423) (lf 15101321423)) (lf 3424565)) (node (node (lf 120409073868947) (lf 981870486714155036) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 9371927879724791709760) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 7674584207470803320854) (lf 135805189808295) (lf 135805189808295)) (lf 3539313))) (node (node (node (lf 1409359877) (lf 126450682658827) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 1026940568519524392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12248998395249496195084) (lf 134702523777060) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023607) (lf 882806693175001126) (lf 2023607) (lf 2023607))) (node (node (lf 385055) (lf 1117012563684425818) (lf 385055) (lf 385055)) (node (lf 12886352046) (lf 1008906378532012084) (lf 12886352046) (lf 12886352046)) (node (lf 14967005383) (lf 828755799051681800) (lf 14967005383) (lf 14967005383)) (lf 3260687)) (node (node (lf 117108525670533) (lf 9371900836136794882072) (lf 117108525670533) (lf 117108525670533)) (node (lf 105016045559979) (lf 1026920777310109750) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589668560) (lf 675621310113693716) (lf 140752589668560) (lf 140752589668560)) (lf 3440961)) (node (node (lf 103364630364308) (lf 105557411594280) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620096901296) (lf 981901273039798348) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040878283) (lf 7674737329858134196246) (lf 16040878283) (lf 16040878283)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 100064886882358) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 139646432870444) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 630578716770140168) (lf 13893198023) (lf 13893198023)) (node (lf 140753864851644) (lf 891813893100847152) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1695903) (lf 7822122132363240767512) (lf 1695903) (lf 1695903)) (node (lf 169328347856932) (lf 119852807815220) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950489) (lf 8191237149027105013768) (lf 16711950489) (lf 16711950489)) (lf 3277083)) (node (node (lf 100615985488019) (lf 1116978477548240924) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 981886979388538938) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 828752501322055700) (lf 195719848542244) (lf 195719848542244)) (lf 3195211)) (node (node (lf 12819095707) (lf 123151745187880) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1117019159478976588) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 7674701303260138422298) (lf 17114718439) (lf 17114718439)) (lf 954846692946640920))) (node (node (node (lf 79791760605864921497911300) (lf 981890281211904064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 954868679756480556) (lf 1433647) (lf 1433647)) (node (lf 14027440272) (lf 1044916486537379848) (lf 14027440272) (lf 14027440272)) (node (lf 17249067257) (lf 127556503666756) (lf 17249067257) (lf 17249067257))) (node (node (lf 14026940557) (lf 954846689523761176) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 1035944469373550644) (lf 105015777091735) (lf 105015777091735)) (node (lf 794709) (lf 6493920523659648335884) (lf 794709) (lf 794709)) (lf 3326247)) (node (node (lf 101715094446217) (lf 1026906483658752028) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 9150593969139103825978) (lf 106115691372703) (lf 106115691372703)) (node (lf 65427854647335) (lf 7305793440084505690132) (lf 65427854647335) (lf 65427854647335)) (lf 3490145)) (node (node (lf 2617548835) (lf 954865381221548072) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 8486511200076538052698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 679987) (lf 114361557975072) (lf 679987) (lf 679987)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 286725) (lf 102258474024971) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 105558217064488) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 9371981937213971415130) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007219) (lf 891820483057057824) (lf 2007219) (lf 2007219))) (node (node (lf 83572078723204) (lf 119856096297032) (lf 83572078723204) (lf 83572078723204)) (node (lf 3154468903) (lf 5100863532) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 6493929528659879837704) (lf 5704933395) (lf 5704933395)) (node (lf 17248821441) (lf 1071965575314260038) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 83567984410648) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1026943867054456884) (lf 105015642841239) (lf 105015642841239)) (node (lf 630813) (lf 7453151215494289850380) (lf 630813) (lf 630813)) (lf 3195179)) (node (node (lf 1269787) (lf 819740899189112860) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 1144019866924679232) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726957799) (lf 8191246162823429537812) (lf 135805726957799) (lf 135805726957799)) (lf 3457381))) (node (node (node (lf 1335431) (lf 102263909990444) (lf 1335431) (lf 1335431)) (node (lf 11074289796) (lf 123151745384488) (lf 11074289796) (lf 11074289796)) (node (lf 12175256455500754599946) (lf 1103489670777962516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800631) (lf 127555698196516) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 1008922873824018516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1144030862041055276) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 999873890375434248) (lf 14295802005) (lf 14295802005)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 83567984574488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 828752500785184780) (lf 14967070879) (lf 14967070879)) (lf 3522871)) (node (node (lf 1286173) (lf 8265096193911231774748) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 136347495530568) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 7305703369191469744150) (lf 136904835916005) (lf 136904835916005)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 116553870114827) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1117018059967332392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 134705745100848) (lf 7449747535) (lf 7449747535)) (node (lf 3080313) (lf 127555698212902) (lf 3080313) (lf 3080313))) (node (node (lf 1187975) (lf 1117015860944044043) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 954865381221548084) (lf 3691421747) (lf 3691421747)) (node (lf 16577716375) (lf 7674638242969750470664) (lf 16577716375) (lf 16577716375)) (lf 3227925)) (node (node (lf 954848892909928580) (lf 8486529178191163850776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 8412670160794827784246) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 1044917586854330388) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 2214846491) (lf 123151745122344) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 1008926169741606988) (lf 5570617411) (lf 5570617411)) (node (lf 130857723248810) (lf 891797393312579610) (lf 130857723248810) (lf 130857723248810)) (lf 9060319243))) (node (node (node (lf 319495) (lf 1026920777309929483) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 981884780365135916) (lf 12550758563) (lf 12550758563)) (node (lf 16040845519) (lf 5534689829625983565832) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 7305793455477668479024) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731789) (lf 83565836828696) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 139646433034292) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066907) (lf 8781541966586139164680) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 18143619768341) (lf 954848888547016732) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 981886979388571706) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 7305658332095684329492) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 53328528793625) (lf 837769590141796392) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042086981) (lf 9150566961834990714964) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203773452495) (lf 101166210138144) (lf 140203773452495) (lf 140203773452495)) (lf 1116976279532273688)))) (node (node (node (node (lf 548875) (lf 4832165899) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1026926274868150312) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 9150621011627589025888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859795) (lf 127557308121120) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 126450682888203) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 139646433034284) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 7674521149379438624776) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 127558248497246) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 1116976278525083672) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1035953265466703924) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424664121374) (lf 8781316788803793485836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440941)) (node (node (lf 85232590957989897410068490) (lf 837755297698627612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7084410014100092207262) (lf 1116998268757835840) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805324288167) (lf 6051225692985136201750) (lf 135805324288167) (lf 135805324288167)) (lf 3309935))) (node (node (node (lf 1597579) (lf 116553870049291) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 139646433067048) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 1103503964429336596) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040055) (lf 1044949473765752868) (lf 2040055) (lf 2040055))) (node (node (lf 85771370446980) (lf 1117009263874179083) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362477615) (lf 1144037459110920236) (lf 4362477615) (lf 4362477615)) (node (lf 1728663) (lf 7674584199774221926408) (lf 1728663) (lf 1728663)) (lf 3195149)) (node (node (lf 46732801155093) (lf 1116976278525247512) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261784) (lf 981884780365283382) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510338081) (lf 7674593209172499939340) (lf 6510338081) (lf 6510338081)) (lf 3473723)) (node (node (lf 18143888187405) (lf 8265123215508996046876) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 1144030862041055304) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093924) (lf 891813891356016662) (lf 136355080093924) (lf 136355080093924)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 123154362794036) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 4832264236) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 134705745215550) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 7674737338654227218470) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302667) (lf 1117019160485757030) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 954868679756480564) (lf 3959873587) (lf 3959873587)) (node (lf 2040021) (lf 891813890416492552) (lf 2040021) (lf 2040021)) (lf 3277079)) (node (node (lf 30238650343447) (lf 85765396955164) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844155546) (lf 9371927874227233570870) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892579) (lf 747678904554356756) (lf 1892579) (lf 1892579)) (lf 3227975)) (node (node (lf 2080595991) (lf 100059182432296) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1144034160575987788) (lf 14161584323) (lf 14161584323)) (node (lf 1941733) (lf 828752501724708890) (lf 1941733) (lf 1941733)) (lf 702645114081869848))) (node (node (node (lf 1368199) (lf 954865381221548043) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 102259413696556) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 6493920521460625080328) (lf 6510223437) (lf 6510223437)) (node (lf 140204310388927) (lf 882809992917844030) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288473609) (lf 954846689523728408) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 125351037075508) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 8781587002582412951560) (lf 122060489244826) (lf 122060489244826)) (lf 3195173)) (node (node (lf 1261025489527668744) (lf 1144000075715149852) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 96114251527134608856825886) (lf 8265096210403906191418) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 130307497435301) (lf 7305703368091958116372) (lf 130307497435301) (lf 130307497435301)) (lf 3391829)) (node (node (lf 53330676293657) (lf 981884780365135912) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943860034904068) (lf 9371954912317672259668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 24696963152) (lf 891806189405683744) (lf 24696963152) (lf 24696963152)) (lf 819740903416971292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 116553870278696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 134702523547656) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040053) (lf 7674593222366639472676) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 119856096297036) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 125351037075500) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7674539163777948139528) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 1044949475913236548) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 7822239225953552613400) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 837769591081353270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 6272586616372495335436) (lf 123710025195727) (lf 123710025195727)) (lf 3309873)) (node (node (lf 120407060603027) (lf 981870486714122268) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588483047582) (lf 9150539929242110165056) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805726941383) (lf 127553415413782) (lf 135805726941383) (lf 135805726941383)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 119856096297004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 1117009263874179112) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436448837) (lf 134705744887830) (lf 5436448837) (lf 5436448837)) (node (lf 17114783927) (lf 7674638259462424887334) (lf 17114783927) (lf 17114783927))) (node (node (lf 253963) (lf 1026940568519524363) (lf 253963) (lf 253963)) (node (lf 4362477609) (lf 100060390408244) (lf 4362477609) (lf 4362477609)) (node (lf 2023623) (lf 7305658325498614562824) (lf 2023623) (lf 2023623)) (lf 3162383)) (node (node (lf 117108525670547) (lf 8043735262827291246616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629402) (lf 954863182198439990) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 86322065875085) (lf 3490021416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 1117015860944044104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960203) (lf 1071957876451164182) (lf 16040960203) (lf 16040960203)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 136348770959412) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732508196) (lf 123151745187884) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027448519) (lf 134705745477726) (lf 14027448519) (lf 14027448519)) (node (lf 2007277) (lf 127555698245674) (lf 2007277) (lf 2007277))) (node (node (lf 1433735) (lf 702645107706527768) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 1116998268757737524) (lf 12550824099) (lf 12550824099)) (node (lf 2039961) (lf 1071957875511640072) (lf 2039961) (lf 2039961)) (lf 3162395)) (node (node (lf 10256632915856606773254) (lf 954848888546983964) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 9371972910223507357750) (lf 12685107357) (lf 12685107357)) (node (lf 1859747) (lf 891794094777696276) (lf 1859747) (lf 1859747)) (lf 3457353)) (node (node (lf 6375596055) (lf 5100699688) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1035953265466703948) (lf 14161633475) (lf 14161633475)) (node (lf 8523735119) (lf 882806692369694746) (lf 8523735119) (lf 8523735119)) (lf 837753102634795032))) (node (node (node (lf 40134926082057) (lf 1035930175722176523) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351106279510458380) (lf 1008908577555300396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 7305577260705321746440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153061708849987774) (lf 909834889216999492) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 5436219409) (lf 83566373732376) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 981901273039798324) (lf 101717107957927) (lf 101717107957927)) (node (lf 745557) (lf 6051198665889813790732) (lf 745557) (lf 745557)) (lf 3227943)) (node (node (lf 101715094462601) (lf 954848888547082268) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405471) (lf 9371927876426256826426) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 936849887495585812) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 87046201075363972919787536) (lf 1144014369366392872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 116561454579844) (lf 9371981933915436531796) (lf 116561454579844) (lf 116561454579844)) (node (lf 974947) (lf 104465953177632) (lf 974947) (lf 974947)) (lf 954848892238331932)))) (node (node (node (node (lf 1335429) (lf 3490021387) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 136347495497768) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477224663142154308) (lf 134705744805900) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8523817079) (lf 7674638258362913259556) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 136347495530507) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1008922871206674476) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 101164196823048) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3383707)) (node (node (lf 12013723795) (lf 8264979098121896673304) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 864791188845625398) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114603743) (lf 855760899175350284) (lf 17114603743) (lf 17114603743)) (lf 3473717)) (node (node (lf 6862900449933387776138) (lf 1008892084881031196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 9150593972437638709312) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394310) (lf 1044925283570057238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 136348770959404) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1144034160575987752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 134705745002532) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 1144034161448697946) (lf 647199) (lf 647199)) (node (lf 11879694480) (lf 1026920777309929524) (lf 11879694480) (lf 11879694480)) (node (lf 14967005335) (lf 7231889363602151653384) (lf 14967005335) (lf 14967005335)) (lf 3293455)) (node (node (lf 702645114753925252) (lf 8265123213309972791320) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105016045559963) (lf 1116992771199696950) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 6493929535256949604372) (lf 1859683) (lf 1859683)) (lf 3473729)) (node (node (lf 103364630364300) (lf 4832198696) (lf 103364630364300) (lf 103364630364300)) (node (lf 1597507) (lf 1008922871206674508) (lf 1597507) (lf 1597507)) (node (lf 16040878251) (lf 1044943975268007958) (lf 16040878251) (lf 16040878251)) (lf 83571943604235))) (node (node (node (lf 13221798021) (lf 954863185889493046) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 837769590141796396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 828739306377019400) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 936849889374634032) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 8043483061248158040088) (lf 1695919) (lf 1695919)) (node (lf 169328347856916) (lf 123151745351732) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475966616) (lf 1044942874816839688) (lf 136354475966616) (lf 136354475966616)) (lf 3293467)) (node (node (lf 12282159251) (lf 85765396987932) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1008908577555415098) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 7305649324896429572116) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244363)) (node (node (lf 14966579355) (lf 125351036878888) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 1144050653250650188) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911055) (lf 747687700647411744) (lf 16040911055) (lf 16040911055)) (lf 954846693215076376))) (node (node (node (lf 79791760605869320014209030) (lf 1035933474257109003) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 981890277923356716) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751184) (lf 8781316786604770230280) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249067233) (lf 1071964475802632260) (lf 17249067233) (lf 17249067233))) (node (node (lf 11879456905) (lf 1026904284635430936) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 1117009263874179124) (lf 135802505339063) (lf 135802505339063)) (node (lf 794701) (lf 828743704692031500) (lf 794701) (lf 794701)) (lf 3408169)) (node (node (lf 10268876937) (lf 1035913683047710748) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117047) (lf 8486529196882861523002) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219110) (lf 7674728321559367811092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)) (node (node (lf 2885984291) (lf 1008908577555300392) (lf 2885984291) (lf 2885984291)) (node (lf 125358554259588) (lf 9150593986731289870426) (lf 125358554259588) (lf 125358554259588)) (node (lf 1666396739890462770) (lf 122058139484192) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p28568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ade04d8eb6882b01c420a416380da058a044c06b011115c630c85708aeb18642ba44a98c3612a2327c6170c9d3aa604c8ea8834302640d0419f8132067a7f8c1011e713a8e0378ea29fdf19fc32e4fed854a3d827f5c555006d3fa638f87118f361c427a4c0ef1e9102ae04b80aa9fcf0a0c079839d05713f962958735892213ca37bc7770e690eee37b87a10e610ece1dd865507651d8639b87609db7014476d4083809e020a36bc7b10dad3f8e04780e904e201140514fe18212059c0a84fdf8132077c7eb4fdd84423ad235ec295057d030e06186bd0f1a1dd428647078e0e098a7edc6bd01853f66081845701c13f5e0818fd588b203820b8c697014d020e0b88082811705e40454fd385320b027e8c39d03e13f3e07e81c29f9b024c3494fcb8e961a827e4c063012a1a547d64fc78f3a1d0c3a083a29f8b1b643a64fc3821e073c3494fc1878a109a799cf3301853efe081874e9f431d343aec7b30eb91d3e04d829301c11aee2bd8fa08d6f030c35b86bb0f621e84350874f00f600242034fbd80de0a540704fbb883a11da7d9c1d101223eca7dcc0cd1f6f037c15f4fb585d61bea7d9c10f1f630bac3494fad8882018c1e28fac9f5f018c7d6c41b08113ea67d480c29f57018c20d840c9f531aec352807c8d831b040614fa78cc2144a0a9c06302d6054a7d2c0c901b60afa7d1c6a50ed13e8634a840c9eff05ac7bf4f9f8d6e030a118c23104753e760318251007e01e238ac6a50e293cee0b580ed04a60a0437d4f1387360b0237dc0631e761ddc37d82390022001c7894f3b80c61aa43688f3a9e673ccc11e4f9b80c605ac0aa47338f1a1cca78cc0c31e3207da7ccc0c901b60b027cbc6cd0db53c7600b80c31e3a1a3a385c7770e151d1e3d087468eab1cdc3aa4f9587520b0234bc69701853e4e02b8f91840e089a35cc6b901853c7e19980c31e3e062a795c2051e553e3e02d8f5c9f1b1a94358425f8666097a783c06f1e0d3e2e049825e9f133bd47c3c2570e061eaa38dc7b50e353e1615883a29f070d841cf4f8187461d0432387430f5d1cae3da872a9eff018c07681c903e205447bec6cd0dcd3dee326832e9ef31db439b86b49eef0a541604f758f4e1cf27b9c29504893dc638f87038f361c0a783c2951e0d3d36164821d1e993dbe2e885a09edb0adc1cf47a78f521e9a35fc6bf01853dae7a582de8e4b1c943da872b066d1dbe3da876e9ed30b2416f4f6785920cda7b2c2c905b93d8e0ee83989df70b3c1b483368f6f1ee43db8efa9ec3116c0704f5f88ce14aa7aec205044d3d6e03681e105fa058a383c0c31e3a1c1a382c7b10e093d6602880869eaf08042bd823e9eab1e8437b4f538dce1a963d086a49e93019c1298f489ea301940a94f4f82d607c2349c0650d253d3616e8eef066d1ca63dc87289e973be43214f49807a01e238dc71b05b91abe3d986ae9e831ecc3834f339e661bda797c0671e811bce0e381ab0186029434bc6b70f621ab234ac75501861a5c360468d8de61bec34686950d421d4c7974f478d76030a797cf2f00f93d163d0874e9e871bec3bb87529e83080411d4f3f878a103a79ec10f1e613cee03c800502a13ce602880849e6f027422a80e09e6b3cd40614f319e62030a366c7a10d993cd63668f338f421aea798c6bd1daa0542349c0c30d761a4c36681568e2f1a5438b4f2f80121022364c7b10d913c5e0328f169e5b019401f80ed02d63c2e03c80c31e161a82795c2a100de0bec12246dd8f1a1b72787cf0f0de53ca60e781509e4f1ec43794f2580d6020a36cc7b30db11d2e3d8874a9e47030c35d86930e9e101a790c0c31e3f1b6478ec7b30d713c6e37181f29e333c2c37141a38132068a78bc10f1e2b030c35d86930d9a054a367c6cf0f1a1be2789c15100f23c463648f0f8f621a82362c7b30d893c3634a86fa84631bec06186950d7d08a6114801f0461069604c811d03493c2e3d886b69e1301bc1508f07840a09123ccc4a702891a6e34d87989e0b008401a82269e07014c75e4ead81fe0afa393c09903490e4e30f8eac87230e4c06d83908d3b1a743934eef9dde1ca2780c20f0422185277fcef10d3f1a7c3db4efd82b60c5a77dc61f0ccd3ba677487289df31e9477bc7b50e351a663d386990e7a0e7a34fc69f0f46191277ac61f0c893bce76680369de3189c333473987420bcc39c87238f721c8a38ec71d07421a6439e4eef8f721c62776c2c705bd3bae31586749dd31ee43d14ee78f521c723c9c29d04d1120e3db87b90f2511e623c80cd09053b96313836705e13b8e00e803307ed3b86104820706a13b7e10382689dbb131425e81269db701ac07f8082810f01ac0434ec587a63b1276cc0710c72105276bc7511dab1e343674ed3882a3b462c1858d0c293b3e06980d9006d3b36104820b0c293b2e23380e08ee31ec43b84ec988b21202042c06b01093b1e23b874b0f621d92762c09d08ba10b2761c6870cb93aee04e83cd1d753b0622b8ebf80e20f2c20a4ebd80d604040424ebb88aa10b275cc3590cb93ade10682689d6b190c2ae8eb38f4a1e0e3da87829d63184c30581db03ba0c52757c61f0b4a1744756c6430cca1e8c755c7b90f6d3aa609281a0891f188c322448d891a123c01b4ea7856a17d2752c2cf06be0cd2751c20d05360932750c2b504e53a7e236847317a5) (q (ReplayFast.packedGroup 6 0x3bfe1a3879291a313341fb42c381f602b215ec2c301960af2461cee70e7922b61ba82d1069522761b48efe911f15042ae487f8d0a19720a4c117033d050e0a4801d0285215614e839686770cec4688855118613f426788ac90ab0cec46884d910a911fe07e847e87ff0f4c20a43f587ea00841ff47fd8d3617d23b1c059087b0f341fb433b86761ff444e887f0ec60254047848909520f7421e846d111d42b624584a886730d8419c50998332070245dc63d099521de31e831490d30b1c1b382f2879f183c2b9857100be0f3c1fb47fd8ffa2156456850311390cee3d2833a8ffb21543fe85071139215643488bb091604a442a889d09fe230c84c8877033214542775099a1321cb63968ee71ed142ae31e815b062942a628484eea13b15242e250998122024c84e48d3833213ba19dc33b1dea234a19dc33b0cfe426446150a7827a12a2852c54d0a9600da851c5f90c8942860cc8f75892213ba43fc503115920f630584ec8e5f3dd41d0433ba132230c28f8091012621a445d889d0a06141c45687fd091613bc0cc887706764264461851f10d222ec44e8503115a186c24584ed0a0e1ff4396872f0f4e1c4441e887f0cba16dc339487f8c3a18ac32188d0907b023c049835910fe20f484fc2b504ed21a627c889c86770ce419d835d059e19dc31b8868a13b215484dc2c90675426627f889c9ec70a741a38f62a12f019c3a98f451e1a3d1c006823aa12b0254226877ea127007411346e583e21b94051509180b202aa847c6af0e9942362048fcb00f9422e032879b1dae055a844c04300ca039c8428791210f1b243565085835e028a1b6c283073a0db2841c54f0b894206141839d0d7e1bdc1b6507f80821064204907d9f9601ea83dc04d015541e624884eca0ef076c08e819ea0eb139c7545017819a153c80b5073852e0afa838c053010905ce0b98162a0df07541758150a07b124428a84ec9fd703ac0238439014d165e2e7903c8347067c0d1812509d9155e2ab8fea8b27164c2cb8614a0db1d542034f1f81260a2478f470781260a241998706a0d70a5c1d49064a0d30f441fb506788ae1052787c1fd1f3a3c3c11c506582060b02831c4450efd418603681e101c10ebe1d7865ca0bf18d433f851f0ced417601d841d087201ec7c6cf8d0149416e2f18672a02703fc8094f1b8d923c6a82cc5490ae1404e0279012a0a30e541cb835720a1415e14c82bea0ab0a2c7a350538d0219d21d6c3ad0cb941461688350a09f0ea4826c2970581412e14b81e51fad41260f28eca8de307fc13086f10449411e2f590458a9e172a821c3c1080d3fb60f0806d1fd941060f980a50dcb1abc372503588ce40d281fc30f060e1852765c2a51d9540f62a485caa0771b1c35850398a9e168a81bc6c502693d4e7a981f2a06b19c480b50338aca1852818c4ff03e540be1648334a05b3f2403c502b88720292814c2dd1dee1cec1cf502788ae11ea812cf7d03e1408e2bb85b0a0430eac32e501f8ce217aa7e4cfc90d4140761e583f6a0371dfc36086a10eaa01f400484069efb3df47a850198efe3c6a80bc2a50bd5405629b84809dc33b84113501382fa3c92803d007071d40460138226a01f0cc41c7500d9d9a08ba805c0511e4940261c8838f0c6a401e1528672a00b0f0420450038c6a19ca800c1e11fff04540b14ffd839e043c7a84ffb9eaa1da27fcc671054a0e5a7fbc031045d3f862b683fa9fb30cc41cd838e9f931b240a94fc181fa02b27ddc3cb07f53ece3668f5087a30f441e786149f5f015c0564f2980f23c4479447098cfe18d428f86728de31bc43844fa7809e3c927cfc6f91daa055a7abc16b1e513cfe32685b09e7718f418d43198c7a0c4a188c3110c1a0c62799c10f02ad05c604781708463019c1184f2d80ce3cca379c0e70de53b4e0388ed28f7311247e4468d80d21a323dac1c91e59097e049825e8f6703c47dd47b1812a3f023d4c4531f4d1e861468fb28f3f01a47ab479b88963cfa3c8c1c91fc11e3e0388fd882a707240a9478d83923cea3c5c4431f5d1e2602d822680fb018c03e407980c601e203dc06300f501fe031807e831702440c5423980ce08e2053c08f014d09860498260831b02440c6418f8122063a205c0690815102603484088147023c0514425812a1092203c069080d103e034840e881b01a4206423f80ce08fa11dc067047508f6033823c82af01940ab415580ca05520a8c06502a1108e04a8422814b023c05240a9811e02a2131c09304c5109e04a8426810701b404147018f521c0236ac7a90da91e163d487848ec71ed43b1470d8f6a1c3200bc7a1002d1bc63d086f08d8f1e84363477f8f623e7a345c7b10d151d6e3d8878a8e871ec43ad47418e861d02390c7430e411df63bf877c8eb31dfc3ac47578f361d5a3c3c79b0f0d17fe3dc85fe8ef31ee43c447378e6e1e423bbc7370ef11db639b876c8e931cdc3a447758eee1e3a3a2c78d0ee91ba63c686e88d1f1ecc34746ef8f661d12348c7b30ddd17fe3cf85fe802f1a4400b468f8d1e005a345c68b002d3fd619981d105120db2794c10f00ca3ca27f9c0f9009a3c927b9c06f1ee51e4e04d87929dbf026c76f442d813a10b2057c097015d02b604b80ac8ae718642b9424580de0912126c06f049909260378248848f01bc123424b80de092a134c09b04d1) (ReplayFast.packedGroup 6 0x356a767c0d7018e0b02743c3550771395e037806d07120b4418d4e2380e201b40358daf199e37d60b58dfa9bdb32b41278cc09bbb094c1288e1a9ba708c46e6c015081d372e12987d09b9301b40358db119a205ac6fe4dc589fa1f726c7c07100de35562a385a29aa301c40358ccf04a2388a6a7c07100d6333c1298e5c9a7b0064013822c9a77036406384809a4f1a9c3a8841b080e002403d436d83960db2692cf1102a9347e14082308d1b1a3411d4d1b83fa3466147823a9a2f014c0434d159d9e10524bec465082923862c890e691ab37d41298dec919b0f3421648bd8c6e19d245cc28501d23d1a273c4e70e4d22d6780824491630d5c32e48ad89c6063a454c1cf1e650f6624983d90c29229606380c5079a017401b48a189d23b1244bc287047d05260db814886df197c3388cd9073a0dba44ac1d502ad21e607c808490e70fcc02d857490e31cbc323486586aa22b2430c86110ca238409789a890cb04ac098893890c324344be812d15f5217e0378247005a03822adc7a50f06156a42ec3550cb92166319867290af1884320484b8912212631e86149083013c04342e18bf60b82413c63706fe209a418c49109da0ffc2654823837e06f402a80ac9013016405747ff813a026c82247fb854e17c23fcce7f19ae106474347f7996638f420c8e3e8f0b1e143cb47f18d0a193a3e9c12905c11cd639a886b0fe213ec2828871064621ca3e7ce571a7209b473147358e6a134c39a886b0fa61f3c0a5883f0ffe027404b809b0132228405085970fee1fec45e47f7919a228406880cf012e00bc00d83230fda22c41fe839911aa0f9c1b48d3a8e6b1f3c39a87f90fed1fee0c48d1a8ff3232419184f511791fde3e78735119213f445847f386ba19d239ac4cf0e6a1fcc45484f711691fce26788088fdf087c2b047d39092052c3e9886b0fde06243f988228fa702743e947f3812e026468d80a110b91f3e43587f30fee13ec3e787f30646133445a47f786461fec3fc47f390d61fcc3fb850711291fde43585050fe71fdc28187f28fd73d2c7b447cf8a021f3c40483230fd613d43fc47eb8646025c04c8359038204a427a884b0fd6123a404c4fd09ea1cd445247eb8f4a3bdc7b4414b829621ac3f58505101220c241bc35d20bd202619184fb106d1f7e2ae81bb8f0e1c7a0a5c14b03761f7c42c88090c46210410e82c71e960b72424c8650f9f13f43e7885e902f0da41c947df90d6205c06880c51a920afc39a809d0136165c3ef87f30312225a3efc4f90fbe22e240cc7a51dee3d9240bc01b005a20646938817044e345240cc0d1018a025c04d80991a2e35246e58271057e374a40bc097013209bc1358d188ff713e43f947ed813a026428c84f08fbf025c27c87f910320284159821f1a49052e435814a8f9f0c8c27a88608297133c0a54323813a026468f414b86461f3c0a587ef0a0a217a3e9d03d10c11f3e3e787ed0fa604c43ef47ed825a04ac42447cf8f9e1fb409787f6829702740a5850509ee13f43fc903d0ff5052e0158323003604fc068802d048a052c3fb881706461f7c062801b1e4a215c0f584d31151215e6a78c6b1a7a0bac1298d55075235420ddc8790296215c43587ff031206ea68ac0970136026468a8dcb04da373268fc48b09e521ae1ac90f290af21ac41f881d1e9a215a435c83f10d6034401680991a92091440e8d1f043a215a6a4c01b005a089a68fcdc905d6363a45fc03b00f1209e34086768e73160430a41bb8e6a22f20a5c0cf0056058c0a587350e7206ec27d8826910f1a6c2f7482789ae1ffa39cc4d711791c962a386148297209c067802b02c6052c0bd817509a206ec6a48dc4829700ac0678163097605d426a84b50e6a06ec413814b01a603440628097013221843fc8725116a221c45f868121ee0e64240873908e6377245fc2cf10fa0d741b48677117d21f631190f88e7343d46aa81ad1a3d1c9641381bb0ff2218431182cf029603440678097071e21f41af873905e643d43924dc589ee1fda6a4c189012e02646e28d1b035e352287cc2f30c8a1a743d750f786be43da39ac09d01321cd287bc87d06d21a0445f41bb8056033c0dd81628e73188c167835f0e7143ce04b8099037d209e01580cf02c6209c3f881bb812e02640ba81ba9b9f411c2e44d2781a2031415f4827a1e6349c4208809003600b44138227043a3782693c809012e006c01680991082209c113821d1a4e06ac6e750f5835206ac68050f38056033c0bd8162a1e30a6c1068246a1df3c440a850ed852a439a875ca3514460f8c50b50e98426085430a501f88ce407a873c205048d439622483c5081e3e8421350e389120fda345c06703fa1a2a870c44d078a15ec20750df8af6103286ec09508961dfa86dc055058543660ee90d7868e067a312c6250cc9435614982bea1a7115c23e50d185263b7a867cd39008635e23dbc7b70f453ace2b08eb30c8543362f890cb8d361eaa83ed07d080d432621685cca18f00ec21880a4a18b138c21150c380b60512359c6dd0d660292860c09b053a038285fc109021e33ca78ac0651e2942f613682011f1542ee02f856d0459062e0e78fb30db6062a85cc05f006d42de33f8672a16b147c1c8426184fe07fc1358260a167091c858c01f01090ffe22e83fe9e6b072479a8154a15f07741a3829d071d))) (q (q (ReplayFast.packedGroup 6 0x1b46338c1518e212ac25982ef0a3e145426685370a7231ac63c81c901ea31d47a584430ef615a46b1865d18d2024408787a10d2631cc1728d4e85df01ac4628d3b18f23d2c22187c11026408c3e482ef1181204e03580f518d51f06036806b18ce072463542ef80d631c43bd806f18da01b46338c1500c20ba41778c7f058a1ce23bdc06b00de31b406b80c7051a0a046398f9518dd0bbe7a38f45081e004c1e483c70d260bbc3bd42e98af60a3c7a38f45081e004c1e483c70d260bbc174877b8c8217fc3d1404b80d614b42398813009634ec63c47598ea23d1476a8f4700163d42025c52d102611cc06c80c700e201ac025848119c5012e025881308e61b5606c80c700d6009c2408789195d05be889865c8097204c239814f009601ac29a877b0f4e1b540b7857d0302327a2bec6470fcd012e40980d9018e120402545798a8e15ca1b7c06f00d632cc6f68cb4822743e465d40bb8c8e10843ac87ac809701ac2398ceb19a2053c6f6818119b60f04025811301760444663414d8b6616c42a385748223035c06382be817701b40358c8f039201bc65c81fd049e03cc05d8110822701ac04780910f7e319464b81eb036e1f02088c28100c21ae435f8d1f0d1e3c342be85790222044c11c85ff029a1e8c32087e6817701bc0358cb9050201b464781c901b20354030802501761144202844919de08ec67486f50df21a3c399810f192e13a4295872706620dba409c473029e01bc0368c4b102637b40c08e291c1610648878d3b1c9a38ac6dd46f381221bca887c14f1bda036406384811c11382e0c080d9018e01c488784811c15444e09f911186b20cba887c0d9018e01c4037806d0902393c6de8e2b84a205ac3e84e29902611cc0138e2908321e2406c80c700e212047154e299026053c6258ded08e603640638e29221e204a714c4811c51443e0138788a21b0a347da510b829e03640638ded221a1064885510d81b2031c03884811d31442e2408e96902711cc06c80c7102612046c550fb9dee0b8a409c47301b2031c038881309023612409c473083234ec6bf8813029e16ca409c06f1ad215b46b0825109fe204a613c0290032186c30c83fb184d312e23980d9018e312c2408d769c47053c03884df094e34ec7f04c4b829e01b462581651c46106426f84a721ef36b40b58df8989711cc0a780d9018e01c462584df094e423e2408fe0a07739f420c8e849fc33a04738c4191cf1312e239806f00da00a40128019004e134469e84191a76312c7458e431b6237f473c8e8d096612ac07681c907f6371c2b18e250c2a3e7435086c902a6055408782e505d6376c16d83451ce1371e01480191fc134f606c80c700e212047404d1d8ada34f2317c1af0c5d06b668e8dc7035a348268ec1af035234727a6c6c902a13c5e038806d1b2605a46ab4dff84a21f426fbc2eb051a3cd234ac695081d37b60c084a709bd37161ab839488470f142114d91839e3c5a6b1c0d5004a068445887269a9f035c06a83a5072d0ca61ac813b06511e6638d87a48e3b134419746bb84461582317c0a5207604d20a7cf4d0c5e3714326814f0d76133c06b80c700e201bc38e8e3f20fe0b046a7471d81ae031c037806b0052006420d8417196633341fd907f0ada0b046f646bb8c9a01ac012801909ae1f8c4318e230836105c3cc8ccc8c932054667414f9ac63714324864d0c5e01bc036816510c604a40a78311062e0d74168886d10f643d4422871d1ed1053e06a862f02ca37143268f4d00e201bc036806b00c21f1487a885b1bf6379c64f8d911bfe110c17580f1029e37dc7fc8e03051e1aea6e2c62f1e9a43ec2678dc49e9701ac63e4dc582ca01ac0128019028a3d2c6e28d6b1e3a059c63e4f4b804a059400c814521ea220c7a58844a11b0054003908c9e9704bc6ad4f1d80da01ac6484dc580e201b420d8dbf02d638326b5c06b1951358e26b87d89aa70d5c87b462f89ae3714012801902ca18bc32684cf028a218a63ac07118ea106c20e8d7c98eb01c40358c77082e31d2431c06d00d6354a0a6c14f029a3c7240ac41b083a39d2400c6a10e96101a3f8d08f014915a601480190ad20fea317c62f0c9718c418f87f08c5f05943428f4d00d6009400c8d630c5e35ac20d864b1002133c0a28f4b1029192e0368d6b083601ac648841719be192c014801910c6363c1fd84a718fa3cce0b38ca890c701ac6b5806f0836218c65d4d6b80e201ac672816500e201b403b8f331b7d18be317864e9ac7216c0b2806f004a006431784cf110621140a2812f1ad621144068019004e08d44468d8f111608b41108d62a0ff11cc4065029858e40a271ac2b70745218e23988629c2b0f0483f4cb780e201bc0358cb71c2a095471a4e3780de01ac65c8e1704aa38da884c88f03760b72883c35d0635218e431823511814416400812f1029440e37783e89aa735046a98c7100da01ac880c1671911354e0368d4100d6327a6a0cd5302d605b46a04d539aa605a46c84f4d9e9a43ea7cfcf9f047d43f6012801902893d3687e864d1a763d34707806d02d6370287fc16b1bfd43f606c80c70902372287dc4d71b8b1f8c2678dc4a1f3093c66450f7833206f287ac8890fb207bc43d504582123c5281ec16b02da35127a6c06b19d93d2e0978c7c9e671f443268025003205ac0b484cf028a) (ReplayFast.packedGroup 6 0x1364888416f81da14ec29680d700e201b40b78c291a86197463990651ade094c63d81a7067d31ce61483af074a35bc68f8d7a867f01c40638019015634140368d4302d632fc07680d720ca0d6c6b7825318f63ed40d58d7b067e352a0b7c64d004a00640c08c7302dd35360388d571bf60dbc7064d459a7634f620f841d1026012c28480711d0236141b78e989a3f0bac3c64c7b82d63d4c03c476f8c72132a24fc41f083a204c3b7849f00e222646c2476f883e10742b480d9018e01c423e8fe0893f204c038806d030231ec6df8e0d02d6035c06380710fa2094c15f8e6c890b09c4053441f902615a402580711cea35f420f849f1c0e01c473a8e93088a35f40c0806d1b7205ac242449f80e23a4c0c0806d1b721b54298816b0fc5107e2b4881300e201b46dc8e0702d611a473a8d7d03023a5420f864d0eae1f9c243c7ab0c8d0dbe1b78f3e890b075c29684d3099a1f9c3ee86470f4a1dbc24f8487090a325e7a88c278a1a1ddc369436f80e201b431c84cb09460dba409c41b083215a406c80c700e2309c409818109aa423a613c0d9018e11f46bf48138096142464b841b083215a4038806d184e39e4326881309be128c26586391e7d309e06c80c7184d325e20d84190ad2036406380712076360c74b8181184f204c23d456981b2031c01480190ad20fdc2538c27192e106c63b8d8a992f00a400c83f7094e3d2a63bc8d108f5309e014801907ee134400c8029192e19341fb84a100961424038806d099618f419547c980da01ac0e681d719010ec63ae8424875f0ec41d74569992e012c03888990ad23614239807100d631dc6c48cbf088a01b46a1806f1ace00a400c8d5702d60fe4613856d0f92357c12887b499d31ddc2864cbf80de01c46b38281051a35bc6bd83a91d9d15a62b48c96997701c4036860f0c12132a657c5d306ce189264bc02900320fdc64b80d9018e13342404c9780e201ac1a084a718e235d420d8d76992b184c30684ca98ff03bc129828118db1dfc78a86a1000a01e2635c2010461229e0dd85608f6f0a1c79745fd84a23c3a29cc2a704a632da23ac7b71de90ca61278d1e84df00a400c861b0c320fea025c89908ea09bc03588a7009633ac6698417030217f466e404b84de012c23a88a70a7231ac20b83290302136c20b806b06823332194c06b18da0ca42fe8ccc98db01bc03585fd19690ca6035832918da337c63dc64d0b9e16ca636c4a706810ca66398c6d0cba19341948c7a98e7009400c8c7298f7035c03580250032009c87e813f094e0d5c1348cbe98db01ac2fe8cde86530ca40888c6c8653110c07b8287012601b403580250032051409f861b094e197464581b9065232541728fc298e7186c0a24c6d80d617f46614c6b88ea01ac137804b109e3342634c19905a20d32625c6371cad229e23a804b04de01ac0388ccf109f06044094475809609bc23a84cd109d226606c80c708f9213e20c841d07ba01c4427853706de3a0a427c071004a00642b18fe088eb012c137807108ea14dc427818109b60d0440a8e78909f09bc0258813899a43f23e0cdfd083637ea36ace07083638222fec4a721f915a6253836e8ac706040a24475899a0d0473d836f830243f21a0c02900320fda025c26f0096053c462834106de230431086410f4a3bdc3b78475083610643e08e2309a2229c24f85fd05be213a23ac341029e09bc06c80c700d622641b7814f0b610dbe1a0804b029e23143e4826f01b2031c038806f00da01ac03080290032204c625856907ba37b4253836f19a6322426f83fb0c72327c0b285630902169466884750ba2110c6fb8ccb072619c44654569809609bc1a0881300d61b5469d856919b51b560a7826f00e218e402583411896204c46280d9018e01bc0358417090232e432387ab0d3616cc2a3881b0b4a174436a824f0be5312e409814f01b2031c03588999132337c20b848119d922660358ded19a9204e06c80c70836204c88584811d19204e20d814f01b2031c03788131bda129c6e384811036390c1288e249027106c06c80c700e212047f087c18302312a1a0c26f06821f040a7807100d6137c0c08ccf102a34f23e0c7c10096134462547c1809601c403580d9018e1204671856988da22621a0c04b04de129c0a7807100de37b471f8e851b8e354440d42ef8f4a3bdc776426f84de0bbc038806b18ee012c625804b05de01c43e08d8504de1344038806b18ee362463a806f1ace371c4098d5e84df0bbc038806b18ee1f046c28d8901e231d46148d8700da350c0378d670096031c01480190a72355c0e4816b18d2136c6e3856907f6357c32e8559007e07f41288f9d0d461a9c34886e9044a07cc0fb81a707360d6c0558d05035609bc6a583411ad931a6035807118ee01b46a18d871aae05ac26687dd0a2a319e27b87e0984f01c40358c771b1231d40378d67005200641fb83f909b615b46ff8d5e8f8301c41778d870a6e34ea177c0d9018e0bbc20d87c11b1640546c647c185de012c3e08d3b0832106c6138d7e98971f8c03b881a984f309c68e8d60984f01bc6b4881384a2206a3e0c2ef0832106c01480190f8223446c047c1899a309c037806d0a2a14dc6a28d691afe371c2b485391ac2358c6ac8d4d01da40f4087877b9f923e72177c2ef09a6053a177c04b00d631ec035806f18da)) (q (ReplayFast.packedGroup 6 0xcfe34f8662844b08dc0258029003208940b3847311a21f8a194c043067d09be0fe8328844b043420d806b044a1f2462e4225918a00a4025810d0a7608dc1a08043021200641fc84cf0ab2023c20d826f00de01ac64d8d6b0ada213c64c8c9d03fa0a041278271044a1bb4793868b080608ea462c0290032173c1fc484f875e0cba3e5c6990c8d08de11b802900321dee26883f68d8713a40d0433d867a3b7a317c1c90c5d08de44c810d0ef601ac088884f009608dc60a86c318e603cc63981c902ca04243e5902490fb069c05546c380d61dec088810d109e319429d8c7307360e74361844310fa3362361c06b0ef60444086884f0d86012a3e3c2e5215d1b0e63987c7050203cc0e48165208a0adc3e14237821a1dec3e3806b0222213c140853b18e603cc0e48c6502ca012c0848061011e010c0d78f7d03e607c4239839b073a336c66c83c110fa1dfc11b86c307c204d243ec06b1832035c06a8451089e33bc675901f1ff2161c2c082f510c712ac30a46e5835e039c37248139dae103a3e3c06f00d630a465a477b8ef6135469d477b821a106c20c804b007a0594037881301da1dec3e38e531c9a233c03c81111a3a38da3e3c0ed0836232c3e388cf1f3a218a3e3c0c71f5d1dee1b781090f8e03b420d806f1a5e1dec69447c781da106c01e81090f8e40b40888e368f8f106c01e81090f8e233c7a488638222387a409c419083600f4084807100de1b546f58e0f0f92348c68e8de50f8f07f4128808f01ca3e7435086c91e4e1a2c7a88403017a08ea3e0c501206e1b2a317c0f31e2914ee025812910c618bc035853b19a20434221804b00da32240848129030a327c3df81c901ea11cc7d9806b00da32240e4806f1966018401286e71e8e07cc1468287034e06a46658813197914ee035806d0c5e32240378cb3021a1f1c66683c10f821b4c64f81c91a7614b429b853b19a51f06035862f009601b46448109193e07247a842378086023c08481c90ac6039c35886ad0d9a005c3bf823702a118be06c80c708fa01c431780ed0f811f260638019015918be086841b00e201bc31787c91fc2390c7468f9d1a3a38923e4c04b0c5e043420c80d7018e01bc3e38e3d1e920afc72d47c781b2031c014801918ed1a461e284248c5f2264025806d0d421b24086841b1bfa36c42b4c1c90a7304247a843df83ae3d420fcc271014506b674a841d1d310436038810d035a04446f941ad809601c4036810d1b2604240378de902521f2478b80d5004a3d2414086a10e0a1b248378e0503f2069c1ef8d21035a43640cf8def066242f21efc04b0f9204343e581f980e201b46c9810902523c5c0378de91e921a8435186c50d5e03bc01e8061026a126c1a08e0707c20f7c05285691a4237bc7c98de30f8e1a2a086c04b0f9200f4038806f00da03b40b688990c5e044429c80bd0392072c6d78da31b7a369c20e84731e92094c6dc8dbf0d421a8c353864d1e4e1b1434886e903f2318c24d81350022043411c887d118a136c3f34c6380da01c40378da3005200646e383fb1b3615640fe82b5044914e63e4804b02da01c4037806d0a72393c6de8e6b1197042446545398f92012c0b680ed007a01c4037806d083a11cc0f986e70d4a1b1c03c853918ea3d246d18e4b18c6394263ac07100da399c7368da718c7371c084849b0269233e0848fc88c5f012c0d781a700e2031c03680190c5e02ac688462f834e012c0d78071018e01bc00c862f015634b2317c04b0212069c3e481af02da01c431781111a62232e7e48f488a7314e40388cb704a23872460c1091f651f2e0d3862e8f9301c4035804b19461f243e5889919c51f2e296806b00e201b464681c90212059c7a886cd0dce031c00c80f503e6069c0d780ab18c51f26035807100da32340258ca3039204240b38f510d9a1b9c69d8ce301ea11cc0f981a7035e318c317c0c7003202aa2b1c1af0ac515a604982010d1d158e07380a4867f06bc82042e98086039c317404b81b2031c19f8481009507b626f816f891212a2025c16f0ad201c4035804b199e333420b8cd0809715a40b78c650ac60cfc025850900e201b403581810c9a137c2518c73099618e431a8c7503da339c67185311182174c46541ed8ad205bc2b18c6503021934025850900e201b419f84df0946132c31c863518ea31cc3e4806f00d6113c24f81ed082e14c465a8ce10af623020f6c06f00d6018465c8cef0af623043f288cf0f9607b41744c7581b2035c2f54c7380e201ac6508ca5082e328a632c07100d63394630ccdf082e33b2614c41719713056632841718c1213e6618417198d107e284841e867f05bc2b4807100d60cfc6678ccd082e22646684813a1b2324a29dc06b00e2333c22780d901ae1d543bb840f0a2215dc2bd865f0bd6335a19fc04b0a12107c19f449f80da01ac6458417191d0cfe2b4816f093e0cfc32e853b109e158e0358c7518f1127e03580250032186c2b18c14883f194c44c853c867f0cfc1b7c01920210cfe32d833f0c9a053219fc06b109e31f20b7c04b0a1201c4037881302de38fc6b3836f1ca105be20f80411026012c2848071093e34f46a2852d1a9a07340b78d75067e009400c814709b604fa19fc06d00e236bc0768019004e069c63d82271aa105be29d8071004a00640b78c531b1219740c090fd027e) (ReplayFast.packedGroup 6 0x26565c48507132922ee24888ba9a87086416e4d3d871218dc33b4c19983219da3ccc2c70f3134c631c86148c8b32fc3224d2f9df2191a665c2b7199534b631a8614985f0d7c6174ca18cfa3282694c029112121ee014887a9a4f0d9c6174d23806600840a24d21825e0b7a333c35d0ccd347630b86830cb9346624980369a27189c1b3866499d70e246754d118d0219ca677c6390b4933ae31b867a99cf3bbc8174ce38c661692670c1db023a068266ec7990c8d328e1bc8ca299b71e9c323459f8b4e151c316859e99b33b9c1714ccb9cbe37c42988e6091cb04c409788e4997f43ec3d24cbd806e0b6465dc4950c2932e624a8126996f230c1d14cb5804208b2651c681194521fe30b887e9867426c7778f6485df0bbc2474c2f8e5e123a612cc2f184a198461946258ba61892653c0651e6921160148844994b0f9475948838052220a651c5c10cf13286315867698af30ec62b853118a92b0e30f8623158531ee0768c7a913b189c44e4c9d83a23c7a383c1d10e0d07e607981f88653039c1944c9b81e2349a45cc08f117132660eb908a8f7303c43dc41ad88d206b2331c0970cc512160228484915b074c456484b8c36212a64bc45121bd323e075902a991b040c869418b821e062a645c04321093226075905c84bf0a2412f4c8588921ec23d4c1d90f511e7e145879e8f3701a43cd4c8380be156a23dc1df08f51b0e0ef86c28ac7010c2b14c8181fe1af263cc3671de131de0f28ff88f2301943c8481b8d02206a43cc5cf2139139e0ef84e686df16141b7433d853a0cf2026c04d10f131d60ef907498e719f47754c6785363ada632c57b0d19318e0cc84f098c30664277861306a131760488093213530a614f80e0983318341a54c15844609e2467c1990a75232e2d384b10b3d2316102824491330b44189489784421572427c3790ce9206e1bf88bc8fd3087c44747e7852a092a35bc6b70006003c83e47e58c6a414a3f1c77f001e101a3f0c6110b451f762a485cf0ae51f6e2fa90cb0c8d1f5e788807a8fab01447ae47d184d63f9a346d08d0d191f3623381e50ce214aa3e4c201112d1f062928f748f7f19fc33b47ad80b6051a3bec4f70a0a140c4ce41ad883606b2376c0ff05811b5631e84c5062d1a7e1f383e514291a2e3c285f089cf0494273466380d603e476545f382f23fca2bec0f920f5156e2b68553840e08aa29dc48b09dd14d630a83d10a3f154c01b433f8c3e0cfa250c399072e0d541a8449f8b1225f223dc45f09d214aa20fc11d1eb505ce08a82f902e5100e0f0839687f71a041db436f8c12180c3078f0106830a5412342379f2e063a112c3c108863fac35881ed9e8a101a086c0531e49036607f8088817718842a0855b0c85012e2bd8d18805301b403580bb021a08940148c8100da0364063841b08f63652014c22501760434025823702da03b420d803d00da0364063806f0052006423d81ed1b4a37041fc856d022236746d48f9d0d461abc0fc80ad1a2508de03580bb00da08940868d3b03da323c2398111190e3c74035806d00de3214014801907f215b4641824f103507e60d781f8844b226405d822500da01ac78e810d03da08dc68e8c82846f01b405d806b044a012c26a8111190e01bc642824f0fa213348824225821a02ec0f6806d009604a401480190836365481e822509b60fda112c0bb021a01b420d8225022236a2112c0bb00da043420d806f1b9636920f6c06d093e106420d8dba8177043403880bb03da106444c86d5021a07b420c841b017622640378e4d009605a446581111cd107b605d8237009614ec035822502ce0d040f683fb0a6e329c65d8d6b083e16cc1b7857487f7012c05d822502ce31ca0f6c12903da0d063268d6a844b02ec11b853b021a012c11283fb0682137a1fdc12902dd0d06035864d1a763182112c237044a134c3f34225846e02ec0258109021a13343ee8225082e110c27b852d00d61f8428a8cdd03ae325a112c2370c8e1eac3ab84cd0fba10841f087da817708dc29d804b07ba08941a0864d07f6059c3f380bb0a760d04326823700960fec0b381c9021200f420184df09363d4436586c5036204d2201c52d07f603b4025853b0682193411b8167039204247a886cd0dce07dc1cd832e87f714ec1a0864d044a0f7411b804b00e201bc01480190a3e12843f3840307f6371c2a386390b4a1f4432385d10f561d5c34d84210be6094c12a8dde880714ec1a0864d046e012c11284a10805147e29d83410c9a08941ee8237009600a400c84a10fce1f9431086410f561eb43ab877d084200f446881090fc6137c29a849b0f820f7a250c06b02d22264652434180960d0425081691ad5128625084cf094208dc3ee84d309fa1f8a250c02900320fdc11b8341044a100e025810900e201b425084cd0fc615f43d287ad0e561df429a850903ae0f7c28084f509961b2c3e687e10c7a18d436c90a10faa1fa40c68efb0fad0d061a0804b02ce08dc27f87da8683012c0b382370fc6134c0258167046e1f8c0e48109021a00a400c87e7099a0fec3ee8f510da61ddc2018341089e13dc28644038c3a18846c787e4868308dc02581670fce13343ee802900320fec3df81c9044a0f74084810d0c8a1eac3d187571d560d043f486670cc611441488f1501da10821a0c06d0c6a147c6c7883118cd)))) (q (q (q (ReplayFast.packedGroup 6 0x8f283ec41d008201ea003c6f90d4e01e4003823a993705ac64d841b1daa054c009800520f944e60488d90996f32dc7b4512f8cfe44ba89bcee3205544d636087370bb517a631985e90ce944ce02e83f68e5f1cbc321513187060e04070512f8a3214f26ffc3551bfd44b62e38c670b494406305860d024d008e1ab80990136033c068905100452e4e88584f2971744045c585031725321e0b68167190d44ae36c86a297470d640e14ba1974213f42818ba2a20f18ec2d150f9a1f200da73cc2d50e4d1a6688386989b5318f473c415b9b52056a894c4ff13ad449e28a8f749adb35b457b84f915d1440627b84f9171135066a08c9f220231c229ac4890a6939a610e8e68a24b140c4eb512384d60e7a890cb7509f22da2817c26b205d32ee31c8cbaa23f026404d8350a23b0d84734505d8caa070a5ead05d17a9442e04e910aa23707941a649fd93f6140c4fe511989fe2e2288bc31302b60cba7fcd07b1091065e0cb8ff8909312444244fe59fca13c288ac2930532171a889c29304d1423e2a48573211e15c602f8570991f011c6474eef8c220824777511183b604740b1510f83ba1c9a849c0312125442e1e68036a20b0f5c21648698542091a313c62710d139ae1b083a09cd338944618f64998f331c73484191cd543ee0c984eea1f304dc1ab90df832a06f2865c0291bba2032816c63b20f61852812d02513a537768168cad1bba384a85ec21d04ad428610e8f64a13b18f465d508f8a92172c7c88572a0f70b4c83d508d80b23f02845c2f90c29421625d9053895e1852816d053205941ee16a8036a0eb00a44064c7f80ce31fa82ec4fd09fe2f12829c255049e32ca822ccd51cc641061298e46a07b18f424a82d50c293bf631e8efca07718f43098312a06f0d8419a502d9c66377466046b780d21ada815c05d028940967b289f8a047046408d8614a03f169c31685a29033206477a5015846a3b92808c46108591c1e10087068c4b0d843124ff9893213ba5f4c35f20512f362668bcc979f2f3c5f447df84461f7a7f5c36707253f9e31c85a0914f229c16e4fe1819603241cb4f9d9f3a2a6259cc4f70a062ce27e4c4f914453f1e14b83969f870e2482f4fb584463ece66e85fb090d2e4630f8b909f5f0d9c1cf4f9787ce3e5a7cec21f14592f9e28a90a0979b2f3427b84f917852f365f3850317993e5e1f28ba69efb0f8c3f74f7983020caa7aec4dd06493d4e27f8bd88aa318e430a851f8aa2147a243c4870ab93d2e0b2832c9e931c3439d4f3d892615446984f3b9ef211da79ac7430d59121e3c384869e5f09741394f1f944e13e451d4d21858e34826b4c2231ad2297266cc22319b209e2474c21f11d13c767e385f49e2f0ad47538eeb9dd60e7a3c2c7850be915fe11a857e9e1f0f9456c4ef980aa0512777c57100be089a775c69b0e7d232e2a388ca9d970adc3ed4eb78c6619d274ac2b505662822749c2b714f13a0e15a82b3141539ee15985f09cf3124c30a4e6d85661f6a730c509029d397e15b89c49caf01640e04d43858a350a728c2fb069521561a8885506992fbe15a85f097ab2fbc2818bd49c9f13f427f8ae895f32be42818aec9c9b393427e84ff178539365f6850317a5379618e90aa85e70b1c179415b82b63cea6b5c3751bc92efe00f803507ed2ea66b58bbf09fe13d45de47258c321c925d0cba109fe2ea2725c525214138de15a86989c57287c10e8a8c9693188c3108b489bbf0acc6ef4d7d856635f2714c2b304e53896158839e8fb300a43ec40238132008c7054e239c0a0d2a3fec6410ffa1eaa706c46f08e62b626cece0d1b39387e23785ee9c1f0acc4ee4e0d89fe13d45754e0b869a0d3c04d8e049c13026404d834e9c0f12246964e0585ae0b6401b4dff86f20eda6fbc4ff09ea2ce26f9c3db006d37c62df86149bdf1a041bc86769bdb184c3058389062937a60328f3c9bcb18f444c48878f5611b44434de3843a0b726efd0cd1de92efe5f084f9177d372e5a684f91675371e766822699b333643874dc185a20e241a64dbf85a20e241a54dbb843a35326dcc4730fb5354609582e28e37088c30f871a994719f46a84c1986aa328c3408c188e373bd475a87a50bf61c6a6d8c3dd02dd32fe65f86469b530d7434c4bc989fe13d45e44da7844608844e34bff97fe13e427a8bd297ff2ffc27f8bcc9b47088c11089ca9b3b2bb427c8b029b37366c4bd84fb1605366e27a850112f136565e884f917f5364e168884a9b1b087c4eb4d8b843a290229ac6390a691f7e3ef82e29b1336244d184ff13653626283850117a526c64d884ff0a0226826c3c50712b526c65e88507136136166c28aed0a0e25ea6c2c4ff0a0225d26c1c48b1b03017c02d84a897d32fa427c8bc49aff185c16886310c2935f610e82728d331a643214d7b85a20d4a4dec223044226f26b7c4f70a062f226b6c4f70a062baa5e7c4f70a062f3a6b5c4f70a0613f45e34911825a244260cc379183135a611089cc9acf18c418f83129ac715043108eb49ac306ec1714d5f8c760c5a6acc4eb0c291c9631e87248f331e642474d4b86ae06646a54d5786ba0d2a6a8c62b0ce5353e1118d4d858e0b72630c35718c1352e27786050cb9269e1aa82d106ea0d324cdcd4b1a9a266c27f89a69a9b14042838bbe9a97140c27e8505133d35164d585071785) (ReplayFast.packedGroup 6 0x11041e18424a49b170467d48138542040467a81c91e060214681801f0782091c2bb881302a9492e0ea806505d63e7c7a386931eaa004411f4f9f801600347cf48a984fa0a5414b8cf91a020804175823f0d9e22a2923cd0f01be032c223845108a634246828d0b0826153c8648515090149167ec81f6a3ff040c6848443088a47fc682524381fe316c67a81031a12038c065924319f2491c9228246a4933c447cd524781c603fc62d81031a1233d49218cf9019649246829247048d492667a80ff18b6040c68480e31935491e07180ff18b6040c6848cf52486486c67c5245983a110c2228d0523c2342a921c09302d6072414382510bfa1ed488682e5088a111c67f8d011a16343c1d48c769fb305940b5816319e13e2e13f826b0e2a3f647c55241839a33d291fc58b1a1948f6008823aa477474c67e523980d603fc0705237883614dc68452358662069c0cf523383960a0c3bf523199e60cc40cf522f81260a247a34fbf85020a1c67e8fbf19f548b6128922b99fe0c0467c50b987a242e2914ccff060233c2913d22501ea0f140348441012a474c67e917523961d7c7a381c50392071c6788cf30882109c2708ce123f606928e9d1d319fd3c4e78981f6a2eb09f413f8281050a33ec67c91751a1d489620b8d0300a6488e6328086a44317b467e521f84d633ea90ec3a919fd486e60e8211041e478a7eac44f1faa342a90cc5ed1a11485e06c8cfca42b03c403e5213860233fa908c4510819483e4628cf6a41b459c905c2fb19fd31ae0498c6aa4130b94903ccfb215e33ca902c4b519e1480e127825319ee316c900c5ed1fe23422632c18319fd03de07b828f04a6106c6324fd58892110c6838d09013a3f528ffc4c51a1547f60e281c9038e33c4679811d09d2453c39391fb86ae070a8fcd1ef19fd47de12a8cf6a3eb3d1420651f382f633fa8eec2a50ce247728f7d1ef19e947c62f68d0ea3df071c679817b222147b607f91eb811247a60bb8cfea3cf15ec1e08451081d1cb63968f668e73161c39c51e59c4a230c6f151e3896e12b430a51e1897a130c7804f4f81da3d3a49ec8e51279477e264861486b70d6c32e48d791ae477c4b3812f12bd477e095812d14a5235e47e88d7026223da87bd0f71999051e02e81469ebb3c543ac8ca98026101a488ce271c8e094466a464f9eba193a46ac8d519512396472891113053bbe7778228a3bb18442df84a09fcb14ac7f280e0a3b7060c8b551d98246067a8ebc1011f4d47564e989bd141d337e20d841719bd474e07f91d183060222698c4891a61473e30984f29dd3123c7748ea49fcb034c067809d01323f9288fc355223d47361bf905ea3973d148a9473581a2033c39a838e8fc318343f0414182fe05028e4c1ab03e53f1604d809906aa0d3a3cdc79b1f8a22b28e3c54f0c29471601a803305b5467e2a3919ea387026c04e8596a007149480151c19836470462a4905920a245c09888d8a383106c62951bfa2ce3f9a8dec6070cb2447c39a420383fa080c16e51bb8c32185c2d98c4c9b4f2774583821f14ad362e6d38d8b155517ee2fd82dca373186430b85b2a36f06644d34fcb9f96454a8dac0fd2367115423e51b1850208ea8d7c015047546b6078907ca35726cc0988beca353243c1118948935726ac0978980a34f18ec18d4fe78b663f9a8d2c54f0b8d468e11088188aff18a42bf4f719ee242f28d0c54f0bba171a8cfd1670b491fce1cf85d10fe5467601a8244a33708847d94f6f84663dba8ccc5dd1035232e4658ca2a32f11b42fa5195856611b43ed47858f0a158288dc1df2235168631985dd0b4138e62489104822738e40898cb09c7338e412982511c4138e670c82551c71464e15b89c2a32314c40fa518f80c603bc13f8fdaa31b12bc45a518b8cb606fa38ad17104aa1c528c4c61b0cb90cd61b482cf066935666ac8350a30f141c2425185822e046c2774c6588a231928c1ce271cc6093c7235039a07217aa588ca4713c6088c4e54abf843a087c5884a6ba3062afc10e8a6aa307088410f8a4aa2e300fc8b85181807e01ea8bfd093027d45f612980068607092c12383031e01028e01d80a2a2f713e44b4517986b206fa874d0e904d145de22f84e9119945d6106858b048d45ce87487928e2b1c5415c4f1985063c628b8c25500f145be01d807a9a7f032406e847c990f0b3c19b4c6f8e9e219419545679a7e321c637422f8ace08ba8b6c16719fd1d263a486b4a2d7040404451698a8e169c2b95167841a0a6c1225165809e05128b1c00f002a08c28a4c5cf2291458628c84eea2bf0a8c125422f80be08ba8aec45f0859456e2e88392a2b30df41d9515780be442a7d4c0631f5145560eb85389fab040403581e51fa9454e22483c5080d454608581c70319453e08e86c2a29b075c0ab514b82023b2629b8ec89a7f05b40b58d3ea29315242e350ff86fe0caa6d9c0ef00f9334e6d990ff19a5451e0988eec9d2f106474b51458052220644484ff1101450e441914189fa222289fc63500e201b4248852509953cce0b48f32a27b32cc2bd8ccea2770b3c1af82f0a03f151c038806f203d2226014888883f3010c0fc456982ce15a26ffc6811bfd4206343853c8cc70794331448581d21212645c0e719153cc60328f309e87072c840475980ca1d62465c62d119508f62bd90e11e86)) (q (ReplayFast.packedGroup 6 0x138c8a9874d0ea21b643a288ad0a260cc432f839888070bf413e91af19fa0ea420185bd19460cb28d7c28504fe493468747318b5634321b8c65f19ea072417280e3018a33f4151807500e605ac0828cff05f63404929839d06e23434398858b0d4a439c92c50ed83aa1a9403291e9245e33ec350800b0efe0a3467c923f21e141be0ea816b1fe24924805d1e9183a01ec20d8d051a1a0dbc8f14ff183aa01948f480030012001401f815119ee1b4c36690ed0eaa15dc3c58d050b36343c22382911e8d3e560338cfb01261a843bf8f619a02072c67a4db384a636ca79fcec5194f138428647d78aee3cfc6864759854a03fc7ca421185323d820f1c24f1fe233da0e2c759080d02e678687c880eb41bc1088c5b1a7e34248f481e31a0a01d467c81c501ba032422287d702ca402c7928cf7004210542bb80b904de485a3ebc21118b603243eb91eb19e11f5e69f8d09088a33d48f481e31a0a01d467c91af03ba340414682eb0fae15dc1ff8d07012a329a8d7c21118b601d467c91af050248ea8d7ccf31a7e342422291e9227108461088d3f1a1247a40f18d0500ea33e406e841d1a06343475f84b10aee162425c8d0b1a1e33c42c791af051e492c89c8d0103ba33ca108cd3f1a120844222906f9a16078c632c4b11a0908461088c5b18ca08448e88c5a8faf01d467c8d3f1a1247a4146924a817334fc68491e900ea33e404880b919e6076c0ee8cf124963402108ccf51a7e34248f4807519f208440488003001633cc0ed81dd19e234040b587d720dd084668681e31a0a08446878589245b3cfc67f42119a7e34248f481e31a0a01d467c8067038a46bc1478f470d4a01ec0028f15042147a607a8cf4a31b024c04a815d19f514460208d0283c701d467c918d19e20784680828d038a076c67980911a7e342467a80f503c6342c033922d18b6106c2218fdb0e8a3d1c7a2853101ba036c8f48510a45b4634678817923a1486e20b9042a3d3103464b865f0aee17ac68751d1819202228c6cd3f1a1233d422180f51936316c06491d119fd163e227858f1a09204e0bb80888f6b476c67f45999daa054a2c7c4530896343c68383d3093d084625c8cf082bb170468340ef81e633d206ac0ef22e101d62c7807518b6484c10840758b1e036c60e8075235e343c67f8301049616648c6407581aa163c67a80ed03c2340403a80c901b601e4354871702ba09148b3820519f633dc3e8926c82bb484c2c740d58b1e036c06a80cf183a00fc0208cf71a06081412382450c760c240ae90b88b1f1ed40648d0d1026163a859d20b1a01163e10891e91a1e33c406480db243634142c785772165486e06d920da436164412351e9a4d6032400f80850f6b33d43da8cf0a16333ec67b8cfd04d626ea3dacc5b00ea03b40b587b51a1e49ac102820d19ee33ec01f80790d421aa43648717216234043e89260a163071491647b598b605ac93287b5007e496c67b47b582d601d43da80ed038a42c403c800b21dd42c68d7806300ea071407687b51e523c2c679829103ba3402108c0db048a032485840758192036c1088cf1241a01d49348245003e47a47925269842248a2906c21119e2032406d8165241a316c792801f24260912906c21119e2036c8d78d0f19fe49a418088c4842348341088c5b00ea497e0b58cf4a41b032406d8245003e081490681651e4a316c8d792691a1d48b67a881dd217d483606d8245003e03240428074842308442bb80c91a1a162c2c88d0f1a0a163c409c1650111163e22880c920e2340c1728cf501b6163c68480891026340492f80f319fe33f418e90648b1f11441e080f5082e497c2048d010ea207740f28ed5217e453468542118192036c85941fb88a2343a03ac0db18b601d4873824b19ee48b46788cff05f6084203acd0d18b6018c0e280c901b615dc2c585910b1e343c682845100ea33c40f081db1a0233cc67a8291012203b470a86b91a063d04906824522ce07ec67d825f056649b615f8cfca41b03540678c1d048248b4184815d217233da03acd0d0b16343c2c88d0508a2316c03a8c5b0192036c122820519ee095467e82c118b633fc12a8cfd075208461088cf480eb34146878577038a0b940aa86d30eaa10342078075001e004c798829105164834680526b81b648fc123526999ee0954930d26119f9499e3a28750a35f33d468680db183a05ac6788cff235e33e4180824b048a163c2578f00a35f49940b58cf10972341407681c500c60784680829103b633cc0488f471eaa3d149338c97081e01dc8d752678af6438a932c45108a63414931c4b11a15438e25c8d048f6b0b948b38cfb0516024c06d8245040a33dc00f824b0192021462d87b51a1a11442c88d048423343462d80ed01b6307493182e5048a092c00f80350422083c2bb85910b1e162c30a8d051a1e114470a90e31a05498e6868c5b01da340406d8c1d24b633dc12a8cfd24c2343c148925f1a0a164412390f119f647840498d0b08a6329a930c0c920ad497e0e2829108a21d64653809324bb003c67d840f0aee43c292dcd0d18b603b406d820511c2439c68285770b16343c2288e152176340a92cd17119ed495e8b3809319f5495617282449f5303c47d452438516343c13f8cfd247e490a906d20d19f5494e141829119fa343c081845b1f7949468b38cfaa49f) (ReplayFast.packedGroup 6 0xf260eb926286a7022c678810700660d4c14a8297052633e46808cfb082a15dc44a83c78d9e1f221a9c08b19e2049c0838033004a00ac03a8c1d01c248e40718c5b19ea05ac0e48f31012233cc09181251da63432176c2950062495212fc127020e00c4349822b85ca09220e9c2d51971056636f86f70e161b6c7aa820105d6097c11c82b11fe9022e0938107183a047408f812119e602440ac81d305da343c14c82a5053e0a8c67e8d0119f633e4077833300ce022c68284c51a160f1c68388ad08963c82045c15905da343c1518cf9053e33ec093801d01960a6467e808b1a1a019c08e8cf3054a340419980ef023e0d4c0e980910242041c0188c1d21620f240c786dd1fb6113c685822b098e40ca1e4c01d02b2032c1768d0f054633e414c8cfd01160a7c67d84c919fe0804093823b0b3a316c03380ef03a60474679809109c20f2435186b90892110c2028d071a1236cc75d8510879305641768d0f054a047414f8cf31a0233ec19982a3079116760bb8f248117094c04544c982b20bb468782a319f2047467982a51a020a7c67d83330402049c26442ed8b3a05641768cfd052a33e4033811d19e6074c04881271be21ae48f687068b3b0474679815905da33f414b8d01052633ec1998295079333e4100812707910bb61768cf919fe047c09080310602427412442eda40603bc25a8d0b08a60bb2187c0ef0af609bc9008cf685db074c033811d19e602440938f471e8a1afc78684b91a0a15ec025cdcd0095074e08e81d199e6074c2134159a1c6056468782ed0056009403a81d101c2038c2ce8cf9023a33cc04881270af6114467a81c7212e374a0acc5ff03a217ac60e8075023a047c09081591a020c3c68385ff0aee164c3378d04861f16f42e0830f0c2919be176802b004a01d40e880e101c60564680859d19f204746798127020e112421380670122074c7968fdb05ca1b741cc8331115917fe015802500ea074407080e302b234042ce8cf900ce047467980910242047c0938c1d0cbe19bc33886151a16074c2de8d070896138c7ed87450a250bb60e88121023e00cc60e8d0d05da3b4c68242ed8056009403a81d101c2038c0ac8d010b3a33e4033811d19e6024409382ed1a1e15ec901845119fa33d40e38cff0d7e0bf41d487751fc2107e32f85da85db074468681591a02048408f8c1d0e720bb467d85eb023e048420f42ed823a047c09081d10056009403a80e1183a167467c8d0d0e720bb407181591a02019c6798091024e097418786150f1619c468581d30d821d842ff85bd1a0d1e2e03a84a105fa33fa187c66f061e12820e8c1d10df31be4383cc5b01da33d237cd1e90f6a3422173d06b19fd07460ac8d0103a233fc17e91ee83a310fc06681591a02167467c8067023a33cc0488127003a1afc7a386c11e1a3d143b081d11a1e0b9c22e84551a0a34242bd86f9002a012c9018cfd243a0b0237cc0cd0f16022e0458c5a85cf04746798091024e10fc2ce8cf900ce1b043b081d105cd109e25a8d0a85cf341c687843f0122049c03386c10ec23d1c7a2887905ce138c685846308b23414684857b078a1024236842485cf10fc019801d084e0f0c1fc8d0283a310fc232846708c2341468585ff1a0d05662ce8cf900ce04746798091024e07440ac823105ce10fc232846708c21b046828d0b1a0e1d842ffc4e30f610b9e0ac8121023e307417387391a19132637a83c99e82098a173c15905ce08c408e8cf30b3a33e408f812105da019c60e84c70c2a16fc1e442e782b208c408e8cf30122049c0e8859d19f2019c08f812105da1b043b082e70dba041c60e8d0b0bfe341c27188ad066633ec2df8615084e0f142648d048bff33cc03385c107931c1c67d42ed983a0bb4685844f0896341468383c78b7a477a176cc1d098a34141e384491a0d0b9e0ac8231023a33cc0e8859d19f2019c0488121023e049c0198fdb05da342c1738443098a3412173c033023e04840ac811d19e6074404881270b3a33e403382311fb600ac0128075087e03841768d0b0df230746848fd7020233f462d825305ce34142248d07078e15dc3db924c878f17ac2de866d0c290b9e60e82e685db30742278d0505cf164c4be4231804a00ac03a80e323d2038422d8d0882b30474679859d19f2009401580751a1e056407191e901c2342422b845908aa34146858d0709c6438493387a882b3343c08e8cf303a2167467c80670122049c76e8df10d7e3d1c7868f4502b212e4682857b23ce325c2078d03002a0f241e38231047e0bb41738d1719fe17fc62d87a300ee1904686864d12953b7631c8121023e30748e34df1823e047422984511a163b74682459da42637c22cac5950b3a185284ecc1d0c7218547dfc5851a19049e0938fbf21660b5460e82910512343c67d85bf21393efe093827d1be300c41224ce9915a341a370c41b244a316a093ccf9050e33ec1468d011f7e0d1c019802b004a0074702828f1a1e00c460e85bf0dc2342c24a8cbd098e049a370ccf9050e33ec1478d0f0b82341c1468d011f7e0d1c6798331004a33d46f88d09018202f4083853109c622b467486e09f7f33e41468d01050e33ec01887929be30a3c687807508b63efa20fc66f1be1100e13e84450a1201d460e841f05fa3d6c6798107023e125425c84bb1a0a185420d84031a0e))) (q (q (ReplayFast.packedGroup 6 0x33ec683840f0aee09342e1830d0c2908ae018822a83a7057467c803103a608c40778cfd052a08ae1158577048d08c66808231000e3414083808b19e2074c8a686d30eaa1b340ae8cf903ae012c679812300ca049c0188693245e003c67d840f053615dc43b824c8463001c6828107011633c40e9914d0da61d54366815d19f2075c032812704621a4c917925c8463012c6798125183a03bc67e8295060615dc11541d382ba33e4172808b000e14240258cf3024a00c43b7824882bb022c678815d05d60bb4680415d82ba33f40038d0503a6343c2bd8231011633c40eb8127020e08ac7cf869285db33d40ae8cfd000e34140e98d0f0af608c4284804b19e6022c6788127020e01d41728cff075242bc1cb8cfb1946024c17680ed0dda316a176c1d71e963c52118c08b19e2041c149829719f6340417583c72299074e8c68cf502ba33f414c8231011633c40eb8127020e3c54349816b22da0bac62d87591a0105760458cf103ae049c083801d01de057462d81d31a1e463478a82e782ca021a0e9c0ef011633c40eb80071a0a049c0c7c57b240605620aec0ef011633c40eb80071a0a049c12981590af6343c8c6808b19e2049c0eb810724be3c520acd09722c6103a025c1590096343c0458cf10122001c6828127004a00ac03a82990462057407092390206316c67a8d0902d6110c6c8415d8096343c0458cf1039e02440038d0500ca049c21f846108b61b046838d090eaa0f14370840682b333f4077808b19e2073c093809100ca0bb436087770d723d040e98cf9031e33fc1758d0105ca05640258d0f030e4404019801d004a00ac03a8c1d061e342c0ae8cfb05ce074c67c8201011633c40258d0f039e049c03a8c1d0cbe19ac28984e31a0e16dc1318331071e0e9432e415d811633c460e8075030e44040258d0f19fa05640c782e503a633e41758d01061e342c07781cf024e024403282ed0d821ddc35c86d9020e0d0432f851309c605721a0c075073217041988ce8861f00ac0128033003a00c433891dd197a0e62176c08b19e2074c67c818f05d634041728cfd02b2012c6878187000e3414019801d004a00ac03a844f0892342c68386710b820b9e1cc8e050941063e67e815903a633e40038d05011633c40c78d0105ce3f5462d878d19e90b9e67e80ef05d9063e0ac80ef03a633e40458cf10f42001c682808b19e200940158075087e110c0708d090202316c68f8cf482b303bc0258d0f03a633e40458cf1039e001c6828127020e01d4152829f1a0233ec175833302b20bb40c7844f088613846858d090bca14dc7af404b83a633e40458cf1039e02440038d05024e15ec228804b05ce33f4077830f0682316c17585111a010b9e02580071a0a074c67c857b011633c414988a919f5012e0038d0503a633e42bd808b19e2041c012802b00ea0b9c02580e323d203bc11580e11a1233f4175845908aa340467f8d0b1a0e0ea4807879a8097001c682845103a633e42bd808b19e2073c0488065024e1afc3608f0d0eaa0d4c67e920300950d4e0458cf103a633e41a08cff05d634040038d0508a2073c093809100ca1afc3ba82e70af601d41d4841f072d0d0600383531a090b9e0038d0508a2074c67c857b011633c40e78091024e041c17286930457001c682808b19e2041c012802b00ea038c8f480e11a12116422a8d0b1932341a0e9c03105ce074c077834119f9074e0c382e703a600c411582ec83a7001c682808b0062114468782a303a60932173c03105ce0a841e4d20b04890b9e37c8d011a1a16142c582e7000e3414687835388a20bb60458cf10122073c08381270d250b9e0038d051a1e11440458cf1039e02440328127020e00cc01882e505da33f4077824522ce1ae406f8cfb0db20ccc0c784e12191001e0458cf10792022c6788353099233e467f82eb1a020b9c62d8007080a15dc1728065024e00cc00e8025005601d460e85110b3a33f43c783a91a120e5c1c791e90cbe18cc7028d0d0b06162430a8d0f024a33cc04891348b3b049c0778007080a15dc1738c5b04a631ac67d808b19e20d4c1758d011a1a10142c6858300660074012802b0062307424a8cbd22e5144614b829d19fa33ec077825318d5132620284c78b223432173c01d2445001e17380071a010b9e202835305ca022c678803105d633e42cd9167248e0912003c00718b610fc2028025005601d417380e121820a9492342e7820212c468484451a15001e0458cf105ce497c00342e7880a0d4c0458cf11a1a16442c48cf91a1e0bac12984471a0233f41738d08800f02d405f84050aee022c6788127020e3d4476a800719f2166c9328d0e88c7022c6788025005601d423144058066101420a4463a096040c6808fbd05d633e2202c08b19e2049c083801d019a10fc231845d08ae342c6838d0903ae02548f48f1502ca3c9492f8c5a86a7022c6788127020e0d4c21f846308ba115c6858d071a12075c04a91e90d250d4e00e84051a120d4c75e8c5a86a70d4c67e8033092a10540458cf1020e12c468581d702ae3b5492f80ef0aee022c6788127183a45f467c85950b36048c6878cf308a644e21a9c4051a1200cc20a8025005601d41a981030f1e08443a79246880b498c8f48033082a15dc24a808b19e2049c0838c1d03ae111434980911f3e33cc67c81230b29) (ReplayFast.packedGroup 6 0x341c7d687531e1a0c3c0928cf9050e1f2418187b906830b948fc8cf0824b097417c8fb71a1a01d41b781250b990c3e17c8d071a0a34241878f7719f10c3e149817718b60a1c3dc904d1ec10be66828d09088605dc62d841b23d23edc149806305f20c3467d82c1052e34047b091f5245d0c3603a8ecf0e9d0be67db8075013a3ef467c8d0505260be4687829901c201b4678924d0607110c0bb8c5b23d2018c67f83a91a023d84175922f05f73d543e442f9888605dc62d841b23d20a4c031800700ea0a3c67f83a919ea34040e590d519f63e549178f451eaa10243cf800905ca3f6403d42f7a43a3402176c15d19e90b9e20d9214853b3f6467a42938d7a33e42bb8d0d20ae0afc68782930af634142d683ff0b2d08ae14a822a8537435467e417782ee3432108c211033d05de14d8d0f02ee341424f8021244505de14d8d0f23a633f48ba87b51a1247a467a817719e207240328443053a05948b68d171eb2340c67b841705ce3d1c7a287d704bd0b9e049880f19f6093c67c858b21e10a7667a817719e21ed468491e923a633f48ba844303920a749128f5c853b474c67e917502ee33c43da8d09088633d40e491e9001e48940e2429ba3a633f43da921882ef05dc684810123d505de67a8177039a342c2628d05244e47f4683417782ee33f40fac0ff02f202220bbc00700ea30740fa8d0519fe05dc4098163010e033426082f900423b4a0fac1f51a06014c67f8177010d07d6221917519ea47a420b83c1096a342c2988cff00d233d4003807502ee058c7ad82e51a02101c1ce87511e8a1ba43998f4703ea0db404881a72461097e2218417200908c66828cf9050201a48f4843f0bda343c23084671a0e342c04a83c50dc208c211bcd0f08c2341c2338d0b0dc20f1404a806923d210fc1068cfb04fe08c69208f2284574834686421186620db20f1c16b2451074e3f38cf5020634240aeccff05ca0c0417d82f719e241bc68041578a9215d2093c17b02c612bc25d908a816b049c0808c5b016a33f4686845b19fe055c67c8253050233d4077800700ea30740ae85770b1216042c38d050c9a16cc0e9868d0832340c2b68cf703fa08ec79386a122e205ac7ec8cf105f2414a0e9c58f1a1600b4902415da45a34320abc0cb0b16092c2f5830106e233c2093c45b1a1a01d409380b519fa0a04686815719fe33d4077845b0c9a12042d885370aee16246858d050b1e07340ac415788b601d40928cf904a6078c62d412799f20496151858b10bd04461e5849e816b116c081847c81630a541e4408b839a4372025c103042100b667a8c5b005a012c0888cfc805b00b403a808b05323f5a016c007005a006c017809d1a0e34342248d050b123452025c02b02d602d405f800700ea01bc0388cf91a0a1e3468f8253089200a41728d011a0e01fc63b86710d4e0e6c02583990dd242fc6798331248a14b4058408b99ea316c67e802b087e01d4070808b19f20494680815706e214dc1728cf5073a316c01580bf087e01d460e852b024e33cc7cd86d10dee3fd467d85bf10920bdc67f41579a020e7462d802b02d602d406088c51a1a33dc2c587151d46487a093cc1d024d049667a8c5b011633e40158c1d0ce214dc092812788f6341c2248d050b364784123412580ea19c401590bf19e602c4198920b0731022e015816b016a02fc060800700ea1e3468f8cff05ca34043388c7707320e6c1d58331011642fc67980b10a5a491481a86e90aee45f2058c0bf0f9a138411b81528117001c60e83450096341c2248d05097a130c30a85b510b9012e5d186c280570a8c1528cf91a3e3402003cc1d000e34140258cf3024604940158451089e11242218d0f1a16341c68485bd0c2a19b429b847a8057012c679808b19e2049c0838025005601d40ae8d0b0162055c687918d08ce03840e98d091fbe040467a8cfd18b605ac31741d399ea02c40ab8d0f231a057468581d3000e34140458cf1024e041c00e81c919363c541738c5a82af057468580b103a6012c67980071a0a022c6788127020e0074012802b00ea055c67e8fdf1a1233d40e48c9b18b648e407f845f1e4a341c0b280951e29055e0038d05045633e42bd815d1a1602c40e9808b19e2049c90181590173072467a40b1845633e40038d05011633c409382310162097c687857b2496340414b829d19fa33ec90185ed0f6e342437e875521c2479c6838ebb1a0502c606f822b19f2057468580071a0a022c6788107016247a40778d0919fa118c14c829302ae343c67d86d10af602e212fc22b19f2022c6788127020e0a9414f8d0119f607541758fcc846308ac67c815d1a16012c679808b19e2049c08384e91a0e0254118825f1a1e0a9468081d51f61097e0258cf302ba342c2748d0709c208ac67c80071a0a15ec872423181be0574685808b19e2041c05891e901de342467e846302ae1b2c3ae8230845708ac0258cf3024a048c84e4231809633cc0038d0509c213a46428d06845708ac14a8cfd01de022c67882a11a02075414d8cfb0126097a115c04b19e60494019801d004a00ac0188c1d048a091c7df902c83a70094015807501c647a407084591a110576018815d19f2074c150925502ba33e40e982a1011633c40eb80071a0a012c67981250246049c0838031183a4534369875504561a4c0498095001e)) (q (ReplayFast.packedGroup 6 0x2400a8cf119ea05ac0818d0903aa038c0318f7322ce083c67d922f0d4a402a006c00b02ee316c006825504a6054467b820519f1003600480e302ee316c031801519e234040ea800d1e8e3d54366812519f20bac0ac801111290496005817718b6049401f8cf7031f081400480cb04890496005801519e234040ea817718b6018c00480e3001a001c03a829d1e1500ae0bb8c5b00820492006c00b1a02005467880090196024c001800d19f600ac67b820702a204943508f2702b2231467c415985d608e20a8c009019605dc62d8253048a33e2092c00901c605dc62d800700ea0a7403c402b801600546788d0102ee316c12a802b19f20bac402402ba4ae002e00a8cf11a02075400480e3018e05dc62d800705ca00ac67c8159012602540058cfb1a0e08340c78d0322ae33dc0928d09020633d467e816b02a23c448b8418f82b2002c00182e5002a33c40ea800901c605dc62d818f19fa040c6848cf5083a05ac877807a831f05640488cf300160b9400a8cf103aa05dc62d800700ea33d40b5839d02a23dfc36881a70dee08420acc2e5002a33c40ea800901c605dc62d80630efe3d1c37186cd024a005467881d50012038c0bb8c5b00c6001c03a8d09020633d467e8f57073a3d0c67992351e9d04960bb800908d20494082414b840a42e2092c17705da316a015c2e5002a33c468081d50012038c066817718b6018c015910d0bfa094c67b8d0d19fa040c68480f781de1dfc7a38f310d423d54002801120fa01ec11f8d03083615dc75f8d0481df00240818d09002a33c4071817718b6024c0058cfb02a2320c76a8d030d4e41f2015c17718b6005492f8cf0802b0024071817718b6018c0038075002a040c6848cf500561d2c09280ef1fb2078c67f8cf905fa12e46808d0503960a3420d87e281df03bc07b8cf8824b00248ff801481df484c00a800902ee316c07b8cf903a618e407740f7a1c600ac3a58009002a33d40818d0901c605dc62d841b0886325c8a98d0f1a0e170467d82870d6e073421340ef80561d2c004801502063424065817718b630740e98577116a130468291ff1f5500ae004801502ee316c60e802b19f2074c31c84af1e023dcc915802b8d4205dc62d802b04a2343467b8cff000e01d460e864d024e15942a787308057002400a8cf502063424071817718b612e425a8d051a16106c22181cd00fe03bc0b2828d19fe100c6804015a1c633f40928cf9050205dc62d825302961a843a58f270056056407b823b002a102a0acc177020a0022015c14b0d4233f40928cf9050205dc62d841b1a1203dc25a802b1a15052e67e812519f2109c140817718b6094c227924101df0024071817718b6018c0ac80f71a12106c0774125800e01d48f9921302c503be80d800305cd00ae227874b0012038c0bb8c5b00c6103c00792410efd00260048d0509720024682818f005633ec04d81d11a1200246828071024a01d407780e1053e47c2077c125001234140e88d0908ca47c2015c1d11a1200ac0048d05024a052c67c828102ee316c12980ef00c6024c6358f470aee1a941008d03079625f48f842018082107490a41d18012434c682418f896233c40eb8d0a8057063c67880091a0a01c4092817718b601d49328d0f03a2342c222844b1a12341c79b802b19e907460048c64831f438c004c009031e33c425a92411a15063e05c800881ef15ec05ac0b51a1d0026092814b19f20a0407780091a1e11440c74009801202d46844009880204940a58cf9050205dc62d825301de01d407b82310836110c687868d0aee002467d809b053e03840368cf103a21f0c10041d183aa08dc6804009829633e40bb8c5b024a094c140844301de106c346857701ee343c200823100123404152822b046e33c4830809903a108de0eb90351a1508ae0a58cf90126110c0bb8c5b08360494140825301de0806031901a8013052c67c82010126110c0bb8c5b08360494140825301de018c80d844302ee316c20d8125029633e41408253045608e437e8f270d4236cc004906c845707541a0414b824a052c1518d0f2432052c06f847c829701bc09280ef02ee316c03180750296342479b8d07012a08dc682822b08920f1412a80b519ee33fc68790e71e56231418082850aee340467881d50d2908de0a58d0900de01d422b80e1005e34342c890668457052c684806f00ea08ac685845901c211640bb8c5b090248dc408422b8296342409280b51a1e490414283c508920254077817718b6018c7a38f45081e0a14077817718b6018c84a86a1000e01d42bb90e719ee45c467a81e31fb1052e68681250296162c8f8414ba41a341409282a700ea4884123823710bd049667e8125029608ac67c414b85ee342467e812500e201d417c814b088e11046878d0705320274070414b86060be414d8cfb050e024c0bb8c5b19fe0bdc68491e919fa0494038829300c601d47a38f550f920b941318d0f05323f4c070814b07523f12131ccfd05260a6c67d828705ee34248f4817718b6018c18180931e8e3d543e486bf0e161b0439b8201057e0a5c2ed826306d23402181ccff19fa413c7b042f99f6e33f217bccfd191a04967db847d1f6e341414980751a120be4683812519f6026c3a78fbd19f20c340368cf102ee316c05c87b9051a0bda092cd05052605dc62d8d0905f2) (ReplayFast.packedGroup 6 0xa940f2867105020b7c1ac81c3022e0dd4887851509d2139c1758263013217442849035202e162439c82d305ee0be409c803707b63bfc2cb83f485f3459423c810506ba2f5433484830ff50bde09e84a71be50bb618e8efc85d719c416f82ed05ee0d742e882ea85ef031c1ac8509029e1a0c82b864d07790bb681a8671054a119c038806f0c7240e216fc2a503ca19c4140839506ae06640ca81c30f9a0b7c00c84cd028a0a9433881e5072a0a040cc84d50f990bae0148d290726224a16fd03504c631dc33881e5054a0e5431e82d105be195c170d01710c50b7e15281e50ce20a041ca81990f9a31dc233835703860d1c168854f10960a4c2e5429d8886326a14dc1c903e50a4e21684d51a450a060df91791b89098e33881e5054a119c82490c1013245e482842518592229a123c58b22bd08de31985210bce19ca118c231046e28a211dc1c918f508e61f38ada846f43ac11883e1143908c634f90ea84571a1c42e4211a00e19da106c4550859080622590c483ff06fc02a81bc8383016c02b81c083f7046c68c41e3822e06820eac0550155074e15a827a83a3146c87d418d808e039c0d586b30319063e0bf91d682ef0d1c273415d8ba61a2c3f441598f063bdc170855c82a3269c4328375023a43c418d40f78c860adc7c340b982a62c0c0bb815302a203dc3118b4d103628ec3108bfd02b2187433d863f065e02e443b84bf0e4a057205cc15302a203dc3118b4d10362e6c0bb893f02b228ec15b861d0cf614a445e86550bf20b4405c8b75031e26bc0de81291a5e0b7a0c7c1e9025632da0bbc15302a203dc3118b4d0c422ff40ac8a3b0c3a19ec29488bd0caa17e42fb86470f4a1e0c77b81771606225c16f8bfb02521c9405c81bd09a226bc0988be082ef054407b81590c3a12ac33d415da3362fea0acc1531476054c0a880f70c462d3440d8b9b06ba0adc3e5415382a203dc38441518c3e054207bc61f01ee0546600861f099a2f3a0a5c07719a9049677585f081ef18842ee8bfd099a2f943108503179503be0198021027d03061aa83b6817f077c39340b985a239e205bc68706b20eda05ac6170c621a143258d67062a0ed41b79052816301bc0a54075850e31aa016cfe905b900ae2e89148802b3bec1b48187215211d2008c357231100361ac83b8801703d483140098bd611842e5400781f64352002c00705ca002c67c801519e20014004800d1e0e33dc9219250801b05dc002800d0011001e0bb80050012001c006ccfd020a0a1405a4007801633e4002801519e200240068d01000e33ec9218cf7040a02c2003c00d1a02002c67c8007002a33c40bb8c5b19ea05ac00480e3041a3bfc6798f29007200fc1138cf6801b00240818d09001633e4003801519e205dc62d8cf502d6001406080bd01c60a447f88d0f00f21a848768f4c801733fc002828d1a020a040058cfc800f00140038cf905020a3467e8d0119fe002e1d482bc800f33d400280c1001203140bb8c5b00ea001c680828324a633f4684815d0021001e00280c10171001600280ef19fa05dc62d8253001633e2002c00702ee03bc0048105001a341c67a802d1a0a00546788c5b016e33e400286a10d923c9c1ff8577247a054a006c01519e205dc226844b0019001667a80b719f20054678817718b605ac0778009020a33f405f8007005a34140718079005600146818ec10aee16648be40b7817e0024065920f002a33c40bb8c5b02d603bc67e80bf0012038c065807522e21a8435487050e2e03dc67d87d1016e340207bc0bf000e00b468284c71d45002e0778cfd000e05dc62d800b23ed03be0038009020603bc68440bf800e0b9405f8cf901de0054678800902ee316c684810319ea1e3467e40bf85ca02fc00a8cf10012038c0bb8c5b001633dc0778d09020633d467e816b1a4a45c2077c02d1a0a1114931402d802a33c40bb844308a2113c684800d9a1e00b4685400b840a002406582471a1a23842c581fb1a09001e005800719f2003405cd20b002a33c400480e3019605dc62d824b1e1233dc12a8cfd1a1a040c2c88d0919ea326c682400d802a33c40bb8c5b24be005467880b9001902de0ff8f8a801b002c0038cf9001a0054678800901c605dc62d80631e16001401f8f3119ee0b940c7400d8126024467d8cf3041a3bfa003c01519e205dc62d925f002a33c400480e302ee316c05b839b000e1a9c3748cf503923d3c28081f6800f001c00480e302ee316c03c80ef0006003205bc0070016005467880b701720032077c015017233c2006c00d19fa0054678817718fe316a05bc01519e20024071817718b6024c04880b719f633cc3e386fa801b001c005801519e20024071817718b633d40e486fb19fe0b941d4800d01260244903400d802a33c40048cf50392038c0bb8c5b00c631b2003c00b002a33c400480e302ee316c031825304a233f46868cf719fe040c1d48d0919ea05ac0e4800d0efe1a8400380051e29003600a8cf119ea07240bb8c5b02d6024c048920901dd001e00480e3019a031c062817718b6001c60e907d00f6340c20d856d00be34147dd864d1d7e0f2c268832d20f614d2005c01519e2002407180cd02ee316c0318d0103aa003467e81031a1233d40b5800b19f20bac2fe8d0d01ee33da005c00d19fa002c680801182ee316c7838cf7007e))))) (q (q (q (ReplayFast.packedGroup 6 0x140c56c8fb5150d1a6629288268d1f2eac2818ba4897b12f487446758a9e44b2327cbad15b6466c50b445f8c16441422f905a8c9b0fcc43984a8815f02bc404805702ad18a61ab8199069d18265d68f97177117ee28c860f0c1213b42de81848acf318c6a585bb18c1155e1ab909888eb0b0430a438b85b204fa160c0190aad061628c90b6818f0e2c2f2867480570974015406f9bde182c60c84ec80db18d47ba9111106101862ee88588053153c2ee85c70ca62162013c8870c8100668a284d3003241d2012c68706b20ef200ccd2900de00a40138165004a00641958145030900a601484cd1101009e03780290c7a01b44368027099a22244228061227e13d444240618052224c0308818804f00a40b288830c7a01b443684df004e417c44988450c3e01c609787ea804f00a4013835d06fe224c23a850900e2031a037c7d909aa450c26887d880db009c037806d05a20dd418d407180e201b445d414f8d02197206bc61b1fdd031e27b888480d7173c32e4027829e009c7bd806f00d641d406b80c7058217ec013814f10f601b415b832f11aa1afc2b345fb804e1f622c3c35718d1157e22184068a6b138421643218a2a20c2165c35f22463a92116c7831dee17ec44b40278052203442280270052018610e882a804f053c2c38845064234a4014880d05ca006401386290c9a223442b87a50f063bdc16e8f6505960b344368c4b1126018411387dc80c300a440688450f8a01c4037806d00d6018400c8027111608b42af8e2d196238646cf8041078214d434786cb22991936014863b1b1e466c445462990f6053c2c38845064234a4014880d0b620adc31d8cdd00de01b416285f90d31161e01485871122193406b80c700de01ac40686290582044a314c02910b6193442282c7101a21ec00c8027043208b46a6901f0e3222343918629046a4054178889306ba18ac33e8ca10c9e3982326c64d029d1b3e33f8eb68b0f161c0a746c1839a07ca29ac57b067d053e0c280250032053c44186cf0289053e43d8845029e34a401484cd09a243d429a86c110b514d6037806d0a6a0c42360c48f0f5e1d043cc83a304320a9c36046cf89aa45020c2c06d00d606146a087d88d8301bc03590ca8d7f133c87e414f81ae031c160887b09ae134c3ec88891a76053c2848dc9199641fa341c6130d061af613383508d6f017472b46b38c2a0d2487441ad835a33b474b8e988d53188431189f48d3f17142e5829f21d106b60d68cdf19c915d63268e1a8a9b1774465454b8a963c141f88574840b153410285728d2b362c6d346939a7206bc700439988ba38e21c7c38f1a220e62346c503174d1a2e0bc8f58838b3d7400781c489cb02446f4445f89ca117c88246858c2a1a0e24c8497006d19ce4e582b51421046e08d87ac8b1f15242c783048cdf1eb40a385748cdb13fc6c3466b835244ac01e466983ba0d148ec455f8a8208842af464b839a075c6cb46499ad22794316c21f0442297230ecd450a0a140c4d145ff938e13fc4e043918722381442a40798a9e478a01ec03d01da05b403c45fd812609fc7a345e782061202211c4231f42454a2dac469225d168631b85190f7d167e15b825a8b3b11bc2fa459b8bba420a2bcc0eb0af11666472893d135a04ac58045398a7213ec28289368b1f178484145878c7e0c9a2c2d0b52011160677181468aff039445f4579886211040b8455d8b063afa29cc8df09ee237229ac35d10e114be4bc84f712ed04c609889ab025a04ac57f41319276238c098890e8a5313fc4a24527945e13fc522451b9ab63ccc6cb4289851a0a247184513898e20c2288cd3f033d132628a853c898f12d483b8f74898b149480187c10c6a41dc2ee8830875b071c1d6430f8a9e0c3a0a8c2d502a1130e30d8d30890707247a7447f8126463a211c4490845119e217924e88cb110c90d41538a5a054a231c17f1f4d08be2a785a08417082c117443f81ca45ba213c45508fd06a60d49150805f0c748ac401b805e006a11bc67f046d107e2e79058834b076c0d2440f81fa4242112c417044908f60798f4280470a3c11e401b8036008a205cc270a7110262e285cb08ca30a2202c05b1de50eb607391c8814709b405143a7874e0eb2201c6491d011006150824a87d318b42cf8d550af20a8c46243db8e2209ea1e4c28f047d079e0f38170878f433432143ab8a8215fa1cbcd8320190e5630982d105a6067c5c94371844644221b7ce031b6e05ac66b436d8dea1abc8c38fe286a70c640b143418a4e43ea0aec2b302b90c3e2ee8c670b990c3608f82da860b172c2e2829f0bd5085e1338216860701742538ee302890bf6253902a85f3358444742eb8442358444b42e19bce36840b58cb285bf0dd416890aa852713fc54841578b9e055a140c04707d2098e3a480a483cb088c3c18ef70bf615720a6c3611dea11d43d7852f0e8239aa09cd0350272186430186070ca2185c30d865705d6098c16f835903860a940f286710502119c1fa829308f63d7c23c904703323d8c0a683bd020a0c74420414d875243440a68c670daa441a149c61b0cae045c33881e5054a119c28a8727068e0a4c823413985d6098c15281e50ce20a0409c8399068a40d431c82e082730a940f2867105020b7c1ac81c3022e0dd488782eb04c604e481a901710920c1425887e08273) (q (ReplayFast.packedGroup 6 0x34b21f0c3e10c1124ce2e585c50bca3b7a456c7e3079a165a24ac495097e3d6c33b46db8caa22b427742e7926625d201fc03f05cd07ee02e854923862efc77181fb0db526a619189a8935f174c5f7496992d2141427d8a9c935b2d1c2818b3c92d3259c27b89689357140c5b749a985821e7a4d1c8e30a0225124bcc1d101c1146e28d897918f910462088304934326840e1499d993e26746fc49a1815a0324393499f8332125c21584f28bd701340e143e5819603342f543e1933e2fcc1f083e517b1267e1f183e5178525f674f897c8db7055c2e786db0d3d267620c8dfa932313ec2808bc680473a747298e9b00463a623ffc7ff132126560ba84ca835b0fd40d649938c72147c2d245838b06478a28dc51b02da05ac6a349918a9e124e65d8493006d263e20e841b1ccd262e2a784c2930f11cc2368a2692fb2e9c2378bb692f33ccc64849538a0e254a4bac92708de24aa499c47308da24ca123d167048e45224a5c94b196525667468e7d087234e24aac1570db6165a4a5ce3f0836390a004c0090b8d0a7e14f82688b93171c2e4809d058106b60d6864e927f397472d841919810ed67838f09076924f66618417198924de07681f6902b3a3466a841d1cf9100e20188151ce23342487ccd51d1a106c7424815902a105c66648e58dfa148a470c3f3027a42b246fc4ff09f2141c4d7489792ce141c5484871912e141c43848dd91ba141c8bd48dd92ca13ec54948d591aa141c27c899091ab2d9c27d898e919729d427b8a728a5f14bc28284fb15ed23164ac84f712ad230e1c485a0917f18dc0c241b39f0a0ac410e81b28423392c10847e796721f9a41ec83d197d22f66fb8dca9177013465942118c6a084245ac8b509fa140c5c648b5a2322e52456d0af0cf10d7e1af8f6c91532a9c6dd8a38914f1fcc529489d89fe2d9244bc97509f225e244ac633071a1852449cdbb1415224632387af0e821eac38182b11f0a087412d816d197d22362398e6c91172c042818af491133fcc42081c2910f44944ec4885937a475410f8a4c90f7106466a4831906226723cdc60d0f351b861ac81bc89470de437040a381ca028a1fec0f510f50a76076829c871b18341fe431f8cfe0e3217bc4a305ed02d618f80b49107018c785439585aa0e521f4c5a707d12206079923280170734005487b839a464243bc5cf211d1bde70486f690e711b4753487189f62baa436ce7d1d0a105c74647fb979236521fec6130ff645821e8c3d100ba0ff2013c5d1004d129630a83d1094a44ca3f9c7af0e821eac34d82b50fe62fba431c2b51f05217e5d1811722f1216e4f6850313d5216689489dc832703240c947a18f4228cc27f8a2290ab275c27c89da908b066442a483d825242b2418c4f5133d203640689770a0625d2406c5050a0e2ba23dccd6f178213e45f1434196e2140c5b542118682149410847b5901a1ee23c6c78d0f6a2f423dcc7b9135120ae54d84ff155d204e7278af89023204459d85031689204627f84fd166d202640485010a0e2cea407c9950a0a140c4c9466d8cda289c2808954901b141428189a09013261c27f898a900b201459b8507131120162828503130d1fee28c86690f7d1fae5bc84ff16d5199630f86648fcf2d0c27c8b368fc745242cb85e30859048609083148fc3015c02d81c28fb300dc37e8da88f8f0fc43e347d78d0e3ae23e8c7d11446141c4ab47d18a0a140c4aa43a5874a40823e5c3f109860b4c3e3c54707e60e1a3e2c6190a9240f23e1c3f30a471b54425438d8c6e0e3429186768f833bd43d787410f4a1cac1b08819205e3e0a01ac03519691ee62838bc08f6f007405647b58a062faa0c9c35903261ec60ff80ad22f10d0624883408f5313dc2818a248f4313f42818a268f3f186c2458614891b13fc58643878c3612343834385870a0e1c070479b8c260c24265478f8a0628ba307c60f0982441a1cbc48b072d03061ba80c08a2f3d944618f828853145c21484ec872f186c1cb478d89fe13f45e0478b822a0c5a1bec37d01c1124e2498550836706cc13d477589a20caa3b7c9990ec314043b0475986d23aac3948ef10a121d646434761899a2eda3acc1870a751d4e27f8b3085e304a40de42cf8d0e003203ac369059e187c7f5848f185e1e943d187af113a073439587230e82114c19a82f11f0603cc03a47518bbe1784070423b807e08ea3a7c61b1d71144e29285128cf718cc33d47498e9210c42178d328e9339dc21c8d368dc30dfc39a86e08e731ce44ea4733801a43fc1de47178e4e45e2327c64f099e1c5c39887330e6d1ce611189be8e671ccc7da8a8709fe2a2a39bcba709fe2eda399cadf09fe2b62398cbb509fe2e9233dc5dd0cf51c5e266864e8d0714f47e780e080df1464037401980321a0a342c0190d09101600c8404872300641c84409803210221cac01907290bde00c82f683f700640fd451f8032147a2a8c0190aa11c5600c8f368e1700648ab4707803240b237ec01921491bee00c8fe48df3006463746f78032388a370c01922611b7e00c90f88db7006488546d980323fe236ac01920f51b4e00c8e048da3006470546bf80323f5a070c01901c100de00c8036891b006424645138c6a144a346c83d0309068e0d184f080970064840804b0049193e32784d3174116d62da85ee8c9f1a3c327868f0d1a) (ReplayFast.packedGroup 6 0xaf43ee80150c76151c30c87d11bba16442c5867505a22124407880d0a7222444b4433586ae36fa188ca3b002a006426a82df8a8e186432387a51dee2ea44098ba10f42212416288b51bc63b2c4f6846d152909ae8e181570f8a0842129c991106108ee81b836104ba2892108c3f307e223920fdc7b7005107461ac87b0829b408c3374105863a0b7a03ac4ab0a7900be24980370c26104c265402990be1c5a00cc0152386055c2a4801907e21f0a00cc02902ae3b8c5df85490fba173c00a86190c7e00642d8863b005e44547dc82bf00ea009c46683751132162c43c407581f601d45d19113114a172a017c0150fba18fc2d8863b0052055c2a48619005e009c16883750c2a12bc18a402f802a1f7431f80190b6218ec01481571dc62efc2a485cf0c3201d40fd835902ae070c1d980590f26255200cc02902ae2efc00c85490fba173c00a86190c7e02bc51d863b08f2041403a802f074e444c8a4858b098e0c42082cee30a92186401382d1134e185475881a0805f15240ab87dd0b9e186403a84df109200bc1ca8053238645641d981050f261d448a440758c760b441ba89a7113218542c584eb0b8900a600a863f063a137c00cc157003200542a483f323860fc429140198b9e18643eb868702ae1f7431f801906aa009c0ab8ee3224e144426440278a92173c2d88bbf13b2177c2f088cd04d2172a00cc5cf0c323b0a00ac805003200540138075029a08ec0e886470b9e091c0148655042222f2123c6810e9d05360e8823b0c8e00a41ac824704a61f040a68a6884a72c8427f8b26848f2d5427f8b4080531e943d58ef70e561a6c7b28f69025206f40c3909b04ba45242e885f10bde09ac014423b963213fc58e41d1957213fc55e407582ae470c1ab81d1047500a6531846d14c1009e2668019802a204440280150c7e17ac42d4015802a009c46280190fba18fc12380290b61006631f80150032201434485cf004e186445880748033201400c814f86b218642e7814e8033006400a8027118908ee1f983f1006e129c86f4019900a0054013801900eb188c32187a50e5608ec03a8526847727fc10bc4ff13f5006630c83590a92055c8e18199133e1adc369801911a612cc30a40158c7e173c3ee8157002a2bdc2d84015899a00520e8c549042d00562e788050c321f5c00a815707ba14b401381a70c4619043d28d6d0f5e1d043d187230f561d5c77b8d4d17162f3c6938faf0c4e3fac11d82b50bda10844df4015900a055c00a85cf0c321f5c8e181d10b09005626685cf100a186431186410f4a3bdc8e1815703a20054395802713fa01d43c788a880eb205c0158334802b186440285cf2386055c0e887d70c4619043d5869b00ea122c00a8fef0a321b6c2e885b4802b122c31186410f4a1cac01389d1002a279203ac5cf100a18643eb91c302ae074403a85cf0c321f5c2c240758c4619043d18eab004e44945638b01159e189403a41d18fae0d5c0cc899f1fde1adc368801903a20e42013c9511012188c402863f0fba091c2d889570c861e9477b8dbb04a628cc2a4802709fe13d454940278c722a2c54a80270b49094e40486230c861e9477b8dbb0f561d5c3d1895102ae18fc402895708f21f742d883dd048e149427f8253150d14963ee82470052055c1f983f10c722abc292875914ed255e2e786190fae26f2149c2930a06255a4a8c63f100a17ac40486230c861e9477b8dbb12a22a444abc4fd1529254631186430f4a3bdc6dd84ff0a062a7a2f5c5cf0c321f5c2f548099012255c0ab863f12a21f724dec7dd02ae254612384d1057a25424abc8090c7e20142f5c3270fba091c0ab82bd1dc62efc4a88ddd00a605fc83885eb12aa032c1ab82689013188c40285cf0c321f5c32184790fba091c40487ab0eae055c1ee84ff04a62b62404cadb15bd20164048805101226f431182c70c861e9477b8af912ae141c3e88de31521255e4048af90c46190c3d28ef714e6255a57cc6230c861e9477b89bd058e20248a385030fa2378c4b24af7846e1774319859b030a2332575c809133526f6404880c92a30cac68b8ddc929f141c4a8425388e610843ed825504a6385a1edc3db0e3d2026266894f101213346c248098c8e1e9477b8809137a25ac2838a94901336ec4044adb94ae4654576494f899a19b2378c507129d19ee2668688850f0a1c37845258a92470c30c86d3042e1a12117c4d11a2d00a630c8a230c661244292822f0cf60d0c014421785ae085a54eca2f09f228fa539c97712ce36ec4c44a45843a1e6251dc7dd0c7e16c2519c5891d8a21e2439cb99154e2f144398bae842f1f741238216946343c47284a25a2b64522205c1d7081527668a4887904d2037c46649a1837a070c02b89a08ce7276433944958c6e40ec24a831a944717748a446778c6e0c6c25a867688b3116c22c867893b30adc4ec422f8a9e17741178ed119c528761398f491c4927d64e08e1f138d09d61598274805300a48b9867a85270a4c54f49ed89fe13f454842c380ae0b0a462c8c51e3d17a634083810bd10c3e2a785dd061e3f9a4ecc2b31505225624585fb112908162e78249048e08124dec50109fe2592462c4f509fe289227dc8c509f61414518498f85660f1a36dc6db229125d65f683e717a5161682f867f224e07742c2493d998e263c49e46098922))) (q (q (ReplayFast.packedGroup 6 0xadc1598a7c8bcb0adc4b145e3856228722ebcff303851006200915f18e516d669a8c5f083234ca2d7c06300d2333a2d2cd7518e210646b940ef81de04fc36a878a8b1f46a448045859c7e113c7224561856e0ad44e4434ba1e221a41a545438a062fd2090c1210c2914fe2e787d68a73152400445258916186c6c18dc688bb017c01b440988ba1022291c5af010a2442272c5ab1c41131e15e85b31c410dfe1bf84c6899712bc81f44c791ce088447b418983123d9a05ac2d106ea0d5405a44ab8ca6196c1de448d827a1adc2544421981e13fc5ee43e788da1e12129c8df04a50dfe11188e8866f15644424311806a1012187c55905ed07ee0e881fb0e4d0bde114802885bf156417b8d8505be2ae4311824904323acc1ee880d049221c46c190ad09b63fdc09f42df8a0e0b7c17bc24904323eca16fc2df130625c431182f71b0a186c12482191ac625fc44a887085ef092410c85b512ed0b7e12482191dea1e943c1856107c63ecc4b9423ba33627020e7c7f314a906b644b85030a0a25920acc5cf02b1064e09b82f6831b073c272415981be163a025c1c7031900a60ac804b23320564025819310360a641bf824906b20afc7d280fb07f606b4014868106fe0d641688a310ced06b60ac86990095064e0ac824900960dfc340800c8097012c187801502b2092431f85dd0bca16ac8af8193035a131c19583a905be044c4624193861e056431f85e508420922025c01502b209240c9830f0ba21a0431f85e30bba1794246835d06f21cd4338804b066e0c4411d832a866f1aa442c83e70c863dac3d287ab02521cac34d86e113ea061c0f28337140108ee2d5823b07520c42025c35900963de4341448d8c7e1794210c3590d02003415f80fb17463de41db430f884200540ac82490c7e1f941c08379035a1234255832b061e131e00a863f06222312255c63f02b2005412484210fca06b42688ba8861f153c1878fe7233a4572246c1590c6a3442188c4010b560c447569182835b0de41c18029009a123484084cd0b6612c40d6448d81fa3f040e8801d221d0c462d58310884305643409002849309242108429899a1f42210c421099a12aa210c015099a1ed2209c61b1c0d0f9e16382c913cd0f662ee8708872b1774367439190d610a44bc4249872a00544d842398c462d2a060c31d01810566124815904723ed48cd89cc8473056457a848d02b20924266888b1f6a0f9a0acc2490472187c1c883d90e3605644e091a31fba29c429f8d9282b3133438d815909fe271a0accef50f4a1e0c11081590ac204a46d84395872a19b21ecc391093608e477a87ab0e061e943c1861f04920b9400a83d9082610844eb821f0fde1fa475a85430a8a0acc6ef85d91f12096c3fe823f083a010488186f48843216477a87a50f06187c10f87e91efa3ad429f863f15c616cc31d82b31bbe3dbc7c44413899a0e421ecca51099a13fc52b43918472092400a83910e3617ac38d85248723204c29182e50bfe3bd43d28783043e1fa43f7852d0f561c0c38685390566377c7148e6d1f12096c2eb87b31ff61f22124c01504920e4452443418bf20d043ca439197b62acc8ca864e86833bdc6f142498472005477a87a50e1a3bdc2098341084209241c883d88493005426682488843104c4ef8aef232a2b82124cef50f4a3bdc124858486830d043da4413898e2a8454b84cd0c4d0e4610e90a10fd6219412e8e28868313344d842498f7246dc1a090a115de140c57d4239847200541c882490842104a124c01504720e442d2882b0c5a132c7da87ab15ea1a6c124462d9f6a2c322d2c01504720e442d2871b0c5a2bb47068e6c8c5b0e4477a87a50f061c6c7be84ff15bd169600a8239072216948cd8a508b4b005411c839109fe1a547d98a5687230f642d28ef50f4a3bdc3168391152d18b677a87a51dee13fc34a8b071a9a2d42313c4ff15550f9e54d8503154d0926159859c847308e400a84cd0bfe28e44e68a49145e27dc4f283e7049206ee0dd86ba8bff16142f5871b110d17ae4e08503138516165148503146908e626682388a4f25bc2838a9a847308e400a85a50c5a17ac29387ef0b0a0f9c7da8af48bd729b454d8aa70c4616d61f38eb28b4b2c4c5ab8a45156516167da8b008a4f1e1c3d584cb8c863ed45614239899a005477a87a50f06132c293871b04721fba29cc21f0e1a10ec159827a847308e47878ae884733df411c45279dea1e9477b83910a0626b46dd8afa8997132c292d19b0a47294c2818a5089972a84263c503152d12ae8cd880c884317fc38d8858882727345248fb513c90f6652083a789fe28a21cad19b1b090e465778dbb16790c8e4af850714a10c462008910847708ec8c1811305bf01340be8ba2849327345248d4f13c908ee8b3824922be100400f8031001a194c2e44019a38a0f6200aca3b003200542a391c30f96055a013c32309161c1a00cc63f062228ec00c85cf02ae2bdc26f40199476006400a82df003228ec18885cf02ae18fc32387a5002a1f7430c9137065e0e441ca83a7004e1eac34d872b1a2e0af42a388490a2a0b142098ddd13fa08ec3c78872882716443cd43a78826140c5c883a688272e0453e8a09232a2e221d3c50312462b340388b58872b18ec168835720d2197402c905c8723006431f83111476173c19781571a2e) (ReplayFast.packedGroup 6 0xab47914033820232cc07e8d2b0076038c01981a51c8a0ac43fb80a300f6103625a82e081470ac471f8451034a39140818e33050a0404659806301fa34ac0478de701c61a84051877f038e3742158c1a503d312c472241a58066040c71982850ba20404659806301fa34ac01d808f1bce038c22981cd11721ae43bf8f450d4a1abc37180750fee069444181e91aca06bc64582b103e107a66f381cd01fa34ac04781011966114c07181031c660a14019806311721a942e88f4500ea1fdc0d281e9018a310402d84b91b4212b425b862f1d9a041c7828036834b0404053c4b905c101d6659843f05c212e403a8e3e81471a8c35786a1006638f40818e33050a0404659806301fa34ac01d808f1bce038c20688810efe38ec0e48da1023a029c2198e4109d2453c0d281a701460d1c71840a7814e029413681a721b238c2206c451089a38fc4508e4083d3023c65980630efe1c4c35c86af007638cc6ee8e1303d2220a019cde700660f6e0e6815f8392391425a8da080670f6c71f8451020638cc14285d1020232cc03180fd1a5600ec0478de701c6032445c86a50066220c01e816505c20de46b2815f05f900ce0808cb3020638cc06290411bba15b402f83f90066264c2d643db820638cc1428101196603f4695803b011e379c07180cd018a31041e58ed9096212e42568e451b420b8422981cd110618bc6ee81071d9a11721d7ccb31c86252c20e8ebf1c790de66f38cb305c205b47ff8d64869f30c432e43298ba20f1a149c21d223909461288e4d06f2204a128c2930f42094410e881284a3204c1498251116a1e841588ba913360d3c40883af0652145c7348f6517aa0f0e1ae871f18e61a6c2e88e7a875f0d5c16881990b0e0d441ae825d0bc50d3e1498251116a1e841588ba9133636ec5f490290e3e0ca41ae871106ae0664797834e86f32ea4149899b0c7e3ed41d7878d0f4a005477b821905c63d940948d53065109461288379061e20443c683c300290de614987a104a218fc01183af06521e9477b90a11025094640982511c9a266c1ac85cf10fd09463c6899b06b2094443f8e4c84a3194c1498ba913360d64128802303321b6c2b3881106ba0de42848bd51de21eec77b8dbb0f41094614982230652079412887a10dfe1e5415985f504b610745d043c384321e6440943af8c8e39321c3d19b13fd0dd63ed83558a663e02194c32913562da2194c4fd11390ba611482bd1c410b3610e82b10f2a1e5c3ce870d1dee1c043a0827b1bc60b8c12d8e251f0a0b340b681cb05d213f419443198daa0c621a5c2b31b7608741ed42a397ba0a8c2a142c18c3214fa151c4cd0841099623c84d907e908060769018833b15b41fa419b8b160a8c8734161945a2bcc10e8a9882a30f0c21982011e6a029209ccad3056a295a093c09320a9044e331813880eb410c2068e7f0af638f2011c02310ca099c03a81130a9218f430c835505a20d2c88f89a706ea054418d861503b61bd44248ea90fc228ea089c2f7004701d405a80230c3216ac082c229187e03060ce8b1080470d54432826705a201d41a58d6b06ea18f40a8831b02c2008c2dc812680470dd41aa886504ce0b4403a834b0c7a0c6c0b081511ad6008c2e1812680470d54432826705a201d41a581051ad60ebc11583750c7a0c6c060816102a2049c4d3837506aa219413382d100ea0d2c31e831b19c2054488f80b505ca152416085bf0b5608a45d4813d0bae25f423c84b90226008a060c37506aa219413382d100ea0d2c31e831b109212442e184b509d901d616883751bca01d4060861905ed030603a819b01820bdc2a7886504ce0b4488f89a706ea0d5443c88770b16469c67084930fc200a203ac0b5018201d43438bfe8343001c0e1407586aa0dd44d3870b033603042a7863b10ca099c168911f016a01d467081a103c63aa418d801d006618541c386570262420c2c58c3080eb0d541ba89a70a9e18ec432826504ce0b4405a819509d60b3c00382bf0206070c26687892056055c03a83e10b66314430a44eb8182153c168884b1751066e432826506ea0d540cd82bf07720b442a780c110961a1c5d4419d8e0e2afc6d18a5a833721942dd80c10a9e18ec16880cd033619448828614833721944d3837506aa197430d819b019a0d5400680070386348c216419b819a03240d08033085903068cc854f0c76219416889a706ea02d48db879f033a066c2e086c309d61c9430a82290ca2092406081310286308461286490e0d066e24889a7033618ec168854f0f3e46dc4328265223e0dd41aa80b509da1c9430a8651045203040a183b9000e1afc1248131184230ac61680050e0e10c47ce470b9f4a0ee2383ca47157e2ac237ac6190fb11b866738f688db70d3c1a685bb239d1b4610c80288d77086400a46a9856608d47b88dba8683263c1a08e7a8ac3158450782b315011a665738f6516c50db65dd8b8506c22d82186c20906190ae630a8ecd02461c2a03fc0ed00fd093e034809508923d1a0f4c0f304e23f8c0f482b883fb07f41b6824f23611a260e181bf022e459219bc33723aa2b5410e8a80847708ec6c68a5084773ed411d41598b2e056476f44139a86104a12fc4391d8e097a33bc0e90bf918b681190c28883110421787b28c4f1b243a5844f19520f7a2ffc04100f646b40768dea8bd7)) (q (ReplayFast.packedGroup 6 0x12c1408283020e042c24d8e3b1aca044c027814084c307b407f8e330066390c01f8e3f0bda39240ce8e4683db00fc71f800303da379a10ac2150d61097e3b482159e8a11920f6ccb30066035472141e99ba245dc72041d78066390c001803f1c7e03e46598de701ab12d414e8da0807f12c4001c03f000501e603c83fe807f39140198e43001f14c46f340039c8a000c71f800f1a56379c01f808f00d200cc72184450116038c0e681d700163d1c35c8765017a3d0423b8cb3086210e407f8e411c7a38cc02980d51c8d075e01f80331c8611140458111196603fc719827f1c62075c3b48f450561075e04580331c86038c23b8431042904460e680331c86111404580e3019a02f43b4877308ee10c421c8e411c7a329c46640bd80e6022c0198e431e8a1a9421f816505c205b46b2811508ca017617e8e3c807f00cc72184450116038c01f8e41078a10c423b83b10ecd00fe72483d51c6603fc034803f1bce07340198e43088a022c07180cd0baa176412f8e3d00ba1dcc287807589c2233202ec08b1e8a484201fccb31bce073404780331c86111404580e300163d1c3508f45087e05b46b2807500ba129c21e400f800638fc722800f1c8203e465980331c86391405e803f1c7902f622087670eba119a01fce41078a379c0e680fb1c6601a40198e43088a022c071803f1c6207b42fe403f80b2390407d80f90066390c05e803f0aa615b443b403f9966377401f8e12817b0f140198e43088a022c40040a78b823922007cde7039a03ec71980690066390c22280e30bda391c72485c11c6209fc2fe800f1e8a029a007c0fb1c6601a4071800f07821ae471e8f4100b20352053c08b0066390c22284068007391400181111c82029c69580fb0179029e7228003022239040538cb301fe02f6719828504fe07a472440a78222390405e80331c86111405386a10ee23cfa053c0730116029a088c0331c86111404581d70ed21d9c352875d022238cc07d80ff1a5632cc053c0a7087d04461428e471c9200cc721811108ce38f20ebc08b0066390c0718477086210bc6958e3d01f638cc1428260800700cc7218e45028e34ac07c80fb196638cc00185ed03ae39247238e410222110471e40039966379c0198e430116038c05380630ed21d94352800b000601ea0ebcec50066390c62085ed1c92391c2c485bd0c120f920a3c0331c863914222808b01c6023c25c8da100ca075c0a342619c92044472341478efe030c3b284e108ee10c40a3415f8bda3922045c08b1c8d051e7628e408117057c0198e43019a022c08885891c7a0ebc1ff80ff01f239043a48e331a56379c05186ad0e86119a045c15f0066390c07180cd1882392422382611c8a099471e8ebf079615742c1858d0972368403281d7011632cc1ed8e3301f634ac6f382e1011e14c42108d65094e017481183f9028e38ec0d38291040110860d78f1b0ad10fe606480cb018a1b4c36a838e87b739241eac0330bda390a045c0331c86111c07180ff01f238cc6958de7050a023c34b808a84cb00cc721841d196603fc2f68e3284c312c40afc0331c86038c4a58e3f01fe03e40348443082e38cc6958de71c7a391c047808b0d5a1abc0ce8e49050a1ae4005815e833b03fc71980690066390c2218de701f234ac04586ad0e861c143578053033a09843488e4084c303fc7198de701f234ac04780e30b8238c413f82610d72384c0e48f5902f23682130c70504c106760198e430862390406ac3cd0b820fe4718856d04c2384a045c053014610c472083cd01160fdc2538d64814712142b18e131aca05fc7ac408b87f207e42b68e128067038c08180fd020238cc6958cb30076028c04580d500f615fc709904100661fdc2b682650b6500ce0198e49020638cc0808cb301fa34ac051808b0afe41046f383db01aa384c62084b10222162424f8e451c7a12e425b83ff0b620efc1ea8da11c82133c26b8433089618b42128d6511821d7a045c0a3006639240808de701fa34ac0818e3301c61a8435186a50e861abc04583db089235942108e45033a113471e8e470b12127c1ff83bf1c8210cc2258424889b129c1e59132833b32cc031808f0fee161425388810cee391c71d8e31033a384c7f181a703563b8c86c8dd0884314dc23c41e98b8238c2045cde707b610842268e41011607a2226c0e3020638cc07e8d2b1bce04040198e4901460f6c2248d6508421a8c35780cd018a31041e983ff093e3b642568593208a0464475840509a2384c50b85051fc5022e6f383db01c6040c71980fd1a56040465980a30892359435386e90d42018c064808b050609fc71d8e31089a07c40d381ab1ba2045c86b444d82060abc71944498d4e1ba435186af035e40c42b144219c7e1a9c37486a10d92028c0198e49020232cc0318de701fa34ac0818e3301c6108422485851c8214dc25a8da11ffa3d446e8810708f61b0c33881a71fa238ea210c6a10e961a9433b8e310563454c10ac5c11c81028e0808cb300c603f4695803b011e379c0818e3301920314620816505c205b41bc8d65022a12e425a84af097638fc2c28e45039a0ac405186a10d4a1d2c44086772086101c71d8e311c7a0efc265821500ba00da158c1011966379c170816502da359425c8115034b0bf43fb40a380c6040408180e3018a01f46ee8405077e) (ReplayFast.packedGroup 6 0x3592019c0011e49002e0018cb302ca002c7218001021a38f425c8f5901b238fc7f98e131c6634ac13882248017000c659816522d5000e03982e10972000c039840d02da359417081650066078406d80cf1c8a073408a80ed05fa01cc3fb8e3d0b0a38fc08a8c41095e12ec0058d2b00aa11d2019c03f00e610342c28e3f000605b46b282e1022a03b40b2800118820de431e84af210a00cc695809700aa154437e8ef905fa133c71e87f70082410c3aa86ab00fa0c4429140339ba2161471f8e45039a03b40d5803b022a0244031800105fa011471e904302a21d347a280331c8100fe039840d0b0a000c72281cd02da3594170811501da018c0b280010132076c8888353008e34ac047803f034e07ac670819f21b213841c28e310186143414587451c921dac7f684611c86252c720843108ed011e0db81d4807f38fc08a803b007e390417e80451c7a454c21987f0807f023c0ed811500c6000417e80451c7a410c3a68f4500671abc7a38c8f04fa1c54721400380e6103472281cd02da3594170811501da018c0b280031a56023c01f830705fa38f402284b91c7e16140238e45039a03b4019404784fa3d1c7a29042808b045417e807309721fda01fc0031a5601cc2068e45039a05b46b282e1022a03b40b28379200212e406d8e3f0b0a0694019c05d001738ec04780630002410c7a28f4705060afc719400380e6103472281cd02da3594170811501da018c0008055000607840ed8dd1097202ac2c28e3f012238ec02a8097034e002c1098037077e00cc2038f451e8e0a0c86d8e32806734fc4a5400b9c7e38c464e922f00263d14203894b211a1fda001c055012e184420682e1022a05941bc830705a20b4c18c84b91c76052409f8145077e38fc2c28dd1094e064c04887f7080e3d149178f471c620a440534001818a0324001860d1bce000469580f91966002c0d3803302ca05b41bc8d6500aa03ba019c0011a5603e465980fb1c66011c7228de70066390c04580e3008a00fc718404580c60734298844508fe17f437486a503ee0adc03f403f800234ac07c8cb300c603ec71980471c8a379c0e680331c8614c422280030c22183430980e30196310410982690d660d0c6e88e3b01220e7478c400b800234ac07d8e3301f232cc0238e451bce07340198e43088a022c071800b0dce1ba4352847f1c62391c01f85ff230201ec71e8e130072156a01fc003000234ac07c8cb301f638cc0198e43008e39142228de7039a002c374847f1c62084c06480cb02ca0de416882688017000469580a301f638cc07c80471c8a379c0e680331c8614c400180e301920ff40f9839d02ca38ec18383788003011c7228de7039a00cc7218531088a022c071808f01aa11dc3b387650ed61abc374803f07fa07cc05281650002011401d800b1c2632cc76d8e33055202a201fc1071aca379c05e80c9034e06ac01f40d58066390c21c80d51c79041e0198e43008e39146f38531088a022c0718043035e044471e80d51e76029206ac0bd0066390c0668431119a390205ec0470006184c27084ef01aa069c0198e43008e391422280030192048c334819f1c760d2416881d91c6202f469580f901f632cc7198de708fe14c41ce86e9126e05941bc40bd800603540d386691c76048c064819f06920a2471880471c8a07640198e43088a038c0838e3301fe379c659853100c6051c91780bd1c7d041e00180d5034e048c064819f069238c404986691c760a240238e4503b200cc72180e3054e09b40838cb31bce14c4085839d035e07dc6b28165009e0e2a083c0331c86011c72284450006184430686130116038c620807300c600ec7d4857902e237747208439057238f206acde70066390c0238e45088a000c07180c90a6207340838e3b01aa368428687730eee1b34375856903e6359402582e0822310e479d8c8e820f011c72281cd0066390c29881071a56038c08581f307fa0e7471980ff19660b8425c81111c7d042e0238e45039a00cc7218531011e111404580e30dc61bac3b8876d0a1e11dc33084311c9239042e08289028e1dfc0348e3e820f00cc72180471c8a111400180e3019203ec7198de70a62073405180d51c760e741fe86e30ee2143206ac11f039a0c1c0b1850d02ca1ddc37581f2814700cc72180471c8a379c29880fb1c6603e4659808b01c603346d082e105361b9c37186a50c4e17fc0518e3f0bda38f475f85891c91012e0bf8840808f00cc721804b1c7a041c0238cb3235a1a843a5846501a9041e206804781aa012c71e80f9008e34aa025c0331c86012c22180d5896238fa051ccb3011610fc03f8d2b01f64112025c0331c86028c25884b51b420354659804b1bcd035606a8e3f0006183404580e3019a032c07f8e331bce07240e282851c9219c40ce903881ab059468b8165000632cc0b48d6502320bf2051cde71c76022c07181cb014632cc07f8e33050612c425a8e3f1b4207140b28d16814700cc721804b8962035471f403f83c63742001c003007e38fc0eb8d2b03da098471e80478066390c07f8e3302be01a40198e43088610e40258e3b0116038c02387cd0a5a097c23b404b9bce03fc719808f11021ab405140478066390c21c83c1088601a404584e1008e374427484231c81011e02380331c8610e46f380ff1c66022c07181ab0de6)))) (q (q (q (ReplayFast.packedGroup 6 0x11c6554053807a00fc021804904520af41978e1b00970adc7d98a4c80933ecc4db4043807e00f419b8043056a012434a84cd2326140c11d4049866e010c15a803f0b6613f48c984d1065e0dfc0f78e00808700f43ed8337057a010c1aa86948087135402140478aee111c0788e15235a387435085911e4e0f24708404591fe243410e88f2807f158415e803f00870cbc021403f8ac20af401f80438b66398a01fc1650ac200f432387af0e8200fc19b83a3057a0c9c17285b3030205ec0c18d711b5633243c880ed0d9a1b9c3ed81b10a660a6a01fc5610452131a01ec67304520304263403b8a32061415287be80673664656816b1bc1003e340884e8017196c32984ab20e60eda001c4d304a100066f3803b008634ac00080631175000601f803b1c8614c407a800f1c82112c0e680950006002c80c81a7000200ec0218d2b0066424471e400b8016368401e84b90076010c6958e3f008a17cc4a54045801e39041e28f450076157c721403d8076010c69580331c7a016401f8e430a6203d40e6800300021b9c43e81f2801709f401d803f1c8614c407a81cd0006000401e8e3300161b343738f128017002c2b48d64807b002c6b28109007e00ec721853101ea073400182af03ee1b9c36683de806700ec0218d2b007e390c298800f1c82000c01988ba8077017471e803f001e39040058d65007a34ac21985630d621abc366804b007638fa01ec03d00ba00fc0e6800f1c82002c6b280471c7e011412780530d9a01243fb4047807a003c720803f0896073404a84b90076368476a8065008e3f6a029c03d007e07340078e41008a472c127404b807a003c720803f0896073404a8069008a1ae2024c5f30095011e07688ba807b02cc0058d6500ba38f4024800f1c82000c01e8da100a632cc25c8e3f0fee011a029c03d1b42014c0fa8e3280a70004141827f050a38ec7188e4901363fb201ec00f1c82002c6b28569007a32cc02a8052807b3b5435386cd0dce02cc13e800b1aca017471e8049007e0734001800100e601ec01e87f708ae1204296807f03ed017601f81cd00163594001805d010636842b486cd1daa1b9c353809704fa02cc0f8839b1e0632cc03e803c81073c0c0418dd10116025e0078e411e0632cc031805d007e112c0e68095000608042968478811704740ed80990016000413e80e108b639241428291051638cc71d8e3120ca43641ac81a0810732cc076800b1aca018c02e800f1c8200fc22581cd012a000c271866b03521b7436b8fdb0dc609f40f8807f873601f615590651c6501760058d65034e06bc2078d2a807f3914258803f00ba010c029894a80bb39140008ec880a70134695403f807e3912021c00b1aca06bc021404581ce03b445d8d2a807f12c471f800f1c82002c6b284b522a6014c6d0400f801e34ac6f3800b1aca06bc0228042801f01147218de7001e38f40058d65007e12c425a8e3f1b42110c20b904300a73b5c2b4403f9bce011472180f5001e38f40018e45039a14c402981f3034e15f465991ad007e1a82029c6e3007f003c71e874b0d92119403e8e3e801f00fc0078d2a808f3f2c03d40439c8603ac0058d650086000c0238cb300a6390421890c700ba1ac44a586cd00fb12c401d8e4480a7003c029404780a6390c0058d651a2e379c0bc8da1008e03ac021807c80a7390c71e8003191232cc03f80531c7d01fe10a8c8e80fb10c42b490870149014e0058d650086000c25884b91c8a368401d81090d961abc3628c8f026a38f424d80532039011e0078e408077002c6b28003097200ea01fc059079a000c468876309a246d401f400f801e011c0228e42808f011c659822f00fd011e03e8e3f0106368425a8e451bce002c6b281af0a62011a041c29d1bcd01fe1e6805307ed01f61e684691296014c3bd8d16801f12c472280011d8a138400791b31c85003e0058d650006111425c8da1001e102a02ac00b1aca15a436586af086a158a025c5691b41011622a800108f901062708eba807745546d04033a35a3e8c220400b807600cc26a800a806700ec2968003034e01146958055036e379c6e881c7009638f40208e4301ea07cc37386a5235a32cc0bf80328083012c71e80451a56379c0db8dd1038e00ec0d3852d000600040c78cb3008203b40f986e70d4a01f403d404b808a34ac02a8fc1008a34ac6f381b71ba2071c04881a7007614b40018e4301ea07cc37386a5089a38fc03484432032012c659894b00fe46041568e13058638ca022c03b008a38f40418dd1022e135417e404781ca000c21f80470d4e391437486c08107379c0258cb3008a38f404f803b0a5a000c0c383ad037e1b9c32a86a50d9a10fc041803b000614dc1818e4502ea368408783de810714f4258894a808b01140738de6808b00ec00080451b42118c1ee81a70a5a000c0008cb31912390c6f3829b0dce1a9421f807da1a61fda022c03b034e14b4001800102ea12d472280831966379c0e681f30dce1a94022843e80bb10fc0728f8c808f03d4001843f0d461a9c35786e9218e0eb40f4403b8076094201fc2e71c8500ee23c8e430076134423c8e43094e38f401f849b000600047d38cb3008246b435186ef07de1564327403f800210742318cb28077129c21b8e3c801713340a140039bce059400080031966002c6d081671f4e) (ReplayFast.packedGroup 6 0x4b62ac803c824f0dec1be409b8136027406880d31b9d048e2668478823f14a449a411d8b8e40442e5411b899a094a08ccc230cb9045e0dd8d4e822b14b43364059920a01644c4812f12e1044e1608250822303d41598e9281cb36942bd8dbc818f270415a8a06816b3d9403040a7923613fc03084cd0a062472051c2b70b39020e1f183e680d7025c035892f0106027c8cd810c810701ac49786bb021a01ac49780790e1e173c04187210f5e215c77a892d1262468412e8e2911f5020e035892f0f3224547b282dd123217e4011892101b623ea03ccee70f4e428c16e406b80d601e42e7887f06b2044203cc06b11f601e448a80b51232025c164809f0446079416e87950e3e1e1c041810c80f30b9404b8617021a23ec354821d1b760acc496871f0f0e1c4434d827304ba020c04f85cf0b4e45a403c859681070acc3f785f5086e249a035c921012e01ac163808312620d9c08691e511f5020e035864f0a9a24b417280a7021901ae04b8921122a23ec03580e50c9e15242a6810d0106246485083c31cd1020e32a863106ae34f41c480c71afe028c63a808281cb01ac04b80e512320d5c088c8db0a0e249a035c92111f62454318809700d624c4072891905a20434088809f0b9e044c49685d31cf60b3468e84ff1255044e2e785490c2e169c8b4808b10ee3e446ac89291a3a13d44954111843a0af415a8559045215d417440e581ca24c2035c6170c9e19f4035410f8a5a0942086c10d099a23bc28188ec821b23c427f88ec8217188c17941078c46263a017c639005d009e30d80268207134412840f581ea026407740f589a603be50f80ef0432005439c809e81df275450f8a1501de28147d9809f09fe13e450d8a190076288430f80db137d03be50a895301de027c50a82c109fe286a077c30f143d039647d8921052623aa070cb85056a2a3206bc0d7013d037e30f80da81af035c595850309a22cb206bcb35122a035c599861f0c861e9477b80151656086406f8d511309037e10c8f65162e0d5c27c82e305ba2cbc09482c50332155c7c9835081af2cac2698752813f1a3c26687308087010c04c8b0a80f30fa477780788087027c06b8b0700862c246b182190491035e04f897b00862c243108a570c861e943868aed002a028410c8e0f04f5027e0218b09013e094406b80431612188452b85cf002a091c10c8ad301b7190c3d287ab0e1a1a6c06ccea100562fba06bc0431612188452b8b0d0ba6036204fc0d7160d010e52b8043160e027c55e830f0c462b4c06d8b0d06ce38da06dc65f00862c1c04f830f15a62bb455e862314ae15dc4268851027238dc3fe83c706c60d9423584712269027e021863f160e027c01e404394ae036c586861f0c861eac34d8adf13ba0acc8cb8aec801f1774319800f0085036e2e791a104ba18cc52b825101b60054123821915a63a8466d870e81b709446cd8525002903664c789dc813f2c2c2ac8d9d01b22c2431d809f04a103665838b0b01af1a546b140d58a92173c01083f30fc6055c76f89330187037c216406d85660ad4509406184a201b42678b7d0d762b242678b7d16be27fc03080c316f629dc15986210c821e9477b8a771bc60b143d5870304ae096c1198077123e03541768b5a81ab247c31086410f4a3bdc6f182c502b5030e2678b7d0c8e1e9477b8ac9099e2df40368547002a0864030863b05ba0b143cf912080c3133c5be806d163a188c32087a51dee018400a40bd856e465a036c09900da2df2059c0770b3d01b6564838716f1018610c8d4d1591014e78b8a108077146433f806109aa01b4897831f0fda18dc01d85fb0b42146433f8d3d0166014c28983210d061964265406d8a3201b2059c51908aa116c34640538a3244bc8c280c3016602f40a184dd00a502f6288853a80a702cc06a80c3225e146402991850cfe136c2c087ad1a7e055c12481a30b520f842db8c5106b502ce06180530bf60e3405986050c16122c252814309ba046c05e40b38bf6030c1c680b30c2e18ac30a40b381aa146427685b70186230c02985fb230a02cc26d866f0079035628c80530cfe328c45f81850cf2182c8b090af229200f2061c635225e063c28c8185092213b48b081b907fe10ac2db8fef1a3a035c30c85a92266193c60d8c530832314205ec157007901be075811080ab04c416f886080a7146433f806100a601bc2894053a25e146433f8055059e1efc33c82990206014a02ac7ed07020d6402a867f0a320e0c341912f0946040c0128181104e02ce28c83d900d9015628c882700de19fc06f80cd01ba44bc22a845908b601540d140ab899e000a053c325080208d400040a38cfa35fc1c482d1092902662678250812f241c04b8098813f0e5c014409789fe025a04cc5031211025e266890a812b016c8bf408b8ae215ca041c24b21e235ea03fc3771d0d01f631e911680f729ac4e789b9044627ca039c64914922acc10e8b12808b0dfc02240658182389a02ec5cf10b90166096812b157501561c781fb00a7182c1c8404b9fe61a22024c447024d010e34086190bba17a403086330085011e343874e8087173c51184bd0ce900fe89e8cd6807b08a401e803f0086011c7da84c7056a0acc4e94047808600fc01e8229057a012402981650096386c2728e21064e0b9424387db0bee15140c18eb3078e)) (q (ReplayFast.packedGroup 6 0x44408f412599d612fc6f6411f8ce62a0c31d82d106260d741cf873f0d36465c54c4111907e398c31d8619048216440848e1b02ae1f1c552850302c1042684987d5016224fa073c673057a039c10e82410b22386c85d87d5127d039e339803d057a039c2bb85b11cc5039e30c82d10546151c6af82d1210901be037809f95ca027c54640b9873e2e1204fc63b004603d415e8111043a386c05c85a7170a027c2e880e704ba4522073c21d1d42178c387835d0e02226411990bc813f0494732835d03362262037c02301ce027c08480e7013e008c07a80b9057a044408f8a8f170e0d0410e8e1b00f20dd42b6870f0e7a1e5c72d81d303663a9c223806e823f008c77a87a50f561ebc38687030e82047c1ae8f6d072629e42e8808d811a452208fc63b113208cc35d825682132b9c5658a4f0c3e040635d80da81cf18fc011812c81c7293c34c881914dd032e8a485b28177375472a83331cb102e615e81111cc5024e6ec8dd70832324a048ce7d10f63a12047c24d1d46083c250402d805a3a82044c3571fdd02160428088811b09746be408981562ec43278a8917060ad4044821901b60dd405c408981562ec400a864e810b013456e80ab1762193c0428b5d01121aec164899705ba1c8428087af0172190a044c14f0c9d021632780818c321a0402e406b9eca1e6458d40698d761e62027ce831cbe29fa026cbb3147e02ac604804d180a466c582404d8156302432387a51dee013402782191a9a2c12026c0ab181201a40268a3a80d32c145a780ab1812191c3d28ef704323d945bb8023147e02ac60486470f561c0c10c8069128601dc12d82b7173901a651f80ab1812191c3d28ef7160a08647b28b77009a301c5a78023173a0adc51f80ab1812191c3d5870304ae08cc5a787a51dee3d945bb82d10c42056a027c0ab002a3022026cb4f0aee02ac604804f009a0052027cb9d160a28fc15b80ab1812191c3d787410f561c0c3d28ef71c6a3db40e586bb04ae3d94101828d06e60eec11f404d843202ac60486470f4a3bdc5828f6500462dda00bc04f02fe005c02780811c0203fc0268d391af2021464586b10d9a05e42b48db4809f013c00b8e0101fe398c06680cb009a34e462680871eb2210400f80211c4e35e420a81f90aee1ac40fe86cd000215a41228db5061213042ca404f802e380407f8e6302023a34071804d1a723a140348443009e021c7ac88411a2e00e47138d791cfa256443682710d2601ac07a806f055a079a027c027002e02040b281011d1a110c0348e0101fe398c071804d1a7205e40bf8db51af207240278e8f010a02348448c8b07360e7417286ad1ce61dfc63b82851d2102167318d3904e21f3c7c88e26809f07242988420802f009c0268d390112021479c8165009e389c6bc80171d1e0244742844f011e1ac437381791b6a192c70086930212039c0fc81f11e2a398c1cd827d0575024600b8e8f010a013c6bc8089009a34e40bc8db50c963804073816509aa108429890271d19005e0268085009e005c3498d78802f005c2588e84802f005c8a58e8c811f0594366817922aa36d200bc02720e239f41e08069010a013c6bc8f391c4e00e4044804d1a7210e464784170d6203d43a383eb02f236d410d8109002d02360b2804d02fe34e486786e51af1020e4c6895d0d5225b203fc359032201fc0de90db037d011e49a80831292173c0234083926a1564480858f021a0acc041892e808f0234492850709fe140c4718945008e24ea046c08d1282023c27b893a811f02344a084f5099a2512046c08d129a00ec08f408d811e02340538be7023d023e47189a30a0a133449d408d91ea24d41b082b71eda1cfc34d919700d5019e57989810142296a031c06700c60962013c0270f4a058a013c0270e1a051c0478093213e207a013c17501223bdc386808f0126009c046821905c604a4856827901750236013814101221c340478093002a09240468149182a02ee41684f9106902361ab808d215a06644cf813d026e1b4c35e8036804f051c0a080910e1a0e6c046808f01260f740af801504920d5c0a28c15105a02ec27c833b106a13fc2a78199133e233c41c86b70da6009c88d803b1089057e77b870d0432082c6a68d9302f620820a4c89b09f222da048c091105a023c0a48146828b1c340a3808f0126057a048c0910289057e84f883a828b140c38681411156005410c817b105d0246281809102be0942048c5030e56051c048808f01260ce443781450a0e1fd46a9882f02523364423415f916600ec0a241478282191c0a3815f02e105ee047809304f105c60a0830f02e220ec41080150f4a3bdc10c8d4d103d05c60b88141061e1e94386808f012609e410c817b03021c34049808f04f208643958c5d02820c3c77b8249002a0d6443388751dda066417841818282005445b417b828213e400a889a82e3050418787a510a6200c38681410d7605c20afc1470f4a1c34047809302f6200c0af881e82f71e9401181758e5631743868807104a08740b8406189fe01820b8c08f012609d20a3c8431052023c04981630f4a1c340a3827882c7191c0a0415f856609da0a8c03b04a10506055889f015605042668503115d04ee09d82508293024c386909e828f0874405414589f2228a0a0c099118e13fc44f413f8ab20c3c09cc63f0079) (ReplayFast.packedGroup 6 0x30419b807b00d63f1c03983671891002630086070c2e002414b8295222d002683286ed0c2e186430d80530b66315460d841d07ea3142003c6190c2e16ac00386190c2e0412003c0890c3601ac32387ab0d361e943018657222a00240388007183e02e429690f118860a9c2f885f501ae02a452c89e1043e027a054c0eb088e0a3c0f285050a0602a435886ad0d6a3d543ad876d0bb611dc30f8ca50442346a06bc61b00d62fdc57e871b154502e630d825080e3022415386190c8e1eac34d8071181616745eb40718112186c30c8bf100e214144da40718c32186c0358c130c3e2fc458784d5128e01c427b8b7f17ce300a044c6030c3601ac32b9115001202242e08c5921e2310c2bd83ff18a5027e61f80998c3208a2044c6210c06195c15383290b8901f60608c2080ab015408c402781da05b4013405380a6026426980538c9e022402986470f561a6c3d2870d002a086407a802b9cf600ac714406f843a01ba029c0890d7602242a48053149e027c547861f01ea191c3d787410f4a3bdc16e80e3058a008c53c80f71eda08cc03e409f8112191c3d28ef700d6104c00a4053811202e406b809f0c46040404480b901ae027c31180e500d6190c3d187af1d56293c5478caf00a5039626680d6813f156404f84cd00d5035e05c808901ae2cc453082b506e9035e04480150432188c05c80db0112005410c8799149d02e607780890ab2035c05c80e500d22b2a072c089149e0386368879881af027c02e8b1e8173041c24785d10f4a45243868ef704ba36ec71486d11595022657280b9025202240708a8d01ca2e9c06b899901122e1427f84f9176e2ec46a9803b16c2145c5dd40b9811203845468ba701ae266471582e309fe13e438f8ef7176e2ec4388873b007609cc05c836d04ba0d7431440e5843a03ba06bc5050ec22eb2044c0891332035c044876e81af14145d640898e6e0b04327407d86ba01f201cc5cf0a9218fc51d85b10071021616b86bc80db267c369868480d70944036803b00ba18d406b80e902a6190c3d28ef701120214073806b01ca3532073c67f007603ca044c67f00762c943f98a6680d700ec044805d02a6190c3d28ef700d615643d787410f461c8c39582ef0266042453a8a7f06be039a084c7a51dee00ec33f87f3112503a627b8085a0be0d7406b83d90cfe017431a808516921cbc32187a50f4603a43f984d51dee1c8c53288fd1dda059c08540898c32173c04440d79f86042406b86470f4a3bdc01d80150432003c7b288ca8213191c33f803b00ba18d407484f701e7073c56840e98c6a229c00140d780ba04e2036c03b0a5e01b4124821900763f0c06b406d8076191c3d28ef7049208640368d6c81cf44ec16582871dd103963dc850309ee088c54940d78f321f9a05fc2c7005902060728dc280cb08a4032405d8c6a0bdc30c805d0d02005404080bf0b9e1524499845f00323b1430a915d061a325205fd1cd00ba094c02e82f7002a02041ac8d491e0a424c06b8827017e09440e088e481af035c02e808105ee005484983590276268206bc05d05ee0054040909306b218d430c863f06560fec8878251038212246e3408181020bda063cf91023902d61ac86810e65017617b8151002a1864340805d0d0202d4856856f0e9e131205ac4d1016a129c20f40b59b061a042b5856d0e9e45fc85640b184320362052c0b50085027e06b8ab68127010c27f8af0811b27847b28a0280a7344c63c845306ce0b1c3a087210d3a0e7c1d08d4d1dca03cc0e68052800729f40018b970c8e1eac34d8e951702465c5c4408597022c8c0018b970c462e2423687fd1d2a29f201cc08b1f21004e31f8013007101b67b288d480bf184c16287d30951003e30c821900f21e5c387863f0b9e152403780d900be02140368f91011616c400785dd141a3fbc19e86ce80bf086403c870f0f2e036410c806f0b9e186403c87bd0126017c8a485d108521f5c509808d0cca0b441ab8d5680bf086403780930b9e18647c88f9300b6017c04f80a5107a1f42052c4cd09f5027e3eb91fb0119024e12880931f22360c4624093843201e43cb91490ba217bc4c380f4811b284c40c89f8810b18dc04288ad0076149412840858a92173c10c8085007620f412840859e0a0472037c34100f21744387808c80db01b423986470f561a6c2f785d1103636e473684ff018d01b600a852d0c6e197c27a82510a4a021202bc6190299009e013901880a7009c137403985a2357c392860f002a01bc31d8023057a0b44189835d1abe1c942a3856d09823abc01c868b127d00e60368a85056e2732009c63b00460b448dc85910b1616cc15e809f00de00e400980e6807316cc00a8052802715642c58591048246e431d82d1212635247c787d50162089c2d287f90072015c2da914901d2004c6668ccf0782127421d81b504c60fb2009c0e9012639d424e843b036a029435886c70e8e0fb4009813502da2672049c28506620b94228841902120c2c1a38dad012605a40c64109804e16bc1728e6f047a2672073cd490211027e16881250e49014e2d9809f004619cc15e81110046164472e8233023e0d7402980e715ae0e7c78b873d08361c0412c405386ba164431d802305a2311440e8053021211b40b08e1a823f16cc168863b062a31142a3908482230af4339803d05a2))) (q (q (ReplayFast.packedGroup 6 0x92410c86470f4a3bdc171812b0a0e043426d8a26809700d4266895a80771f4401ac63f006a00f417b8035809a0b04026804b0c8e1e9477b8015043200d42a3808d01ca00ec03b82c505ba274c4f280df136d02362a38be71b26038201ac04d002a012c32387ab0d3600d407181991f86029201ac0150432191c3d28ef7011a039401d80352049039632387a51dee003c27c88551eca27ea071c35703823b82052c00f153a13e44e08a07135e28aa034c4d5065d013609f8a410086191c3d28ef7002a086405282e30252354c462404b8096009c02686f1009a01a44a7404d93ae01a44f5404b809604fc0718043009a2902071c2c1004d013603489f0809704e402589d300d227a2025c13901c600c403589f70c3e013410c804a81c7188c0348101136d00d632387a31d561eac34d80350c4a174c5f789ba806b188401a40e1801e1ea47e440db803e0084134811c81b329445668ac510c62bd206bc39b0079030e7a98c0d17b2140c2668bf2803300ec0074007800e0062060c007024100be003802e8173001c1e840b1800e1ffa054c0072109028e0038f3c813f001c1d24099800e1f5a04ac0070d3d0246003822a8113001c7f7407d800e45ca03dc0071b5101de003884880e3001c36c406f800e408a02cc0071d99013e003865c8053001c30a401784a21354018804d004e18fc029802900b23d64195804f002e01bc03b84df0d0e01c432d856f076a20540488c8d208901c610c807080ef18fc013804d00620164195804f002e01bc01482190ad6137c038c0070a0a1f5c3cc88d880df001c7ac805300ee04bc66a8c710aca16c431c862c802f001c02680591eb218fc1958053005200c410c8027012e005c32380770ad61eac38184df04b61f5c159814311ae31c2027c04d00b2014c0188219009e1eac381806f012e01dc12d82b314a501be31f803100a6016402787ab0e0601347ac832b00520864037807704b60a9c26f8025028631c409582b312cd01660148031009a009c0388219197e1e64089805880e300c4443406f8f32245a014c03100d6013410c806f000600a40388503159901c63228799025e244a037c03100d6191c3d5869b0f4a3bdc386804d0432009c06c806f154e240c52e8d2114d901be01886470f4a1c343d5869b009a086401380d90f5e1d040378a65149632fc09788f880df1e641b38f6d136d01b62688094806313340188aea80bf001c6a482270b6208242a8403189a2001c013804d0c7e014c01882c108f2017c2b6806f040e08247ac832b10ee452448783ff0732164a02fc007004e00c4160847900ba173c2a491c3009a18fc029816f065604f409b8841080612e425684b123c612dc10482db00da10140178ec5082100c600380270a92470c02682190c7e014c19684cd08f200c40b78647027a04dc42087a508063bdc8f184b704120b6c02f806d1b3900c623c832d0b9e152402983f107e615b40378031040e08247ac8877229204744d4890f08c23b62037c3f3044d013e0358ef50472190a026c015004d012e4f480db137100d606d89cc8053187c3118b28804f0bdc09c401780a618fc1958097002e052a007c0ab001e013c01e802914aa271403886470f5e1d040078a7f073e38d40e588330f561a6c38187a51dee012c0d380151526086405185f50be20b8c12d846b0522009a014c00f007a01c432387ab0d361e94386802901620052014c00f007a01c4568806f1415003e038830f006a012c01482c100e201ec0078a7500460384533400f8052012c160807100ba01ec0268ef50f4a1eac386869b002a01a410c800f005627ba03dc05300e2010c4ed888d14a900d6038805d009a00a401a8ef50f561a6c3d2870d002a08644ed802b14a901ce78285490b9e047476f80c302b100d6014807100ba013435d88188053012c3fd8a3d00e20174026861f06b22aa46ef82b30ba2174c3fe8c0308d2153c0149081006a1f848ae85530b9901c65e68bfe80af088c17c404b8236012a02ac2210459012e3be8bbd0a0e2692004d1a50a9e46fa002c0570009001e004800700e245aa003c6190c2e16cc025800718b2311c2f68c54809700248dd818300aa46ec00486190cb2185c30d8f59009604c4039807c80ab186c03585d100aa1424044833f00e201ec2cc4089a376002430c86590ca2185c32b808902fa16cc1a740898012196430d8f590096092203dc07b001101ce004861b02fa050a02ac0b92376002432891db0a79011601e82f70181002604c80070c32185c30d80090b66311c61f8255008a08c462840458c32186c1fa4009a372306a003c0550c0200240038603237212e42d1400980aa011400480070c02181c18b83a9234d01568dc804504660b94004839b054e186430b861b189a0ea418e8301189e30ec61b81cb00aa011c04b810d02aa191c36687ab0dce1c0c12b82590442120c282893880ab1964328865702d6059c60d9013069d011600480070c32180c30b91bd1f4a3ee40228c8124720a647f34045808a18641148fb90c2e13542f380530b66470461f84b118ae1a52022c61904523e9430b832b00aa30f4022807b182e01cc61c407b8cb22222039c6590ca2195c0b6816b02323ffc61a40558c32196432886170c36195c0a1805480e3186c26a8250801300247cc8617064e186430d8229187a) (ReplayFast.packedGroup 6 0x9e2818076803716cc23c8045045238ba00bc00f09f202f2007c0f3001d00061ab8001019a208a000c021134e0d5c042800f034e06fc0ff8017084e02b406480f90a6a15541e9801b069a0d4404f85c1066202c405480e9011e000407180810316376a000c36f000200fc2bd8df51b5d006e1ab8021037e07fc00b80ad001e14d41e983d70192041c0de89a70c1a32544ca8ffe802f0d5c01081ff037e003c00b8107019202b200bc017013e00ac007401786ae008404d81bf037a07fc05680fb019202141a683b30c220b640b9802f0609003e0108017013a031406780d101a6006c00780990df5005e0138357010a06f40ff86d3006e0d4400b80ed0202170c259806e804f03bc07b8100804300e402683570112091c0298031234218cc2a7859b0bba00848cf802707a614d2010c0530042030c12e805300ae088c27a80c7017e01aa02bc05700a500c61ab808900a600c402bc4f500e500c61ab80890062013402b84f500a5015e074806b0d5201e2029c35721e603cc00a8101010a123407b86de8063091c1ab80890062010c04682b509a2011c0f780531e3901361ab80891b820424079403986ae0224128402b88f2038c0858e88801f03cc007402781ba03340698408803b03a400e800d018603a42a08045111e009c3c0877907560be4018808b02ba473401c4027818600ac3ef8026803b030c00685d10e12174c01c805700e10036006801d09ba036200ec4cd001a134c06d400d825200343438359037a03ac5d1853d01fa134c26a91b500fa008c056801d009901f61ac868706560432006c4d309aa0d643438129174603d407d83bd065604a41ac81bd0d0e2e8c07a80fb001a0ef405a807d01f212d4023802305fe0bd42738029202e032c28d407d82ee3d8c1a382ff00f903d60948ba301ea134c43583590d0e043426a832b0a3a049a07ac4d30d0e0d641dc82bf025206f40ef8fb9052a02dc26a86f9096a077c19584b301ea0c6c16a8104809b0414026410d877a013c07d800a82173a2c2718dda821313d427c8092800f001c29a405388e6014a083c4e10a5504162708726801f13c4007410189e6003a07bc42b001d03d628a800e81e7066400740ef892e003a076c499001d023e150808e805f147c01740eb83ba1c2a060c2d5018101ee281807a81bf087403c40d981be133406c405180d2140c0284013802646aa061c01301850196009806480cf004c03340838026020a023c013008d03a600982a281cf004c0b040e5802625d2071c01312f9038600983e081bf004c30e40db802604c206cc0131b11035600988c8818f004c5cf40bd80262f0a059c013167d029e0098a98814b004c579409780262e3a049c01317a5024600989b2811b004c56b408b80262b0203dc01315fd01e60098a4280ef004c552407380262ab2038c013156901ae0098b5280d3004c5ef405d80263042028c01317f1012e0098b6c8077004c5b9403980262c5201ac013145900c60098a5a8057004c4e540278026278a00fc013146d005e0cb800e802b122c0074013804e00540188017022618fc00a80130c8e1eac34d87a51dee1c3451d8219040a00e401a8327000200ac00f8a59046a292a00ac027007200540098a3b00e600e400a8013147605642a4803b238610ac038403b8b9e18fc00985490b62022a00ac63f00ba01ac01d8637009600f42e78549002a3c147c885250239012e02e863f007a01ac01c801711c2035201cc017009601ac02e80130c7e00c401e80390669012e013801706ae004c31f85cf0a92023401c85b10a72452404582a50ded00ee018806a804313d4021401f9a9a3d9452f4017802618fc00f805d007a28ec10c8035004201e43cb870f002d008600f806b002600842668092804318fc009801f00ba00f451d8219006a215c3d287ab0e1a1a6c00b401f8492086401380350c8e1eac34d87a50e1a007c0158322803f092410c8021006a206401385cf003e191c3d5869b0f4a1c3401587990076141c27f896b0122258201dca710046298a010c0350c8e1eac34d87a50e1a092401382190056149a00fc0350026191c3d2870d0c7e00f43d5869b1476086400bc02b035a23742458d811f2245242e885f10bca0adc2838a7a8027009c2a7863f0b9e005c31d801f07b2005401084c300f600a403b83cf023a28cc7c8803b01b6004c01180688043005400b801f07b218ec2a782d3044e0b441628613002a086402986470f5e1d043d5869b0f4a3bdc38687c50b9e0084266809500960144160868709920b742974051802a086401a82dd0056036405e8a4c80970b4416280530c8e1eac38187a51dee00d4234820d1a7e1354893804b05ba067c05980991cda293201dc54f0bc2090c677401fa386005c3e2801f083e0844128401f802a00ec00f8d8304a1007e00a803b00a2008400f856d0b9e005c31d854f001e28cc08e80971b260a7c33a409788f2014c20180350c7e137c18e82bd127a13dc2f5403b802a173c00b854f011a00ec063408d9e0a005200bc031002d013683c800e8097029c7b28096807715946a48f0500e100d60258015007600d4296808d009a2312046c115006901360cc80e2809700d409f83a6807704fc01d83a7006900ee00a8219007600d432387a51dee3d9410b403ba25200d601d804b006a141c4eb4035806a)) (q (ReplayFast.packedGroup 5 0x7447b4918b03fe030c38c80fb005e01441758eab059e14242fb8666801f000c0c381130006030c022805104a20024003801d0e5a30cc02a857706ba0da41b586ff0f2a0b3c1538063002217c412b85f501e20bec0244003800a01440018027014e000e00780170005003e010800100120d847348006801300ec281804a800f007c2818034800b002c08780250012003c1648007012601cc00280c306e203a48cc801a800b002400780070d02173c00a800b00e6024c04880a10026001200ac359009d001e012800d1ed21c6400380e9003a47341608729106e006401281890105001e0068019066218cc2ee8237072a153c8cc835d0dc2097400385cc801f010c00783d90039003e00682c100ce002c0024009804a0cc40078043011a0024061802b07b216c2007c029018e00f403982b5005a04240ab85cf0a9201cc0128331001e03bc07b86350129003e15a80df01aa00945f4825100d60fcc00a800e805b173c2a480d501260094198821912662fa427c825100d6005407b864d001d00ae2e78549003219fc3ee841f126601d402085210a7900a600c802909f2025a014c03d0052152415e82b500320094164833109f213dc0738035017a2fa40168e690e3a02cc12e835d0c6e0c7c05d80c1020900a600c84f9014d001631a85490b9e02bc00240258002012c015806080471a1c128400180020362010c07b0149005e28180968017002c26784cd01c5002e09184d1099e002c1958e8d099e16cc26884cf00160cac267801709a2011c24484a907e613340718479010e35dc668816d1bf9005e26784cd01c611e42448023026e008402d801700be3a32011c06d0043129c0ab4017899e002c3ba40118442096a005c4cf0022002c31e848904d601641134011801612241f990a701b1002e26784cd001500262ac80d6800300242e78000801f18dc36a80288003000400b84f7001d0006004801101320084000800f0a92065404d84890c9a152c01840118022008433d4009801200f200dc06b00f20d2c02a82b30f2a045c21c85f48017038c00d4009804a040c011832b004a37fc004805d00d211bc00d4009801216ac0324009804a153c6ff80470046002c00780010136064488880090bc2177c0198345068e028c29a85ca80670ecc91c8229008a00ca005c3570ca60edc329807f0c7237fc02380250046030c1ab83bd001604347dc80ff037e070c07983452222041c4c580b919a643dc28580e4804b00dc01e800d004608a402284d5008e0cac01280b70016357426680ff20020fd407090f6806f026401e4031806e099c2e485cb08c214d2017d1791f824202015c4f90031) (ReplayFast.packedGroup 1 0x156002c01080d9000a00040018007001a0942003c0030046000c1ac800f04a20024003804f0582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28568 : (runProg 6 (evenMask 217) (s28568,get4 s28568 0) p28568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h80 h84 h86 h90 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4126 u84 84) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z5109 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5822,Z1765,Z1765⟩,⟨(R u121 Z2949 121),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z178,(R (R Z4470 u100 100) u102 102),Z178,Z178⟩,⟨(R u7 Z1135 7),(R Z5241 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6749 u80 80),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3294 126),(R Z7749 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4782 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R Z5381 u90 90),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6892,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3510⟩,⟨⟨(R u108 Z588 108),(R Z4950 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1588,(R Z5588 u100 100),Z1588,Z1588⟩,⟨Z2640,Z7149,Z2640,Z2640⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4195 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5137 u84 84) u100 100),Z879,Z879⟩,⟨(R (R Z1844 u44 44) u52 52),Z6114,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3020 57),(R Z7520 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,(R Z4548 u102 102),Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5271 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),(R Z6785 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R Z4826 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1430,(R Z5432 u102 102),Z1430,Z1430⟩,⟨Z2435,(R Z6939 u80 80),Z2435,Z2435⟩,Z3570⟩,⟨⟨Z647,(R Z5006 u102 102),Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5653 u100 100) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z7217 u28 28),Z2661,Z2661⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4260 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R Z5172 u84 84),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7591 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5325 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),(R Z6829 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3390⟩,⟨⟨Z488,Z4881,Z488,Z488⟩,⟨Z1481,(R Z5463 u102 102),Z1481,Z1481⟩,⟨(R u57 Z2509 57),(R Z7043 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5062 u84 84) u86 86) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5711 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2761 117),(R Z7285 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3899⟩⟩,⟨⟨⟨Z88,Z4340,Z88,Z88⟩,⟨(R Z1046 u53 53),(R (R Z5210 u86 86) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),Z6723,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z7694 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),Z4745,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5357 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z6862,Z2295,Z2295⟩,Z3449⟩,⟨⟨(R u107 Z538 107),(R Z4923 u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1557,(R Z5530 u100 100),Z1557,Z1557⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7090,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3670⟩,⟨⟨(R u71 Z748 71),(R (R Z5083 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5761,Z1723,Z1723⟩,⟨(R u117 Z2864 117),(R (R Z7401 u28 28) u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5117 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5837,Z1788,Z1788⟩,⟨(R u121 Z2955 121),(R Z7463 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4486 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R (R Z5250 u86 86) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6754 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3315 u120 120),(R Z7754 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4789 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5398 u90 90),Z1381,Z1381⟩,⟨Z2401,Z6896,Z2401,Z2401⟩,Z3521⟩,⟨⟨Z609,Z4956,Z609,Z609⟩,⟨Z1592,(R Z5598 u102 102),Z1592,Z1592⟩,⟨Z2645,(R Z7156 u52 52),Z2645,Z2645⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4203 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5142 u84 84) u102 102),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u117 Z1911 117),Z6142,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3033 57),Z7541,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z271,Z4564,Z271,Z271⟩,⟨Z1184,(R Z5286 u86 86),Z1184,Z1184⟩,⟨(R Z2187 u110 110),(R (R Z6791 u52 52) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3357⟩,⟨⟨Z440,(R Z4841 u100 100),Z440,Z440⟩,⟨(R Z1443 u90 90),Z5442,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2446 107),Z6954,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3589⟩,⟨⟨Z653,Z5015,Z653,Z653⟩,⟨Z1637,(R Z5665 u100 100),Z1637,Z1637⟩,⟨(R (R Z2713 u100 100) u120 120),Z7243,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5182 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6534 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3105 108),(R Z7596 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z320 71),Z4668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5333 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2235 107),(R Z6837 u52 52),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3422⟩,⟨⟨(R Z492 u90 90),Z4892,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1490,Z5468,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩,⟨⟨(R u7 Z710 7),(R (R Z5067 u84 84) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z5726 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7307,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u86 86),(R Z5215 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,Z6732,Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),Z7707,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4752 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,(R (R Z5363 u90 90) u102 102),Z1355,Z1355⟩,⟨Z2336,Z6869,Z2336,Z2336⟩,Z3472⟩,⟨⟨Z548,(R Z4929 u86 86),Z548,Z548⟩,⟨Z1566,(R Z5535 u102 102),Z1566,Z1566⟩,⟨Z2598,Z7102,Z2598,Z2598⟩,Z3691⟩,⟨⟨Z770,(R Z5089 u84 84),Z770,Z770⟩,⟨Z1734,Z5767,Z1734,Z1734⟩,⟨Z2869,(R Z7416 u80 80),Z2869,Z2869⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4144 u84 84) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5125 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1802 107),Z5852,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2962 121),Z7490,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5258 u86 86) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6762 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R (R Z7768 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z401 1),(R Z4798 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1388,(R Z5406 u90 90),Z1388,Z1388⟩,⟨(R Z2426 u43 43),Z6910,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3531⟩,⟨⟨Z628,Z4971,Z628,Z628⟩,⟨Z1601,(R Z5607 u102 102),Z1601,Z1601⟩,⟨Z2649,(R (R Z7192 u28 28) u80 80),Z2649,Z2649⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4216 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5149 u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1928,(R Z6162 u52 52),Z1928,Z1928⟩,⟨(R u121 Z3048 121),(R Z7568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4584,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R Z5301 u86 86),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6804 u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3375⟩,⟨⟨Z459,(R Z4848 u100 100),Z459,Z459⟩,⟨Z1447,(R Z5447 u100 100),Z1447,Z1447⟩,⟨Z2463,Z6985,Z2463,Z2463⟩,Z3609⟩,⟨⟨(R u46 Z665 46),Z5036,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1650,(R Z5685 u100 100),Z1650,Z1650⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7252 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4287 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R (R Z5197 u86 86) u90 90) u102 102),Z973,Z973⟩,⟨(R u7 Z1996 7),(R Z6622 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),(R Z7616 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4703,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R Z5344 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6843 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3428⟩,⟨⟨Z514,(R Z4906 u84 84),Z514,Z514⟩,⟨(R Z1498 u125 125),Z5488,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7071 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R u7 Z719 7),(R (R Z5074 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5732 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R Z7322 u28 28),Z2825,Z2825⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5224 u86 86) u102 102),Z1088,Z1088⟩,⟨(R u56 Z2046 56),(R Z6738 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3257,(R Z7736 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z341 7),(R Z4761 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5368 u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6884,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3491⟩,⟨⟨Z574,(R Z4937 u90 90),Z574,Z574⟩,⟨Z1578,Z5545,Z1578,Z1578⟩,⟨Z2607,(R Z7126 u52 52),Z2607,Z2607⟩,Z3750⟩,⟨⟨Z779,(R Z5095 u84 84),Z779,Z779⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7434 u28 28) u80 80),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4160 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5130 u84 84) u100 100),Z864,Z864⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7499 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4526 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5266 u86 86) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z6779 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,(R Z7825 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4814 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5420 u102 102),Z1392,Z1392⟩,⟨Z2430,Z6921,Z2430,Z2430⟩,Z3563⟩,⟨⟨Z635,(R Z5000 u100 100),Z635,Z635⟩,⟨Z1605,Z5616,Z1605,Z1605⟩,⟨Z2657,(R Z7205 u28 28),Z2657,Z2657⟩,Z3829⟩⟩,⟨⟨⟨Z35,(R Z4227 u86 86),Z35,Z35⟩,⟨Z938,(R Z5156 u84 84),Z938,Z938⟩,⟨Z1937,(R (R Z6310 u28 28) u80 80),Z1937,Z1937⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7586 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4628,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,(R (R Z5316 u90 90) u102 102),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6813,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3384⟩,⟨⟨Z477,Z4862,Z477,Z477⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5456 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2486 108),(R (R Z6999 u28 28) u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3614⟩,⟨⟨Z684,(R (R Z5058 u84 84) u86 86),Z684,Z684⟩,⟨(R Z1656 u80 80),(R Z5696 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u117 Z2752 117),Z7265,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5203 u86 86) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z6710 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),(R Z7688 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4736,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5352 u90 90) u100 100) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2280 108),Z6851,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3443⟩,⟨⟨(R u107 Z523 107),(R Z4913 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1542 126),(R Z5510 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z7077 u80 80),Z2560,Z2560⟩,Z3658⟩,⟨⟨(R u7 Z725 7),(R (R Z5078 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5741 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2834 56),(R Z7355 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨Z162,Z4416,Z162,Z162⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5235 u86 86) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6743,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R Z3261 u125 125),(R Z7743 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4769 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R Z5375 u90 90),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6888,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3503⟩,⟨⟨(R u108 Z581 108),(R Z4944 u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1583,Z5566,Z1583,Z1583⟩,⟨Z2629,(R (R Z7135 u28 28) u52 52),Z2629,Z2629⟩,Z3757⟩,⟨⟨Z784,(R Z5102 u84 84),Z784,Z784⟩,⟨(R (R Z1761 u100 100) u102 102),Z5788,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z2941 57),(R (R Z7445 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4127 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z5110 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1768,Z5823,Z1768,Z1768⟩,⟨(R u121 Z2951 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4474 u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5245 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6750,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u126 Z3302 126),(R Z7751 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4783 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,(R Z5390 u90 90),Z1376,Z1376⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6893,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3512⟩,⟨⟨(R u108 Z592 108),(R Z4951 u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1589,(R Z5590 u100 100),Z1589,Z1589⟩,⟨Z2642,(R Z7150 u52 52),Z2642,Z2642⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4196 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5138 u84 84) u102 102),Z882,Z882⟩,⟨Z1893,(R Z6130 u28 28),Z1893,Z1893⟩,⟨(R u57 Z3022 57),(R Z7524 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,Z4559,Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5272 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),(R Z6786 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3352⟩,⟨⟨(R u65 Z430 65),(R Z4827 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1439,Z5433,Z1439,Z1439⟩,⟨Z2437,(R Z6941 u80 80),Z2437,Z2437⟩,Z3572⟩,⟨⟨Z649,(R Z5010 u102 102),Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5656 u100 100) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2663,Z7220,Z2663,Z2663⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4263 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z5176 u84 84),Z961,Z961⟩,⟨(R u7 Z1984 7),(R Z6442 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7592 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5326 u90 90),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u107 Z2232 107),Z6831,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3412⟩,⟨⟨(R Z489 u90 90),Z4882,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1484,Z5465,Z1484,Z1484⟩,⟨(R u57 Z2515 57),Z7046,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5063 u84 84) u86 86),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5715 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2764 117),Z7286,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5211 u86 86) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2021 71),Z6724,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7695 u28 28) u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z334,Z4749,Z334,Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5358 u90 90) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6864,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z540,(R Z4924 u86 86),Z540,Z540⟩,⟨Z1558,(R Z5531 u100 100),Z1558,Z1558⟩,⟨Z2589,(R Z7093 u52 52),Z2589,Z2589⟩,Z3672⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5762,Z1724,Z1724⟩,⟨(R u117 Z2865 117),(R Z7404 u80 80),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4139 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5119 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z5838,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2956 121),(R Z7469 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4490 u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5251 u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6756,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R Z7760 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4792 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5401 u90 90),Z1384,Z1384⟩,⟨Z2404,Z6898,Z2404,Z2404⟩,Z3524⟩,⟨⟨Z620,Z4959,Z620,Z620⟩,⟨Z1594,(R Z5600 u102 102),Z1594,Z1594⟩,⟨Z2646,(R Z7165 u52 52),Z2646,Z2646⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4206 u86 86) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5143 u84 84) u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u117 Z1914 117),Z6146,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3045 121),Z7547,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4567,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,(R Z5292 u86 86),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6795,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3359⟩,⟨⟨Z452,(R Z4842 u100 100),Z452,Z452⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5443 u100 100) u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2451,(R Z6961 u28 28),Z2451,Z2451⟩,Z3591⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨Z1639,(R Z5666 u100 100),Z1639,Z1639⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7246 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z5193 u86 86) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6550 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3107 108),Z7605,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z321 71),Z4670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R (R Z5340 u90 90) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2241 107),(R Z6839 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3424⟩,⟨⟨Z493,Z4896,Z493,Z493⟩,⟨(R Z1495 u125 125),Z5472,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R u7 Z713 7),(R (R Z5071 u84 84) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5727 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7308,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5216 u86 86),Z1077,Z1077⟩,⟨(R u56 Z2033 56),(R Z6733 u80 80),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3246,Z7713,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4756 u84 84) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R (R Z5365 u90 90) u102 102),Z1358,Z1358⟩,⟨Z2339,Z6875,Z2339,Z2339⟩,Z3475⟩,⟨⟨Z551,(R Z4930 u86 86),Z551,Z551⟩,⟨Z1569,(R Z5536 u102 102),Z1569,Z1569⟩,⟨Z2599,(R Z7105 u52 52),Z2599,Z2599⟩,Z3692⟩,⟨⟨Z771,(R (R Z5091 u84 84) u102 102),Z771,Z771⟩,⟨Z1735,Z5768,Z1735,Z1735⟩,⟨(R Z2876 u120 120),(R Z7418 u80 80),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4056 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4146 u84 84) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5126 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5856,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4510 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5260 u86 86) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z7798,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z402 1),Z4800,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R Z5407 u90 90),Z1389,Z1389⟩,⟨(R Z2427 u43 43),Z6912,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3545⟩,⟨⟨Z629,(R Z4980 u102 102),Z629,Z629⟩,⟨Z1602,Z5609,Z1602,Z1602⟩,⟨Z2651,(R Z7195 u80 80),Z2651,Z2651⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4221 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5150 u84 84),Z917,Z917⟩,⟨Z1931,Z6166,Z1931,Z1931⟩,⟨(R u121 Z3055 121),(R Z7578 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4587,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1195 56),(R Z5302 u86 86),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3376⟩,⟨⟨Z460,(R Z4852 u102 102),Z460,Z460⟩,⟨Z1461,(R Z5452 u100 100),Z1461,Z1461⟩,⟨(R u46 Z2469 46),(R Z6993 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3610⟩,⟨⟨(R u46 Z667 46),Z5040,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1653 u80 80),(R Z5686 u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7254 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4291 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5198 u86 86) u90 90),Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z6646 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),(R Z7625 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4707,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5345 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3430⟩,⟨⟨(R Z515 u43 43),(R (R Z4909 u84 84) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u125 125),Z5492,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R (R Z5075 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5736 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2830 56),Z7332,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨Z141,Z4392,Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5225 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z6739,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3258 u125 125),(R (R Z7739 u28 28) u52 52),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4762 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5371 u90 90) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6885,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3498⟩,⟨⟨Z575,(R (R Z4940 u90 90) u100 100),Z575,Z575⟩,⟨Z1579,Z5549,Z1579,Z1579⟩,⟨Z2608,(R Z7129 u28 28),Z2608,Z2608⟩,Z3753⟩,⟨⟨Z780,(R Z5096 u84 84),Z780,Z780⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7437 u80 80),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z868,(R (R Z5131 u84 84) u100 100),Z868,Z868⟩,⟨Z1825,(R Z6022 u52 52),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4531 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5267 u86 86) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z6780 u80 80),Z2136,Z2136⟩,⟨Z3335,(R Z7835 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R Z4815 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5423,Z1393,Z1393⟩,⟨Z2431,(R Z6922 u28 28),Z2431,Z2431⟩,Z3564⟩,⟨⟨Z641,(R Z5002 u102 102),Z641,Z641⟩,⟨Z1606,Z5625,Z1606,Z1606⟩,⟨Z2658,Z7208,Z2658,Z2658⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4231 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5165 u84 84),Z940,Z940⟩,⟨(R u46 Z1942 46),(R (R Z6342 u52 52) u80 80),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4631,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5317 u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6816 u52 52),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3385⟩,⟨⟨Z479,Z4866,Z479,Z479⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5457 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z7001,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3615⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5059 u84 84) u86 86),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),(R Z5707 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u117 Z2755 117),Z7267,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4322 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5206 u86 86) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z6713,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),(R Z7689 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4739 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1282 u90 90),(R (R Z5353 u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2281 108),Z6858,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3445⟩,⟨⟨(R u107 Z529 107),(R Z4914 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5514,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7080 u52 52) u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5742 u102 102),Z1706,Z1706⟩,⟨(R Z2851 u53 53),(R Z7357 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨Z163,(R Z4422 u100 100),Z163,Z163⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5236 u86 86) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6745,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z3263 u125 125),(R Z7745 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4772 u86 86) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5376 u90 90),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6889,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩,⟨⟨(R u108 Z582 108),(R Z4945 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1584,Z5567,Z1584,Z1584⟩,⟨Z2632,Z7138,Z2632,Z2632⟩,Z3760⟩,⟨⟨Z811,(R (R Z5104 u84 84) u102 102),Z811,Z811⟩,⟨(R Z1762 u100 100),Z5817,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2946 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4131 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z5115 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5827,Z1771,Z1771⟩,⟨(R u121 Z2952 121),(R Z7454 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4482 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5246 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),(R (R Z7752 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4784 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1378,(R Z5396 u90 90),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6894,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3517⟩,⟨⟨(R Z593 u80 80),(R Z4954 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1590,(R Z5596 u100 100),Z1590,Z1590⟩,⟨Z2643,Z7153,Z2643,Z2643⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4199 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R (R Z5140 u84 84) u102 102),Z887,Z887⟩,⟨(R Z1894 u53 53),Z6134,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3029 57),(R Z7526 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z269,Z4560,Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5275 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z6788 u80 80),Z2171,Z2171⟩,Z3353⟩,⟨⟨(R u65 Z431 65),Z4836,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5435,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2439 107),Z6948,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3574⟩,⟨⟨Z651,Z5013,Z651,Z651⟩,⟨Z1633,(R (R Z5657 u100 100) u102 102),Z1633,Z1633⟩,⟨Z2665,Z7222,Z2665,Z2665⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4266 u90 90) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5177 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6494 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7594 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4666,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5329 u90 90) u102 102),Z1235,Z1235⟩,⟨(R u107 Z2233 107),Z6832,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3413⟩,⟨⟨(R Z490 u90 90),Z4887,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1485,Z5466,Z1485,Z1485⟩,⟨(R u57 Z2516 57),Z7048,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3633⟩,⟨⟨Z705,(R (R Z5065 u84 84) u86 86),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5716 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7297 u28 28) u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4344,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5212 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2022 71),Z6726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7696 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4750,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5361 u90 90) u100 100),Z1341,Z1341⟩,⟨Z2332,(R Z6867 u52 52),Z2332,Z2332⟩,Z3470⟩,⟨⟨Z546,(R (R Z4926 u86 86) u102 102),Z546,Z546⟩,⟨Z1559,(R Z5532 u102 102),Z1559,Z1559⟩,⟨Z2590,(R Z7097 u28 28),Z2590,Z2590⟩,Z3689⟩,⟨⟨(R u71 Z751 71),(R (R Z5087 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨(R u117 Z2866 117),(R Z7406 u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4142 u84 84) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5120 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5841,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2957 121),(R (R Z7472 u52 52) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,(R Z4494 u100 100),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z5256 u86 86) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6757,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R (R Z7761 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z395 1),(R Z4793 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1385,(R Z5402 u90 90),Z1385,Z1385⟩,⟨(R Z2423 u43 43),(R Z6899 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3528⟩,⟨⟨Z621,Z4964,Z621,Z621⟩,⟨Z1598,(R Z5601 u102 102),Z1598,Z1598⟩,⟨Z2647,(R Z7170 u52 52),Z2647,Z2647⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4211 u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5146 u84 84) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),Z6150,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3046 121),(R Z7550 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4571,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u56 Z1189 56),(R Z5296 u86 86),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3372⟩,⟨⟨Z453,(R Z4844 u100 100),Z453,Z453⟩,⟨(R Z1445 u84 84),(R Z5444 u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2454,Z6964,Z2454,Z2454⟩,Z3593⟩,⟨⟨Z657,Z5020,Z657,Z657⟩,⟨Z1641,(R Z5670 u100 100),Z1641,Z1641⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7249 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4285 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5195 u86 86) u90 90),Z969,Z969⟩,⟨(R u7 Z1993 7),(R (R Z6562 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3117 108),Z7607,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z322 71),Z4688,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R (R Z5341 u90 90) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3425⟩,⟨⟨Z496,Z4903,Z496,Z496⟩,⟨(R Z1496 u125 125),Z5481,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),Z7063,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R u7 Z714 7),(R (R Z5072 u84 84) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5730 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7309,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4374 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5221 u86 86),Z1079,Z1079⟩,⟨(R u56 Z2042 56),Z6735,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3254,(R Z7716 u52 52),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4757 u84 84) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,(R (R Z5366 u90 90) u102 102),Z1359,Z1359⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6876 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3488⟩,⟨⟨Z557,(R Z4935 u86 86),Z557,Z557⟩,⟨Z1574,(R Z5540 u102 102),Z1574,Z1574⟩,⟨Z2602,Z7111,Z2602,Z2602⟩,Z3696⟩,⟨⟨Z776,(R Z5092 u84 84),Z776,Z776⟩,⟨Z1737,Z5772,Z1737,Z1737⟩,⟨(R u56 Z2888 56),(R (R Z7421 u52 52) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z5958,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7494,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4516 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5261 u86 86) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6771,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z7801 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4801 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5417 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2428 107),Z6918,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3547⟩,⟨⟨Z631,Z4981,Z631,Z631⟩,⟨Z1603,Z5610,Z1603,Z1603⟩,⟨Z2655,(R Z7197 u80 80),Z2655,Z2655⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4223 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨(R u46 Z1933 46),(R Z6194 u28 28),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7581,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4624,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1197 56),(R Z5312 u86 86),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6810,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3380⟩,⟨⟨Z462,(R Z4857 u102 102),Z462,Z462⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5453 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6994 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3611⟩,⟨⟨(R u46 Z670 46),Z5042,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1654,(R Z5687 u100 100),Z1654,Z1654⟩,⟨(R u117 Z2746 117),(R (R Z7255 u28 28) u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4295 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5200 u86 86) u90 90),Z982,Z982⟩,⟨(R u71 Z2007 71),(R Z6682 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),(R Z7633 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4732,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5346 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z6846 u28 28) u52 52),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3434⟩,⟨⟨(R Z518 u43 43),(R (R Z4910 u84 84) u102 102),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1530 126),Z5493,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7073 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5737 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2832 56),(R Z7343 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3990⟩⟩,⟨⟨⟨Z160,Z4399,Z160,Z160⟩,⟨(R Z1099 u54 54),(R Z5227 u86 86),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u56 Z2049 56),Z6740,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3259 u125 125),(R Z7741 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4766 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R (R Z5372 u90 90) u102 102),Z1368,Z1368⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6886 u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3500⟩,⟨⟨(R u108 Z576 108),(R (R Z4941 u90 90) u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1580,Z5559,Z1580,Z1580⟩,⟨Z2611,(R Z7130 u28 28),Z2611,Z2611⟩,Z3754⟩,⟨⟨Z782,(R Z5097 u84 84),Z782,Z782⟩,⟨(R (R Z1759 u100 100) u102 102),Z5781,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z7442 u52 52) u80 80),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R (R Z5132 u84 84) u100 100),Z875,Z875⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨Z3018,Z7515,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5269 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2154 46),(R Z6782 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3339,(R Z7848 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4816,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1426,Z5424,Z1426,Z1426⟩,⟨(R u107 Z2432 107),Z6925,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3566⟩,⟨⟨Z644,(R Z5004 u102 102),Z644,Z644⟩,⟨Z1614,Z5631,Z1614,Z1614⟩,⟨Z2659,Z7210,Z2659,Z2659⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4235 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R Z5166 u84 84),Z942,Z942⟩,⟨(R Z1947 u54 54),(R Z6362 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5320 u90 90),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u107 Z2226 107),(R Z6819 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3386⟩,⟨⟨Z484,Z4867,Z484,Z484⟩,⟨Z1475,(R Z5458 u102 102),Z1475,Z1475⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7038 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3616⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5060 u84 84) u86 86),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),(R Z5709 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u117 Z2757 117),Z7273,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4328 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5207 u86 86) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z6716 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7690 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4741,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5355 u90 90) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),Z6860,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3446⟩,⟨⟨Z531,(R Z4919 u84 84),Z531,Z531⟩,⟨Z1553,(R Z5524 u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7085 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5745 u102 102),Z1712,Z1712⟩,⟨(R u117 Z2862 117),Z7365,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4010⟩⟩,⟨⟨⟨Z164,Z4440,Z164,Z164⟩,⟨Z1129,(R Z5237 u86 86),Z1129,Z1129⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z6746 u52 52),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u126 Z3291 126),(R (R Z7746 u28 28) u52 52),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4774 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R Z5377 u90 90),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6890,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3506⟩,⟨⟨Z586,(R Z4946 u90 90),Z586,Z586⟩,⟨Z1585,Z5570,Z1585,Z1585⟩,⟨Z2633,Z7145,Z2633,Z2633⟩,Z3762⟩,⟨⟨(R u1 Z814 1),(R Z5105 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),Z5818,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2947 57),(R (R Z7448 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4135 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5116 u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z5831,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2953 121),(R Z7461 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4484 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R (R (R Z5247 u86 86) u100 100) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z6753,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3306 126),(R Z7753 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R (R Z4788 u90 90) u102 102),Z387,Z387⟩,⟨Z1379,(R Z5397 u90 90),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6895,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3519⟩,⟨⟨Z599,(R Z4955 u102 102),Z599,Z599⟩,⟨Z1591,(R Z5597 u100 100),Z1591,Z1591⟩,⟨Z2644,Z7155,Z2644,Z2644⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4200 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5141 u84 84) u102 102),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1897 u53 53),Z6138,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3031 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,Z4562,Z270,Z270⟩,⟨Z1182,(R Z5276 u86 86),Z1182,Z1182⟩,⟨(R u108 Z2177 108),(R Z6790 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3355⟩,⟨⟨Z436,(R (R Z4838 u100 100) u102 102),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z5436,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2440 107),(R Z6949 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3579⟩,⟨⟨Z652,Z5014,Z652,Z652⟩,⟨Z1634,(R (R Z5661 u100 100) u102 102),Z1634,Z1634⟩,⟨Z2694,Z7241,Z2694,Z2694⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4275 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5181 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6526 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4667,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R Z5330 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3415⟩,⟨⟨(R Z491 u90 90),Z4889,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1487,Z5467,Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z7051 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u7 Z707 7),(R (R Z5066 u84 84) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R Z5725 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7300 u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4347,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5214 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2023 71),Z6731,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7705,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4751 u84 84) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R (R Z5362 u90 90) u100 100),Z1352,Z1352⟩,⟨Z2334,Z6868,Z2334,Z2334⟩,Z3471⟩,⟨⟨Z547,(R Z4927 u86 86),Z547,Z547⟩,⟨Z1560,(R Z5534 u102 102),Z1560,Z1560⟩,⟨Z2596,Z7100,Z2596,Z2596⟩,Z3690⟩,⟨⟨Z765,(R Z5088 u84 84),Z765,Z765⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,⟨Z2868,(R (R Z7413 u28 28) u80 80),Z2868,Z2868⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4143 u84 84) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5121 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5845,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2961 121),(R (R Z7481 u52 52) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5257 u86 86) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R (R Z7766 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4797 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5403 u90 90),Z1386,Z1386⟩,⟨Z2425,Z6900,Z2425,Z2425⟩,Z3530⟩,⟨⟨Z625,(R Z4968 u102 102),Z625,Z625⟩,⟨Z1600,(R Z5606 u102 102),Z1600,Z1600⟩,⟨Z2648,Z7174,Z2648,Z2648⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4215 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5147 u84 84) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1925,Z6158,Z1925,Z1925⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7559 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4583,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u56 Z1191 56),(R Z5297 u86 86),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6801,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3373⟩,⟨⟨Z456,(R Z4847 u100 100),Z456,Z456⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5446 u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u46 Z2458 46),Z6966,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3594⟩,⟨⟨Z663,Z5029,Z663,Z663⟩,⟨Z1643,(R Z5671 u100 100),Z1643,Z1643⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7250 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4286 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R (R (R Z5196 u86 86) u90 90) u100 100),Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z6594 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,Z7613,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z324 71),Z4702,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5342 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3427⟩,⟨⟨Z499,(R (R Z4905 u84 84) u90 90),Z499,Z499⟩,⟨(R Z1497 u125 125),Z5487,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7069 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R Z5073 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5731 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7310 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4383,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5223 u86 86) u100 100),Z1082,Z1082⟩,⟨(R u56 Z2044 56),Z6737,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3255,(R Z7733 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z340 7),(R Z4758 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R Z5367 u90 90) u102 102),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),Z6877,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3489⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4936 u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1577,Z5544,Z1577,Z1577⟩,⟨Z2605,Z7121,Z2605,Z2605⟩,Z3708⟩,⟨⟨Z777,(R Z5094 u84 84),Z777,Z777⟩,⟨Z1738,Z5773,Z1738,Z1738⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7427 u80 80),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4152 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5128 u84 84) u100 100),Z859,Z859⟩,⟨Z1819,(R Z5990 u28 28),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7496,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4524 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5262 u86 86) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z7810 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4803,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5419 u100 100),Z1391,Z1391⟩,⟨Z2429,Z6920,Z2429,Z2429⟩,Z3550⟩,⟨⟨Z632,(R Z4994 u100 100),Z632,Z632⟩,⟨Z1604,Z5615,Z1604,Z1604⟩,⟨Z2656,(R (R Z7200 u52 52) u80 80),Z2656,Z2656⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R Z5155 u84 84),Z928,Z928⟩,⟨(R u46 Z1935 46),(R Z6226 u52 52),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3057 121),Z7583,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4627,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1200 56),(R (R Z5315 u90 90) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6811,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3382⟩,⟨⟨Z473,Z4860,Z473,Z473⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5454 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),(R Z6995 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3613⟩,⟨⟨Z683,(R (R (R Z5057 u84 84) u86 86) u90 90),Z683,Z683⟩,⟨(R Z1655 u80 80),(R Z5691 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u117 Z2748 117),(R Z7256 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5201 u86 86) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z6702 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3204 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4734 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z5350 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6847 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3441⟩,⟨⟨(R Z519 u43 43),(R Z4911 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1536 126),Z5498,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7075 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3656⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5738 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2833 56),(R Z7354 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3994⟩⟩,⟨⟨⟨Z161,Z4403,Z161,Z161⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5228 u86 86),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,Z6741,Z2052,Z2052⟩,⟨(R Z3260 u125 125),(R Z7742 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4768 u86 86) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R Z5374 u90 90),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6887,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3501⟩,⟨⟨Z580,(R Z4942 u90 90),Z580,Z580⟩,⟨Z1582,Z5565,Z1582,Z1582⟩,⟨Z2613,(R Z7132 u28 28),Z2613,Z2613⟩,Z3756⟩,⟨⟨Z783,(R Z5101 u84 84),Z783,Z783⟩,⟨(R (R Z1760 u100 100) u102 102),Z5782,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2939 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4191 u86 86) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z5136 u84 84) u100 100),Z877,Z877⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6094 u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3019 57),Z7517,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,(R Z4547 u102 102),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5270 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6783 u28 28) u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3341⟩,⟨⟨(R u65 Z427 65),Z4819,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5431 u100 100),Z1427,Z1427⟩,⟨(R u107 Z2433 107),(R Z6937 u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3568⟩,⟨⟨Z646,(R Z5005 u102 102),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z7213 u52 52),Z2660,Z2660⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4248 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5171 u84 84),Z943,Z943⟩,⟨Z1977,(R Z6394 u52 52),Z1977,Z1977⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4648,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5321 u90 90),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u107 Z2228 107),Z6821,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3388⟩,⟨⟨(R Z487 u90 90),Z4876,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1476,(R Z5462 u102 102),Z1476,Z1476⟩,⟨Z2507,Z7042,Z2507,Z2507⟩,Z3617⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5061 u84 84) u86 86) u100 100),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1659,(R Z5710 u102 102),Z1659,Z1659⟩,⟨(R u117 Z2758 117),(R Z7276 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5208 u86 86),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z6721 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,(R Z7692 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),Z4743,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5356 u90 90) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6861 u52 52),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3447⟩,⟨⟨(R u107 Z535 107),(R (R Z4921 u86 86) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R Z5525 u100 100),Z1554,Z1554⟩,⟨(R (R Z2584 u52 52) u58 58),Z7088,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3665⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R Z5752 u102 102),Z1714,Z1714⟩,⟨(R u117 Z2863 117),(R Z7398 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4012⟩⟩,⟨⟨⟨Z166,Z4451,Z166,Z166⟩,⟨(R u7 Z1132 7),(R Z5239 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6747,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 Z3293 126),(R Z7747 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4778 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,(R Z5380 u90 90),Z1374,Z1374⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6891 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3509⟩,⟨⟨(R u108 Z587 108),(R Z4947 u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1586,Z5572,Z1586,Z1586⟩,⟨(R Z2635 u52 52),Z7147,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R Z5108 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5821,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7450 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28568 ok28568)
