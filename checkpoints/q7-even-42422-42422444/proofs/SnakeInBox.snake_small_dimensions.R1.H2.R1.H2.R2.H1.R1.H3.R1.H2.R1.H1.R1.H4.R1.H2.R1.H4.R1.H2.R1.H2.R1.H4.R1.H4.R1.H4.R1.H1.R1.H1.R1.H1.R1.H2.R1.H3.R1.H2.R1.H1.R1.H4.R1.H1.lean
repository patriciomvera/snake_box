import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s36252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 999903577189777470) (lf 57349)) (node (lf 30239724216359) (lf 12885426216) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 1116998268757737524) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1103503966308384816) (lf 16577781959) (lf 16577781959))) (node (node (lf 614411) (lf 3506557) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (node (lf 59928820162573) (lf 1008906378800791606) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 1728659) (lf 94561490010123) (lf 1728659) (lf 1728659)) (node (lf 135802505339063) (lf 981884780365135912) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 9150539933640156676168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105599) (lf 738671708655091732) (lf 2105599) (lf 2105599))) (node (node (lf 10805829787) (lf 10201366552) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833775) (lf 8043618180232095678508) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357932668928030) (lf 1103486371437723656) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522857) (lf 747687704002871332) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3211615) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106405347334) (lf 1144026463994478644) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15973564586) (lf 16442392656) (lf 15973564586) (lf 15973564586))) (node (node (lf 918828891648401546) (lf 1138728) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 900822186766958650) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 909801896888844296) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175635) (lf 136348770959412) (lf 12282175635) (lf 12282175635)) (node (lf 136352328261784) (lf 918844280247222312) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769417) (lf 8265096220299510841420) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 882786896194338836) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 774702705502683160) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691389105) (lf 8043699245025388494892) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587295) (lf 1103512759985618956) (lf 17114587295) (lf 17114587295)) (node (lf 3473717) (lf 828759099599880230) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 12550758563) (lf 15435874356) (lf 12550758563) (lf 12550758563)) (node (lf 48933703852101) (lf 126450683117620) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958095) (lf 6493920521460625080328) (lf 1958095) (lf 1958095))) (node (node (lf 1695883) (lf 13422911560) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 16643981412) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 9371981919621785370682) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315284664) (lf 666609716033650700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421438472) (lf 918844284475113544) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 102816351084699) (lf 119853479051304) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 8486511196778003169364) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162383) (lf 7010501426313609642016) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 7084387477402337886232) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 9371954890327439704108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564941984) (lf 134700912476192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375425) (lf 891803991053746214) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3506547) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 9150449851752004452406) (lf 13893214411) (lf 13893214411)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 1116987273641295912) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1008911876358930496) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 909804096448970764) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 981879282806980652) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1035951066443448416) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 891813892027105312) (lf 3277083) (lf 3277083))) (node (node (lf 29139809902627) (lf 918817893578801176) (lf 29139809902627) (lf 29139809902627)) (node (lf 15235375299) (lf 900822184887795764) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426180) (lf 134702523793446) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 999903583229689918) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3490133) (lf 107758045757508) (lf 155655)) (node (lf 56628540203047) (lf 14630469672) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284611965122) (lf 981894675969933364) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870067985174806694) (lf 134703731900490) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 123158724870216) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 1144014369366769718) (lf 121509793849541) (lf 121509793849541)) (node (lf 1108019663920054450) (lf 101164197216264) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801122323) (lf 1144008871808172043) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388647) (lf 864793387331960872) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 9150566955237920948296) (lf 1728711) (lf 1728711)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302683) (lf 774702701744554008) (lf 1302683) (lf 1302683)) (node (lf 9371810785588751548574) (lf 7527136367765052981292) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862875) (lf 134699301863432) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 792723699739787300) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 126455380754476) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893181639) (lf 1035944469373550644) (lf 13893181639) (lf 13893181639)) (node (lf 7315693613) (lf 134706147213400) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 425991) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731147) (lf 7822338323837052616762) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1071931485487562760) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224787) (lf 100062269456395) (lf 12282224787) (lf 12282224787)) (node (lf 11585104751532957909034) (lf 1035937872303685672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210304249880) (lf 981896875664425036) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 81369766690836) (lf 3383707) (lf 3383707))) (node (node (lf 123705863954585) (lf 918817891967991832) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 8043735273822407524396) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 1103478675661520916) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 882806693175001126) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 105565330604086) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101460473106039078920) (lf 7527109351664846848054) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114718415) (lf 6051252706886319079432) (lf 17114718415) (lf 17114718415))) (node (node (lf 927837191354318986) (lf 14227767303) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 900825485301841984) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 7453178237092054122508) (lf 1007725) (lf 1007725))) (node (node (lf 10805780617) (lf 1117002668079775816) (lf 10805780617) (lf 10805780617)) (node (lf 846779546229620890) (lf 123152013983784) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 1117009263874310228) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 738678305724858400) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 7822284261949826400280) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 9372062976718496792620) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103478676735262756) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 828759099868315690) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 12483067962) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 900819987743703094) (lf 13893198019) (lf 13893198019)) (node (lf 1007699) (lf 7305649318299359805448) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 17046683659) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 105557411659816) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51133264076821) (lf 1144019866924908608) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544902398014) (lf 6125039689778361270292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 837756402512576650) (lf 139646433263627) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405495) (lf 1116987273641361452) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 9371981940512506298464) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 999900283084193824) (lf 3244321) (lf 3244321))) (node (node (lf 29139809902597) (lf 8486457120597125791768) (lf 29139809902597) (lf 29139809902597)) (node (lf 55531042021443) (lf 1008908577555300404) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382180388) (lf 1103492970520854566) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195211) (lf 107764488273988) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 1071967769371279434) (lf 548883)) (node (lf 127005875364007) (lf 16643981352) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 1117002666804314164) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040009) (lf 134706147819630) (lf 2040009) (lf 2040009))) (node (node (lf 81000834017446539126980612) (lf 10200743947) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 139651399532616) (lf 16040468655) (lf 16040468655)) (node (lf 120960038027460) (lf 8043645209526441345082) (lf 120960038027460) (lf 120960038027460)) (node (lf 958517) (lf 855758701360300040) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 119852807651339) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 981886979388424232) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 9150593976835685220424) (lf 2023623) (lf 2023623)) (node (lf 17248821441) (lf 747678907372978196) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826975) (lf 981868287690604568) (lf 1826975) (lf 1826975)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 140202833862863) (lf 1103463281961631756) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 855774094523088932) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702001000833034) (lf 12482723892) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1035941177416278210) (lf 119853479051316) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 69826438291535) (lf 6272523563778688778248) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 12214255627) (lf 647215) (lf 647215)) (node (lf 11215908654132681343016) (lf 126458467762266) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13893198023) (lf 9371900854828492554298) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655))) (node (node (lf 100066162573458) (lf 1008908577555300359) (lf 100066162573458) (lf 100066162573458)) (node (lf 105016045559987) (lf 1117004865827602472) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909905947) (lf 1035940071327170636) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 828750302701420570) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454617) (lf 83569595023384) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 9150539918246993887276) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332555800609) (lf 134700107169812) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 101166210547750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 119858981978166) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 837769592960401462) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 7010483398720960593928) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 14630469643) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 864785690750451752) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 8486421113790339317824) (lf 14698586323) (lf 14698586323)) (node (lf 1711434936395595868) (lf 720652911562194956) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101715631349909) (lf 1117004867103031372) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559213) (lf 139646433263656) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 8486511200076538052698) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 7010510433512864399392) (lf 3227925) (lf 3227925))) (node (node (lf 15235063971) (lf 7822320290746845429784) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 954863182198259764) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1103490771363348516) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 999892582073499690) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900803498022609028) (lf 3539321) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846771849111306380) (lf 109964048269376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 9150503894947532996662) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 7010510420318724866056) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 9328558120) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759832092722) (lf 119852807651368) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 102762974708232082422267924) (lf 8265060189303468556360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310388927) (lf 6125057704176870785044) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539877081226) (lf 100065759117336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117047) (lf 7527091331768779194412) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 1144050653250650212) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 882793493264105504) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 8486511163792654336024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530236715013) (lf 1144016568389681204) (lf 55530236715013) (lf 55530236715013)) (node (lf 13208400242012121219110) (lf 1103512761730449446) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391821) (lf 12348751952) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 102266124582956) (lf 126456052433063) (lf 126456052433063)) (node (lf 56630151028807) (lf 1008918473160097844) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040681643) (lf 134703328460868) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552868493) (lf 864774695634010119) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 13691027532) (lf 12819226791) (lf 12819226791)) (node (lf 120960037978252) (lf 7527172404258653405242) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523817079) (lf 882780299124572168) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558434312338) (lf 6711312391) (lf 116558434312338) (lf 116558434312338)) (node (lf 105565532897432) (lf 954868679756480552) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332377) (lf 1144024264971419720) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 855785094202769428) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 7527046284777389129752) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926222913568) (lf 900814490185564204) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 1103490769752735756) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 891802891542118436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 14227767348) (lf 11611234467) (lf 11611234467)) (node (lf 40136939708425) (lf 123152013983796) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 630578719991365640) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 12885426187) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 126458870415456) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 9371927876426256826426) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 7010429357724455305228) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945329673) (lf 900825483422728199) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399583387) (lf 1035944469373550632) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 981901273710936148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 999883785980477466) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079192) (lf 6863008534118911098904) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 9150566939844758159404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944727638820388896) (lf 1103472079396962336) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 855775194571587622) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 7822284278442500816950) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17248936113) (lf 720650713075810312) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957257) (lf 15033524320) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 981879282806915112) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 909828289194442764) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 1117009265149542484) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 864785690750517292) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 1117012562409193562) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 747685504979615776) (lf 3522841) (lf 3522841))) (node (node (lf 12013887651) (lf 9150485864056349065240) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1035927976698888244) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1103503965503078436) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 96762929479728) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 9150539923744552026166) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 747672310840082440) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 6711214087) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 139646432870440) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 8043735289215570313288) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153061708849987774) (lf 7231862348601457147924) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375612447) (lf 112160387203096) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 9371765739143089799212) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701855) (lf 1103472077786349576) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 87966836457504) (lf 3309863) (lf 3309863))) (node (node (lf 11074289796) (lf 11543085096) (lf 11074289796) (lf 11074289796)) (node (lf 97926681079912863791333380) (lf 981890277923356724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 1103490772168654896) (lf 15504007367) (lf 15504007367)) (node (lf 3244369) (lf 891817185193279550) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 999903577189843006) (lf 90117)) (node (lf 56628003282983) (lf 13422362664) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713432342661) (lf 1144019866924613684) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 134702926594110) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 112163608428616) (lf 7449468971) (lf 7449468971)) (node (lf 59928551661581) (lf 8486511180285328752694) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859795) (lf 792708307113869320) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 837764092583575563) (lf 12013756563) (lf 12013756563)) (node (lf 12416639143) (lf 1008906378532012072) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653250196) (lf 9371900862525073948744) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 8191093040436098662420) (lf 17249067233) (lf 17249067233))) (node (node (lf 1319071) (lf 126454038577176) (lf 1319071) (lf 1319071)) (node (lf 140200551833759) (lf 837764095402262572) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913288357382577569822) (lf 1103489669972656136) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 828755800930730020) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3244383) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 119858310889516) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736546106338197510) (lf 981901273039798324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15168258218) (lf 134705073340496) (lf 15168258218) (lf 15168258218))) (node (node (lf 918828891447050372) (lf 11543085063) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747535) (lf 8486403096093294919738) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 74772696924168) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253523) (lf 139646432870411) (lf 1253523) (lf 1253523)) (node (lf 1531963) (lf 954873077803057192) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 954875277900152908) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 882786896731209748) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 9371720692151699734552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389089) (lf 8265060173910305767468) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161129118) (lf 1103469879568367636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506485) (lf 7305703377987562766374) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 16643981364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 136347495727156) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958063) (lf 7231790284410349322248) (lf 1958063) (lf 1958063))) (node (node (lf 1433759) (lf 13690830855) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 17046683748) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 9372062984415078187066) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 666609716570521612) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 1008916274136809479) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844221098) (lf 1035947767908483112) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 9150593983432754987092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 7231862355198526914592) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 7379535382582227583000) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 1116987273641754668) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564941984) (lf 134700912541728) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408193) (lf 891803991590617126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059277) (lf 116560715481146) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410282221763) (lf 9371810780636921724982) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 828752500516749320) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 15436177510) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 1144008871808172072) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972369429) (lf 9150593972437638709312) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 6051225691885624573972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194820755) (lf 123152013983755) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672799) (lf 1008900880973856812) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 1117015860944076896) (lf 15101305051) (lf 15101305051)) (node (lf 3326235) (lf 909828290536620064) (lf 3326235) (lf 3326235))) (node (node (lf 55528894275619) (lf 9150503878454858579992) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 918836583665713204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426148) (lf 101166210834470) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408201) (lf 891820490707484740) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286727) (lf 3539285) (lf 108857557385286) (lf 286727)) (node (lf 88858040197222780681601030) (lf 15033172008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 1008916274136809524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040039) (lf 16443179088) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 13422592072) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 101164197281800) (lf 991349) (lf 991349))) (node (node (lf 46732801155093) (lf 102258474123275) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 900822184887795752) (lf 12819292327) (lf 12819292327)) (node (lf 16577716423) (lf 9371927884122838220872) (lf 16577716423) (lf 16577716423)) (node (lf 17249018049) (lf 7231871355800711905300) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 83566373699608) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 8043645201829859950636) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321423) (lf 134699301928968) (lf 15101321423) (lf 15101321423)) (node (lf 3326251) (lf 792723700276658212) (lf 3326251) (lf 3326251)))) (node (node (node (lf 873787397950750852) (lf 3342687) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 1117009263874179124) (lf 15503794375) (lf 15503794375)) (node (lf 7315497005) (lf 5460866824533992112136) (lf 7315497005) (lf 7315497005))) (node (node (lf 647175) (lf 425995) (lf 647175) (lf 647175)) (node (lf 35737416605713) (lf 139652204838996) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 918836585276473402) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302675) (lf 918836587893719098) (lf 1302675) (lf 1302675)) (node (lf 11585104751532957909018) (lf 954875276826345512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691900403601361141784) (lf 9150566957436944203852) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178761) (lf 999880487445594132) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 954846689523826712) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 8265096202707324796972) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018385) (lf 134702523645972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 891813892429758502) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 109963377180726) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512069) (lf 7822257256844736544822) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 6125039683181291503624) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 94561490010152) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 9150485886046581620800) (lf 6107603027) (lf 6107603027)) (node (lf 1007709) (lf 6051252709085342334988) (lf 1007709) (lf 1007709))) (node (node (lf 12416458905) (lf 1144024264971190283) (lf 12416458905) (lf 12416458905)) (node (lf 855786745484361882) (lf 1035951066443415592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 9371981933915436531796) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 8781388857392947822624) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 864774698050256920) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 837769590141796404) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 134702523777060) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 101166478983210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846773498580123812) (lf 126456320278586) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698537163) (lf 9150485880549023481910) (lf 14698537163) (lf 14698537163)) (node (lf 1007667) (lf 738665111048454152) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 17046790270) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 109955995041832) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 9372062987713613070400) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544365527102) (lf 828750302298767380) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981871590588432522) (lf 10200875032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405487) (lf 1144008871808237612) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 855771895499833376) (lf 3277089) (lf 3277089))) (node (node (lf 55528894308389) (lf 9150539907251877609496) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 102261292744756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 134701315129382) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 108863999836230) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 130849266401360) (lf 548899)) (node (lf 100067236438178) (lf 17046683688) (lf 100067236438178) (lf 100067236438178)) (node (lf 954875284611965060) (lf 1144024264971190324) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16644882632) (lf 134702925807678) (lf 16644882632) (lf 16644882632))) (node (node (lf 9887797121270329483274) (lf 10201686040) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 112713499443340) (lf 8265006138411358617658) (lf 112713499443340) (lf 112713499443340)) (node (lf 2040053) (lf 855758701897170952) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 119856096297012) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184567) (lf 102261292744744) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 9371954905720602493000) (lf 135254830104774) (lf 135254830104774)) (node (lf 3187075) (lf 747678907909849108) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 83569594925080) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 7527172396562072010796) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 1103472078054785036) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 7305793448880598712356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 12885426228) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1646665) (lf 1035947767908483124) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 6493884492663606050824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 12214951990) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 136354072559706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966972619) (lf 8265123232001670463546) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1008908577555300363) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 981901273039798312) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1117004865827799116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 828753601236353050) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 1035911484024455192) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 8265123224305089069100) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 134700107235348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514207752328) (lf 9150422830154240180278) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718415) (lf 7305631303900850290696) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 14630871130) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 900814488306286632) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 9150503900445091135552) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 828753600296828940) (lf 2105589) (lf 2105589))) (node (node (lf 101715094446217) (lf 1008922874092453972) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565801365676) (lf 1144050653250650152) (lf 105565801365676) (lf 105565801365676)) (node (lf 990912328639266970) (lf 9150593986731289870426) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 7231871362397781671968) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 8265042148516679974936) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 981884780365135924) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1103492970386636836) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 101166881636400) (lf 3260741) (lf 3260741)))) (node (node (node (lf 109960827576452) (lf 3187075) (lf 109960827576452) (lf 109960827576452)) (node (lf 846773498580074636) (lf 112163071557696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 9371864823832450269238) (lf 44535388921925) (lf 44535388921925)) (node (lf 111830139851395718072385586) (lf 7231871349203642138632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570207763) (lf 102258474024971) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362289702) (lf 123151745187880) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 102762974726246480931749908) (lf 918844281857867848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773386943) (lf 6493992585651732906004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 8043600165833586163756) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034767) (lf 1103458883646619656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 882793493800976416) (lf 3211559) (lf 3211559))) (node (node (lf 94569074278532) (lf 9150593950447406153752) (lf 94569074278532) (lf 94569074278532)) (node (lf 55531042086981) (lf 900825483422728244) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 134702523826218) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490125) (lf 7305793463174249873470) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 105564659515436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027628456416746422278) (lf 112156897542196) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15235375275) (lf 134703462613062) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552835717) (lf 83569594793995) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 126457528238156) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 7822320309438543102010) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 882780299661443080) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 6711312395) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136352328261814) (lf 1008911876090232872) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 882806691967041556) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 7822194189957278826520) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421881) (lf 9150485875051465343020) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699612367) (lf 1103492968776024076) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 891802892078989348) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 12550774955) (lf 14630469684) (lf 12550774955) (lf 12550774955)) (node (lf 48933703852103) (lf 1035951066443415604) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538181550126) (lf 5903624711100845686792) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 12886040640) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 136354475212896) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 9371954898024021098554) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 7231790286609372577804) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 48930482233353) (lf 1008911876090232839) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911276715) (lf 1117009263874179112) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 9150566961834990714964) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 6125057710773940551712) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079184) (lf 7084369463003828371480) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545776) (lf 1008900881242652716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212065) (lf 1103473178908606496) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277119) (lf 7305793449980110340134) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 139650191573046) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175256455500821782538) (lf 8043645207327418089526) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2105521) (lf 8781370829800298774536) (lf 2105521) (lf 2105521))) (node (node (lf 3288604689) (lf 819207) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1008900880973791272) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 9371900858127027437632) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 101164465651724) (lf 2007229) (lf 2007229))) (node (node (lf 50031738740763) (lf 1144030862041055243) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 900814488306352172) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 1144034160576069722) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 792721500716531744) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 9371846792941266337816) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 1116992771199516724) (lf 14161600707) (lf 14161600707)) (node (lf 59930162520133) (lf 1103512761596231716) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 999895880608383024) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 12885721152) (lf 4228259887) (lf 4228259887)) (node (lf 59928820162629) (lf 9371900852629469298742) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007219) (lf 6494019600652427411464) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 9328951336) (lf 14161191059) (lf 14161191059)) (node (lf 12416639155) (lf 837769590141796392) (lf 12416639155) (lf 12416639155)) (node (lf 1098999269653364932) (lf 8265096218100487585864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153061708313116862) (lf 7305649324896429572116) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866551) (lf 7084387488397454164012) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 1103473177297993736) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 999887084515360800) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 426024) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713432342723) (lf 1008911876090232884) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007335) (lf 1103492971191943216) (lf 15504007335) (lf 15504007335)) (node (lf 3260753) (lf 891817185730150462) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 891820483728162884) (lf 286725)) (node (lf 56628540153895) (lf 13690830888) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853765) (lf 918844280247222324) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 134703329247300) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114947140) (lf 9150593966940080570422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859763) (lf 882806691161735176) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 14161240211) (lf 14161240211)) (node (lf 16577405111) (lf 100062269456424) (lf 16577405111) (lf 16577405111)) (node (lf 14967005383) (lf 8265123239698251857992) (lf 14967005383) (lf 14967005383)) (node (lf 17249067201) (lf 8781388850795878055956) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 9150422824656682041388) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321435) (lf 1103490769484300296) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 1333091880732508196) (lf 123156845821996) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 113812943986883) (lf 1008922871206674484) (lf 113812943986883) (lf 113812943986883)) (node (lf 130857051963562) (lf 134706147213392) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 139271) (lf 11543085067) (lf 139271) (lf 139271)) (node (lf 35737416622125) (lf 14227898452) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 9150485882748046737466) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 999873890375827464) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302681) (lf 837769590141796363) (lf 1302681) (lf 1302681)) (node (lf 34638576115739) (lf 1008916274136809512) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769369) (lf 8486457149184428113996) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 837753097467363352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744825) (lf 9150503889449974857772) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 792724799788285990) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 17046683700) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 139646433263668) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718439) (lf 8191020976244990836744) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 136354877866086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502292496) (lf 7822320312737077985344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007707) (lf 8191020978444014092300) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 1008916274136809483) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844221082) (lf 1117012562409111592) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 9371954912317672259668) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7453223284083444187168) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 7822257240352062128152) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1144008871808630828) (lf 1597507) (lf 1597507)) (node (lf 140752589668512) (lf 1103503965234642976) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440961) (lf 91265371340838) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 119859250413626) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 7822320307239519846454) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 7010501413119470108680) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 16643981323) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 100059182432296) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51132995625029) (lf 9371954901322555981888) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529118) (lf 6125012668180596998164) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073901723) (lf 1035951068926492768) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 94564711301164) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1144037459110953056) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 101165807829024) (lf 3178785) (lf 3178785))) (node (node (lf 29140078370853) (lf 8265096191712208519192) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 954865381221548084) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 1103486373450989606) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424585) (lf 909834889216999492) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 999907975236354118) (lf 286731)) (node (lf 88859811084653856798556166) (lf 819240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 109957874253876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892553) (lf 16443179096) (lf 1892553) (lf 1892553))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 9372062982216054931510) (lf 121509793849485) (lf 121509793849485)) (node (lf 958565) (lf 7231979435594699227144) (lf 958565) (lf 958565))) (node (node (lf 46732801122309) (lf 105562444922932) (lf 46732801122309) (lf 46732801122309)) (node (lf 16577454263) (lf 918836583665713192) (lf 16577454263) (lf 16577454263)) (node (lf 1827015) (lf 1008916274405441608) (lf 1827015) (lf 1827015)) (node (lf 2105569) (lf 7305658332095684329492) (lf 2105569) (lf 2105569))) (node (node (lf 14966579355) (lf 900803493189976088) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 8265006130714777223212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 1103503963624030216) (lf 17114603743) (lf 17114603743)) (node (lf 3391789) (lf 882806693040783396) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 139649520484396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503777987) (lf 1144030862041055284) (lf 15503777987) (lf 15503777987)) (node (lf 1639370194458083372) (lf 5903588682303826657288) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 385055) (lf 1138740) (lf 385055) (lf 385055)) (node (lf 35737416572945) (lf 123159932829786) (lf 35737416572945) (lf 35737416572945)) (node (lf 7449731143) (lf 9150503897146556252218) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 5903624713299868942348) (lf 2089207) (lf 2089207))) (node (node (lf 1499283) (lf 954865381221548043) (lf 1499283) (lf 1499283)) (node (lf 11585104751532957843482) (lf 981896874993221672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900407449987383320) (lf 1008918473428697164) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211529) (lf 999880487445659668) (lf 3211529) (lf 3211529))) (node (node (lf 106113677861009) (lf 981868287690702872) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557171377) (lf 954857685714108460) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 1103486372243030036) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473719) (lf 909828290939273254) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 8043618185729653817398) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 6493974564656153624584) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140957193) (lf 14228217940) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 819749693805658152) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 9371846814931498893376) (lf 6107586579) (lf 6107586579)) (node (lf 958573) (lf 6125039685380314759180) (lf 958573) (lf 958573))) (node (node (lf 12416393353) (lf 112156897542155) (lf 12416393353) (lf 12416393353)) (node (lf 12953559227) (lf 1117015860944044072) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867210) (lf 9372062998708729348180) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 6494001599448057430048) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 9371810764144247308312) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 864791188308672564) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1103486373316771876) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 999900283755282474) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (node (lf 792728653582860428) (lf 136351925076026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698504387) (lf 7822338321638029361206) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 738665111585325064) (lf 811091) (lf 811091))) (node (node (lf 792721505079361672) (lf 94567328481320) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1396149973036711974) (lf 112155286732840) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 102762974726248130400632900) (lf 7822338331533634011208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141304358887615) (lf 720657309608706068) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 981886983952621706) (lf 94568200896536) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691405471) (lf 6863008545114027376684) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 1117019159478976612) (lf 14832804045) (lf 14832804045)) (node (lf 3326241) (lf 855771896036704288) (lf 3326241) (lf 3326241))) (node (node (lf 55528894341157) (lf 9371900836136794882072) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 1035930175722176564) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 134701315194918) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 108863999901766) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 11543150636) (lf 126455515504802) (lf 126455515504802)) (node (lf 1630279) (lf 954875276826345524) (lf 1630279) (lf 1630279)) (node (lf 16040878283) (lf 1103503967247908926) (lf 16040878283) (lf 16040878283))) (node (node (lf 95117487743109) (lf 83565568262155) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226795) (lf 119860458373196) (lf 12819226795) (lf 12819226795)) (node (lf 120960038027404) (lf 864793389747929146) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007253) (lf 7305793433487435923464) (lf 2007253) (lf 2007253))) (node (node (lf 83572884127876) (lf 123151745187847) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 1116994970222805032) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332425) (lf 1035937872303915080) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 8191102047635353419796) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 774702702281457688) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 7822320301741961707564) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 1103473177566429196) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 882795692287361060) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 13422362676) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 1117012562409111604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 7231754255613330292744) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187979) (lf 12482723851) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 139652607492186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16040714443) (lf 981886980059775034) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 6493920523659648335884) (lf 2023607) (lf 2023607))) (node (node (lf 18143619751945) (lf 102261292744715) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 1008922871206674472) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 1144026463994675276) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 855785094605422618) (lf 3326217) (lf 3326217))) (node (node (lf 864779649745617040) (lf 1116976278525083672) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197695665) (lf 981879283478380588) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 1103503964429336596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 1071957877524906022) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (node (lf 11068532857727317475340) (lf 12214632502) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 9371783759039157452854) (lf 1663051) (lf 1663051)) (node (lf 2105583) (lf 7453205256490795139080) (lf 2105583) (lf 2105583))) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 918828887084204072) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 828755799320117260) (lf 2105565) (lf 2105565))) (node (node (lf 101715631349897) (lf 116554944118795) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 819749693805723692) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 9371954915616207143002) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 7453232291282698944544) (lf 3408153) (lf 3408153))) (node (node (lf 12013854883) (lf 900803495069286424) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1008906378532012084) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 134701180911652) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 855780692129726512) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109961364447364) (lf 3219847) (lf 109961364447364) (lf 109961364447364)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 8265096208204882935862) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 7305658325498614562824) (lf 2023669) (lf 2023669))) (node (node (lf 1220755) (lf 116553870016519) (lf 1220755) (lf 1220755)) (node (lf 1396180759832092710) (lf 6711312424) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 102762974726248130400518164) (lf 8486421118188385828936) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153061708850118878) (lf 828752501322055700) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2214846491) (lf 105563317338136) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 819749696892747820) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701915) (lf 1103463281693196296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 891800692518862880) (lf 3227943) (lf 3227943))) (node (node (lf 11544076450) (lf 9371954879332323426328) (lf 11544076450) (lf 11544076450)) (node (lf 55531042021381) (lf 918839882200645684) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012120989734) (lf 134702523875376) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178833) (lf 882809985938522174) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 109962706092076) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 1035940071326974004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973761226) (lf 134703462678598) (lf 15973761226) (lf 15973761226))) (node (node (lf 774698310208405636) (lf 327687) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 136353133035596) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 8043681238323460374586) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 891787498379329544) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 9328951348) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475160) (lf 105559827677224) (lf 136351858475160) (lf 136351858475160)) (node (lf 48933972287513) (lf 9371981927318366765128) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 855765298966937620) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293649) (lf 8043555118842196099096) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421873) (lf 9371846803936382615596) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612319) (lf 134699570298892) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 90165859713060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 11745452195) (lf 15033172020) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453641) (lf 1117015860944044084) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 6051198663690790535176) (lf 1958119) (lf 1958119))) (node (node (lf 1302667) (lf 13422362631) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 139653010145376) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978770998051014) (lf 1116994970223149114) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988264583256) (lf 7305577262904345001996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056276323049492) (lf 105559827677191) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911276699) (lf 1144030862041055272) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 9371927890719907987540) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 6493992592248802672672) (lf 3260685) (lf 3260685))) (node (node (lf 8265006124671624741008) (lf 819738701776470040) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545760) (lf 8486511174787770613804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140752589668572) (lf 101165808132128) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309887) (lf 882796791798988838) (lf 3309887) (lf 3309887)))) (node (node (node (lf 22541129293829) (lf 3391859) (lf 22541129293829) (lf 22541129293829)) (node (lf 97318390292621) (lf 105565599039546) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 8265006136212335362102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17181819056) (lf 6125057697579801018376) (lf 17181819056) (lf 17181819056))) (node (node (lf 5436088337) (lf 819211) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 94564711235624) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 981890278594658368) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 855760900920426508) (lf 1810621) (lf 1810621))) (node (node (lf 10404224882845061103626) (lf 1008926172627337306) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956063) (lf 918828887084269612) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 9371981937213971415130) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 855785095008075808) (lf 3195163) (lf 3195163))) (node (node (lf 8338730055520019054755) (lf 7822338305145354944536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 1144014369366392884) (lf 15235342531) (lf 15235342531)) (node (lf 59930162520101) (lf 1103478676869480486) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260743) (lf 909831590682116158) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 3441021) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 8265123229802647207990) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651))) (node (node (lf 1269907) (lf 126453166161960) (lf 1269907) (lf 1269907)) (node (lf 105015777091751) (lf 864791188308672552) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 954873078876897352) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1148553160883421374) (lf 7453223277486374420500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596059) (lf 119856968712216) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 7379535393577343860780) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451359) (lf 1103478674856214536) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408169) (lf 828753601907441700) (lf 3408169) (lf 3408169))) (node (node (lf 11544076420) (lf 12214255656) (lf 11544076420) (lf 11544076420)) (node (lf 117111478853827) (lf 105559827677236) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911047) (lf 134701986218032) (lf 16040911047) (lf 16040911047)) (node (lf 3293521) (lf 909831584239665214) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 891820484265033796) (lf 548869)) (node (lf 56628540137507) (lf 14227767336) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289221) (lf 954873077803057204) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 134703463465030) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 9371954895824997842998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1728691) (lf 891813890416492552) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 94567328940076) (lf 1220629) (lf 1220629)) (node (lf 12819292339) (lf 1144014369366392872) (lf 12819292339) (lf 12819292339)) (node (lf 1827027) (lf 981894676641169480) (lf 1827027) (lf 1827027)) (node (lf 2105593) (lf 6494001592850987663380) (lf 2105593) (lf 2105593))) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548590) (lf 9371783753541599313964) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025195727) (lf 1103492968507588616) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 7305703376888051138596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3293535) (lf 1597587) (lf 1597587)) (node (lf 1333088032240467976) (lf 11543543852) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512067) (lf 116554944118836) (lf 13490512067) (lf 13490512067)) (node (lf 7315693645) (lf 134705073340504) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 11543863340) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989323) (lf 9371846811632964010042) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 999873890375893000) (lf 2040055) (lf 2040055))) (node (node (lf 1499289) (lf 981884783653765174) (lf 1499289) (lf 1499289)) (node (lf 34638576050203) (lf 109957874253864) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 9150539935839179931724) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910169) (lf 900803493190074392) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 9371864818334892130348) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051161) (lf 1103473178103300116) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 855785095410728998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 1144050653250650164) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 5903651732698609958920) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 13691347020) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 8265042170506912530496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007675) (lf 8781316788803793485836) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 109960491728968) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844155546) (lf 1144034160575987752) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 1035944469373681748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 738678305187987488) (lf 3260687) (lf 3260687))) (node (node (lf 6644080675) (lf 9371783742546483036184) (lf 6644080675) (lf 6644080675)) (node (lf 4765294659) (lf 9371981911925203976236) (lf 4765294659) (lf 4765294659)) (node (lf 140752589652128) (lf 1103473179177041956) (lf 140752589652128) (lf 140752589652128)) (node (lf 3506497) (lf 999890383050244134) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 123157785346106) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 8265042165009354391606) (lf 14698520779) (lf 14698520779)) (node (lf 1007715) (lf 7231862342004387381256) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 16644137080) (lf 10805715081) (lf 10805715081)) (node (lf 11363716796102272647188) (lf 102258474123304) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51132995624981) (lf 1116998268758032448) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544902529086) (lf 6051252713483388846100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868947) (lf 1117015862219309152) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 1035922479140732972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853197) (lf 9150621011627589025888) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 101165807894560) (lf 3211553) (lf 3211553))) (node (node (lf 55528357437477) (lf 954846690597830680) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734143692867) (lf 981886979388424244) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076771388835266596) (lf 1103490771497566246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 107764488208452) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 999910174259609674) (lf 548875)) (node (lf 88859811120685952352403462) (lf 15435874344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 1035937872303685684) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711999689) (lf 134705074077790) (lf 16711999689) (lf 16711999689))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 7822284280641524072506) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 7305766411889671651336) (lf 958549) (lf 958549))) (node (node (lf 10182981044251920580612) (lf 116553870114827) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 954865381221548072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 8486511190180933402696) (lf 2023647) (lf 2023647)) (node (lf 2105537) (lf 7453232284685629177876) (lf 2105537) (lf 2105537))) (node (node (lf 1564831) (lf 954846689523728408) (lf 1564831) (lf 1564831)) (node (lf 9371806279240076607646) (lf 864785693166534700) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101321375) (lf 1103512759717183496) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 101166076330020) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 12214255668) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503843527) (lf 1008926169741606964) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 12214255623) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 14630551642) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449862223) (lf 8265096210403906191418) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 6051198665889813790732) (lf 17114783927) (lf 17114783927))) (node (node (lf 1499295) (lf 981886979388424203) (lf 1499295) (lf 1499295)) (node (lf 11585104749883086422042) (lf 112156897542184) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 9150593979034708475980) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 6051252716781923729434) (lf 3227913) (lf 3227913))) (node (node (lf 123705863905425) (lf 1008889885857579032) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171361) (lf 8486457131592242069548) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 882786899080019988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 101166210482214) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 8264979114614571089974) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 828750301493461000) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 14630469639) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 837764092583575592) (lf 3557187603) (lf 3557187603)) (node (lf 1745107) (lf 8043699256020504772672) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 828750301761896460) (lf 893021) (lf 893021))) (node (node (lf 88520954912905) (lf 1117004865827602439) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107373) (lf 136347495727144) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 1008926170010091610) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 7527172385566955733016) (lf 12013838499) (lf 12013838499)) (node (lf 6644392003) (lf 918834384642424884) (lf 6644392003) (lf 6644392003)) (node (lf 6913024035) (lf 1103489671851704356) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 891806190613872682) (lf 3195205) (lf 3195205)))) (node (node (node (lf 83572548509828) (lf 3506553) (lf 83572548509828) (lf 83572548509828)) (node (lf 846773498580123788) (lf 139650460008506) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043708269824413548682) (lf 918834386253217846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 828753600028393480) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 3489988619) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 116553870114856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 8043699260418551283784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310388959) (lf 720657310145576980) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981886983751221386) (lf 10200973336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117051) (lf 7084369473998944649260) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008927827197329612) (lf 1144040757645852772) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227941) (lf 8191210140623480274976) (lf 3227941) (lf 3227941))) (node (node (lf 55528894275589) (lf 1008889886126374936) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 1116994970222805044) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 1103503965637296166) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342667) (lf 111063023091786) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 126456052375714) (lf 100067101294636) (lf 126456052375714) (lf 126456052375714)) (node (lf 56629748359235) (lf 981896874993221684) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878251) (lf 134703328395332) (lf 16040878251) (lf 16040878251))) (node (node (lf 112709673787525) (lf 774702701744422923) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 9150449853951027707962) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 954846693886673028) (lf 123151745187851) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184537) (lf 1144016568389681192) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769429) (lf 1117002666804543560) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 792714904183635988) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749209) (lf 7379472332187444281368) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028256) (lf 8265042159511796252716) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 134702523580428) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 882795692824231972) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 13690830900) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1144034160575987764) (lf 48933166964805) (lf 48933166964805)) (node (lf 1648386740299874350) (lf 7453115184498247565320) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302673) (lf 12483387450) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 15033204832) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 8486484160886587736122) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 1144016568389681163) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916399648923) (lf 116554944118824) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 9372062994310682837068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 101165405241370) (lf 3178765) (lf 3178765))) (node (node (lf 1008894837821472912) (lf 1143997876691959832) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197630113) (lf 8486484153190006341676) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 134702523695130) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 855775194034716710) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 126456051843126) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99739700883462732043010058) (lf 7527136373262611120182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958065) (lf 720650712538939400) (lf 1958065) (lf 1958065))) (node (node (lf 3288473609) (lf 15033171979) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 954857684640038952) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 954868680830386240) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 882806691430170636) (lf 2105533) (lf 2105533))) (node (node (lf 828750302635262088) (lf 1035944471856726100) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356244535) (lf 837764092583641132) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 1035947767908565082) (lf 6510321755) (lf 6510321755)) (node (lf 3490073) (lf 747685504442744864) (lf 3490073) (lf 3490073))) (node (node (lf 15235080355) (lf 8486403077401597247512) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 100062269456436) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 134701180977188) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 891809489148756016) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109961364504713) (lf 3375485) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (node (lf 59928551710789) (lf 8486457137089800208438) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007267) (lf 747672310303211528) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 116553870016523) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 136347495333928) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 9150503904843137646664) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061708850118846) (lf 7010501419716539875348) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 9150404810258172526636) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 1103469878763061256) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 891800693055733792) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 1116976278525476888) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926090784102505085681668) (lf 954868679756480564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 1103486374122078256) (lf 16040911075) (lf 16040911075)) (node (lf 3211601) (lf 882809986475393086) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 1117004865827602484) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15973761194) (lf 134703731048522) (lf 15973761194) (lf 15973761194))) (node (node (lf 918813498284261508) (lf 327691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 139651667968076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 8265042167208377647162) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 891787498916200456) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558434312324) (lf 126450682724359) (lf 116558434312324) (lf 116558434312324)) (node (lf 1116998273120780440) (lf 1144019866924613672) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426865689) (lf 9372062992111659581512) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808763408) (lf 8264916047727113371672) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421857) (lf 7822338316140471222316) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114587343) (lf 134699570364428) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 828755801064947750) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (node (lf 12550791339) (lf 819252) (lf 12550791339) (lf 12550791339)) (node (lf 48933166964745) (lf 1144037459110920244) (lf 48933166964745) (lf 48933166964745)) (node (lf 2089199) (lf 6124985639985762959368) (lf 2089199) (lf 2089199))) (node (node (lf 1433739) (lf 13422362635) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 15435874404) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 1144016568390025274) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307144792) (lf 7453151215494289850380) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1261056276323049480) (lf 105562445217856) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 105015911211163) (lf 1008926169741606952) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 1008922871475208276) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 828752502127362080) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453030032) (lf 9371765728147973521432) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933595480224) (lf 9150593961442522431532) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709958095008) (lf 134702523744288) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 882796792335859750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460059301) (lf 109963645616186) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 864791190724673590) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007735) (lf 6272631650169745866760) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 1138788) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 1035922479140667432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569875) (lf 8486484164185122619456) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 891789697402585100) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10404368998033136959498) (lf 119853479051275) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705591) (lf 954857684640104492) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 9372063002007264231514) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 882806692772347936) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 8265060162915189489688) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 864793387331960884) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 101166210785318) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 104465953390654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 3473789) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 51132727140365) (lf 981884781036519478) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023635) (lf 7010555456314998652936) (lf 2023635) (lf 2023635))) (node (node (lf 1466515) (lf 139646432772107) (lf 1466515) (lf 1466515)) (node (lf 12819308727) (lf 954863182198259752) (lf 12819308727) (lf 12819308727)) (node (lf 1098995421161226388) (lf 8486457146985404858440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067257) (lf 738671708118220820) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866527) (lf 7527109346167288709164) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913153249393756454942) (lf 134702523547656) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 7305658340891777351716) (lf 3457321) (lf 3457321))) (node (node (lf 1368103) (lf 12482723880) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 1035933474257109044) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 134701986283568) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 104459510874174) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p36252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6a3adc8730eb51de600a91250ef1463e0c385bca31b060c1818130a317072c14d8746a313060c06447478bfe0852059c0b30e8e214c412857e8f0b1e141195187808a01ca8c2c0e30369460e02091818c1a01ca8bfc747016543fe0a690fea2fb0114824517b889e01ca3b8c771012145e6523835b14b9441e0988019220d1f6e0a2806e8ea7214c3a9474581661d1443187db22ad4566870872a8e8302cc8ac87408e3f0154040871f22b5419e02a9066a2ef0f3422e50c984fe43228bac13b034145ce3ec87e990ea1fa28b8c087051603228b7c05501661d04439872b00d200140fe516d858203228b5c0b30e821d1443988630e561f6c033800708351f5e3eb88730fea131a8b4c28d0191459e22184c0a2cb1da40d2516381c6171a8b0c02f0121457e0a581b48e9302cc3a486399052215431c50678442419a8adc49d00aa0f348ad515d80aa456e21e841ca0cf419c8645155a2aa02ca8acc8730fea130a8abc055087a1082866d0cd016545563a2872f00d11d2e3a580b2a2a71b8c2c151518dc60d9a81dc5af2075453e39787f8a29b1d04059514b848a0aca0fec1fd0419419e83382b490bb21ec42e867295f70d6457d514986b2296a8a3c055043e00cc03251458e5e1e5a8a1c393056945062d784c68f77214c3dd50d9816643640d250dd802a02cc86e87148fa3218c3e8513f839a09ba89ec0f522051f863df87e08ee31dc4059513b809644e61309137839a07ca3a1c743016540ee05984c720761d0289ad127073144ce15f826ea2630154066808d00ce44be397873aa25b0a3c1c5422d80fe08b288bc68b222d1dfe3bf886ca2570aa41cc512986b20e523bfc8590efe08923d9c87b0f651e264298788a1ab1ffc3df873e84cf020c072826721a9449e43487c4a24b20a438e5123851a084a890c6bb223f1b44433887b10f144763d0911b90b21dfa35ec68b0996147c2ac86bc8e4b1c944045119851a42fa88bc6990d754456444881790f6205a434c86b10d1444e3a480b2900721ec40151118d220b2c172510f85960b8a886c18b071d442e168835f0655442607190c2910b221c44290ac8e9f1d3c43a872ca20f039c0a4806ea20b12ec2d1472181c21c82881c18f05fe04c2880c22f0f0b02cc86e87848f0721cc3c150ff81c201ba87ec1c90bda083a3bac8630ee91da63b4872f90c61cba3d8c8870f6143ee062838ea1df1a4417190ab0d75431e3c290ef05651ce643a87388e53431c15946e98e521ba287cc68b0e5242b2878c77321d721d43c250e980ae43c23b8c74110e61cda390c08321d11c7e3f080b30e421d2a389c7710ef21c4c38f872b0fbe43aa87bc745016543ae8758068a1eb218c3ed50f38ef220a43ef50f183920832877c8750f2943b6021806e8f331c7c3cc50eb800e1072861c083218543a6020809ca1cf0194862c0b3218a1caa872c8530ec143468688770a1c721cc3b8475d90ea1d72870c8730fad1c6605987450e321f6c20d50df81661d7486ec8750e85436e3b281a0a19b43343a450d9a18a1d9286bc0b705894356025809ca1a703d409850d190e61caa867c8750e9d433610590cb8e3e1de20fec77901661c7c3a441f583ea006c0fe416d810a05b2864c1c90415431e0598793218b21cc3a050c380920272860c0b701720e3a85fc1cb042542f634c86e72177408c35c50258dce1ca6442872910ef21dc3684171810a05c21c4c69920490e1e1c480c3070d42e6062838aa16f1c0432286f68f5f1a54200856d09f51c9e39387aea12f425c3d850b58d2a1b02859c1d503ae1a2235ec4ef10121af4392c72510dd42c61f28498a15f1a6c35c50ad8d32426a844d0890f6142ae433879d90f61e72391c8690e461f141ca50a985420e52189c6a90d261c2c18986c0a14f414401550a58d421ba2851c19b072d42861cb82f1213f1f043d3c8870f4d4276401887b105d426e36186e88f3f1e7c1cb87230f8942664429097910e1e6a84ac2e520a71b44829879e90bf217c339480590d62012849c6a50ded1d5e3928756a123013c0fb508f903620d43db508d900220564438814a1172054844c88710c9421e07582c4a10b1c8c3d582f0a10721ac3cf5081877e41fe16182bb019141f614a8242a0f7159c2338490a0f316d4418c86910d620c283bc6a106b60bba83ac1cf039a0d22839c36f068941c6074806ea0df0d441a68b7ea0730f6481c506d828641ae07a8114a0d3045401281f8a0cf1dc44398792a0cb0d3c1a450638e0a41861a886dea0bf02ec06281b6a0bb12c482dc4310bf218043445059818200aa82bc68d0bd24156368883b20a721ac43e5051839e0744344504f89760322826c56b0929412e24e84c4a093039c0aa806e903f21cc40f5047828603d408b41bf8ad612620dcc1bf016e06e2822c6930d4a1b02821c0c3037541060748072a07f1144039503d89821f5c81dc8730fe940e604484b108dd40de0c381b5036e1c442dd86dea06b1b441ca887910f61f0a819c69d0a4a1af2818c5350da220544438876a05f074c121502d8d161aec2f18867107321ec41c502b8cf240a62b586dea04f155c29b50258d761b9c811c8652043221c442501f820a05aa80ec68b0a421afa80dc68b0d3a1af226ac4d309aa00aa80cc6c705a20d5c194501783a60a4c10d5015840a089235cc68b0d71) (ReplayFast.packedGroup 6 0x178292cc6650d71495e26b854ea2db0ae48b65255869e1b7a920c5592481494e32580c8a4a3449c1cb524f86aa0e5a926c23b0c3d492e11d8342a49318fc37b524785960cba922d11f0d71490e40c88690d714906265853aa21b0a5419f910c801b015c3ef90f5219643dc006820ca47f020c07180c883e700640f9523d8dba124291dc5670aa548e6026809ea46f1ce43ec5235883a4564034523384f60e4c1b252318ba21872917c03508721074916d15900cd48ae2b1856b02d6006404f52298082027a8cac0fd2329489e2ca922589ae153280fc18901fa05a22a3c547203d171635686f68b7f171436a85bea44703a481fc047207d48860a38130a43f10442b284fca43b135c2b185850a99486e0ab8130a43303dc0c08168a42f034c01d847d012148560b4816d020a1532909c2472281457e075915ea19b01f402b828502f64332908c03300d1466e2ec919aa41f03ac0da520d818606d2905c6af0de90c1617d830507b70f741ed86888f0b1f8420d43b780fe0a041938784846743ac11943b1876e0ec436f5209899e13ea903c853103214d2902c70f0779480e2258430a403128441a51ff831e03228fec3ad0dbd47ee35687030b1a1be28fcc44700ce47de39a87ff098d457e0c1915ea3eb0644098515f8766457a8f9d09f072947c632986f4a3df0534881801900dd47b631f8620a3d7053483851e9828606d28f3c4a30e8147962e585e6a3c7064c1c251e18ada1b7a8efc38d05aa0d221b6c36d0191413e0c9904e8e3706843b5871aa3bb174431151db899e1eba8ecc5b30981475e1e3841aa3ab190406451d38bd610c23b3c1a1011e1ce43b351d187aa103a827c29d209d473e3a8873aa39b0b2c19451cba21e425c19451c988fa023a8e3c56d09f9471601481f8a3870b8c3ce87c3072947062d981a0a37f41440fc43a5874a1b7a8dec029081946ee41a874b0e561f8403491b9800e106a86dc83521b5431e06f90c6a36f13ac08751b581b6431a8d9d113105218da8d2d1a5070905760ae8761046546c6191815c83f741440fd51af8e5e01a28d6c4b923570f4421850fd81ae111c87e51a9808a01ba8d3c387070a1ab48d2c29d0de9463635686f4a2ef07cc0e88622a2cf0f44225840ea2c31bcc14e838ca18f09dc863515da0aa179a8a9c32307220e128a6c3d1081d450e3c982b2a28309dc0e290c7a18e08ba898c6d10f920e5a1eac3d707aa1a22885c17d106943f625184c28ddb0a74376838ca08b1bfc82250f98e061ab42c686f4a1e71e9c3cd50bd90f220cc2da50a5828e0452834d0f308391dc603d877083fb015c0fe46e98d861ba238fc4a50e3d419e13c90668e270164389505d87b24172813c0d922cd221e2509140910709ec8a14881810245da43fc4af22a521f602c90fc90f71b0c87c487580f644c21c4c6c3071121ce027906890d7127c8ae486380f64582430c6c72215217e36190bc90b31b0c852406980aa01a2032c05500c9019e02a806680d7015403545398d8a14e229ac6c50a69179634685e48bcf1a342f3415d80fa0572105c0570415024603d8090845f01fc117415f80fa057a0b0c07d02c1107e02c841e883b016420e408d80f6023222cc08108b1106e02c841a88470164211442180b21082107c057041d083602b820c88af020422b445b8102116a047c07b011d024e03d809285cf1a4417342e58d220b92174c69105d113c634784f089eb1a3c27a44f38d1e13ca277c68f09dd0b8e34882e2846701fc119445d8102117235dc68b0d751b9636186e486531b1c194453b8d8a14ea29bc6c50a6d215e3629026865f1b1c197432d8d8e0cb2195c6c706551afe34586be89db1a3c27646e78d861b9a375c6c30dd508c603f82308bd31a342f445e18d1a17822f1c68d0bc521560a5918c90a721ac42f484790d6211a3f2c86b0fc91eae43587aa907721ac41d484f90f621823f8c87b0fe11e3643d878c8e2f218c38b481190c620423b7c8630edd1d464318750906b21cc8a647e790e6213a3e5c8730fcd1f263e587c88f731f2c3dc47a58f961e923c8c7cb0f211e063e587808eb31f2c3ac4833906a20ca40dc8351035202641a88088fe720d43f9484990b2212241ec85910791c76443871c9087221c42147bf8f7e215a415c7bf10551ffe3df87fe8fab1efc3ea482990522152412c8531049204e42988128ed7214c3b5471590ea1c523e7c8750f9d1b4644186d090f32204368486190f21b4242dc87f0da1213643e86d08ce72184339471d90b619ca316c84d0c59005638e80148e371c6c00a47178e2e005238ac7150029432602b90c8a3470384020806ea21f1a4488750b58d4e42d283ec08720f911be044846e8147020c0514243810e090a817c087205d13f634a84fc813f020c04f409d81060272050c0830141140e34a850289ff1a5427f44fb8d2a13ea280c6950a011b0634986c0a03f021480f416b810a05aa0b4c08502d105be042816ea27b051c89e5041808a41028d0c7030dbd467e0c1814b026146760c1814321a5466e2eb802aa3330d4413551978cee188a8cac183029204c28c9c27b01b60e4c15751078306052488350ff808243fa8c8c21d056544962d187bd89ae154a3c4c63f0df71c0437d47618f121d821e0c8290f790ee61e086d707711fbe3df87eea0e3011483847db8086)) (q (ReplayFast.packedGroup 6 0xd6c42c93bf872a4ef63e4888ea777096416253b9869a0efa9dbc8a122214ed6110821f1f094ece0fe93b18026108a2a1c54308dd4ebe39887dd087a4eb620d800700cd48ce0bb92328e2709e40fe420d8e260832850c17b21414eae1a78344a7530f1c21b841aa74f070c9d2c28704194e8e26091afa35e1fe29d0c04101c201c29cfc01d004600a49cec4d509fd4e6e3e887eaa0b341642185399897210c29cbc70123e14e56245939387a611ba9c8c6af0ded4e3e1b7859702e14e3685982128fdb116431a88290fd905862998160a2a305fc1449150a717038c04e43e189b20f84344522784fe083a22fc56708be489a9c4c0e100e54e1e117878b0f7e18d299fd33f0c694e160cd9383a4a21afa9c0c6150d114dfe2c687030b79423e2e886650cc648c430f8455045614d48478328a54b0d34952537d947e26040858aa4a6f7085401080c8a6f3219c41c85e0a6ef0d3436f53758c8a1aac37a5373899e4dc635a8688a6db189c9b6536f8e2241822f3c04300e9104e1f7841309e219b433885e7268a0b92209c807101620f43d2841291c7198c33288e2a6db0fb42f0536b830a4b123f9c467092d12162e586270bc212143f9883ea6d31ad428953678aae15d429a53658c52079c1548256a6c70d6c1cb40a3809a028a8eec089010e477299bc691266d4d864208781044942de35590b69dab093c76a535f83ce17a29aed2c70b6d4d6e2b59330a6b306c41e153578ce64d5640484eca6a7202433953518c5e1b9a9a7c2e5269b1e9443886b8920f189c483534b8106005c043802103f209c29a4c083010e09ba9a3c5e3268b20f43d0513386a244ca9a1c2c905c94d062b49274a67f20a4889533d8542197299dc68b06be0e2299cc563036d4cde829910ea66b219c3ce910ea6674ccc0f281ed11f54cce47881e712394cc6044808309294cbe28c88eb899613ba2fbc089010a15942fb4893912622b408588cc91c713bc45dc2e511431e9440545f789a2154a125c5f70496007c05e813111424c2447348a1862e239a2fbc8bb049622dc00f80bd017e00841c288b305a2239c45082df115a17dc17887a90f3a0b8c0f588de8bef1a9c34986a10d4623ac47186ff21261be428385f70d114c8638393169177092c45b801f017a04c445988e706ae0d7c45d9321062e4c5a453c85b107a1782125c8b7114e092a46cc017004207e2453c8b306be4ca4475424b91b222dc12588b30d3a1a2c453532d85e2409699386ba914f15543638089010e4cb445386212652237c31788eb0c524092996c6dd2267020c0439132a6571b1c42753298112021c8f6424b916623642aa86dd0d1622dc3638083010e0b4434e88bb05e21ea43d587b3109e1f1480c83950542092c13788a691b34c8c46c88d2a63f1ecc3d448d9a63e49d445b88d911661a74168868b0d8e022404388cd1176132c1ab82f10f5221742e4862291b302f400f88b70262236438881b10b824c942b888b30d3a0b44475835f215a4216842888a91b34c7c45b88b324ea1a74168868b0d8e236446688ad0aae132c28b901b10ce1e7442e884f221e177446f53278e4e21c2992c58d0b814c8e04480850f794c8645d870511d54c7e4568107116e0b2c459931d8d3a4c6e17293078f4a4c1a98cc02f00ce44bc43153178d4e1b0298ac85311154c4e1a882bf07854c4694284eca61f18fc32e530d8d161ae4433930b9072213c33385e2a6131a9c38586c0a60f21c435d53058526074c10a5303851a4bf2591cb3716560fb4591530190ee1ec419452ff83b2076c34452fd83960852901c3d124054bee07583b305894be62f68420a5ef159c92b52f58102129c41a52f38b561602978c18b067e05a2977c69f0dcd4bb6075818501914bae07592e9830e03227f4cfe908863fc2973c28b04b24b960e68242a5c7039c8d452e1808a01c296fc88510c94b76213802aa5b711d42398ebaa5af0c7c353818525ad4b66916841aa5af06f438492d586321b02969c4b90de90bd60718ec085db0bb433282f4a5a300bc23a808ea59f14cc22b52cd809e046a965c28f07094b2614782c4a58f20cc43c51b7807e46da962c087052a03223a7c44509d61d3c03352c382060cf40b88597070d1d3e3a7810ea5831f0c1cb52bf8e5a4af639c808ca577014c0fc52b980a600aa95bc7030de94ad62c68386a567174c3598688a5630af41a892af813209ba956c277038a091c11752ab818e02ec10a801b00e54a36258928ca553062c19f829507094a9e84187c4a54b0da416a8342a5470d7c80d902321354a86147838ea53f4084372529d8b96178a94dc843106d4a66419888ca52f1c2c36f52958ad21b7a949c56909f5047e07b81688233047c00c8118a5230a541c6528f89a213ea946c3d90861104e173866f0bcd1026204801d08254a2e38386dea5130b24943c7a505c54a164048878a50715d42ab85b6a503159426884fca4ff200c41c85e10cda13b2243c56107e6121a93ec4d10a010cb61ac832ca4f7133c27f52798e1a171a93bc2c906b60bc293ac4cf09f949ce233921ca4e31ed48419110a4df08ec832526d86aa0d12935c56708ce153229cc5750a7149a6404886f0d71499e03e80812482132c40c880509dd499634c86b8a4c70a541c5526190ce1ae292fc70f0dbd49760cd85b8a4b34964172525b87ca) (q (ReplayFast.packedGroup 6 0x1af608586bcaa070c846e555018d420d6c37354ff8d3a1aeaa7ac37b29e953f68b6865ca9f71c1437a54f98d62144aa7bc6b10c1153d635786fca12f425c8e654f38362532a844c359222e42248e650aba22242ac88b54f18d561822a60d4c1111553be091802aa9db426437354eb831253a607e816aa9531ae4433879d100652a2a73c67109dd53969e986bea9731b0ca5c54e390ce1afa9f7c84f109a219c84193ef0d754a1694284f2a9c31a9c28954df8216261aa6ed3df10cd536e2659366a117132c9b386992115536601582dd29af136c344508d8996490484684eca9ab0d549fa54d3821625d23a0c0df0e8153462ba93f49fd33fa474554cfa1062062945c6932515533600e81f8a9971c342e1508ba1161aeaa64c42b28cd4a5e3499296a98f20c435f5247a48e425c88752dfa5be1ae2a62c35919794fb69f6901aa987494480d54c190d2445aa5fc68b0d1e30aaa5ec2bf282152ee0298272a973213c4339116a96f042c4bf54b58a2a145c54754b38a2a145c68b54b189ea228417454af833625baa56c6a50df152ae0e681f89b87370c2d585b31b893cb67778f290b5e3cb2a4fd49f0f6952a6277867105c9529e36186992489447e88f86bea94b1a6434e8bdc9b87370c2d78e26a9470c6c70654a18a2a145c608549f90d249924dac5170a3226d29d1c0d927451fb625487eca70b14949c252a38d424a8a90fc053243d486e0c8921a876f05ec1db545981b25162a11c0cf28454ebe06c93ae890b0fb4242517581aa45d2979c4a125e54b0e0c992c28e3f036438f506781ae419a99cc18126715036078940ca3fb00e48fe471580ae1c52997c559265d05860be81608fe7159c3f953738d2a4dca97cc4ad25f1472606991c8a5db0a3c97653258e064c9229cc5570a71221e06e88869107036c441487f82fe21fa43ec28310f921d6017887487131a2c1c4546d83aa51b2a2ac05328a94e3e24e938ea8970634a25541d831a5072a1cc0e528714c4e3879312a93b0d6c42c516183264582933c55924cd47be07491eea30703848c1549b81d245ea431c0cd10c541ce1a69072a0671a2c819547b8e0a51eaa1dc5fb287552663849316920f18ac48354978e024dd29c4c0412711151e0c68546a1271bfc849502f852640ba4a5c60d129552562f6820ca92701f403f9246a92312eca47c2970191523634886c710b5522e3408342a91307b412a5487820e0ba2a42c2d5061d520e41d85e2a90316142de547fa6d24672a3ec4d1252551ee1b89390a8f3079c314929ca8ef0a3410c547583ce18a4113929d28e720e43be52d9804a00640fc516ba2d6000c00792d8a8e303d400c802728df103c9ee840ca8db0be410b546b8396085a96bc00f083548d61d192d6883f0f1c20f5193848e464a106d235041951a625d81930de6168a913c1c9244d519e35684d70b2e144aa32c59724ad518e38186f8a8c3013c08e545f8ab2158454a545d8ad213f2a2dc0eb0b7d2c861f983ef164105c60178170a8b3111c2d984c6a8af070c142820aa45303849144117808603d40a28116a8ab096489b545389a2153a08fc18d023d514606984a30ee1513e34483d5289b175401550bb8d3242eaa08c70f0cb94e3e1e4847308ad4afe1c7838d069a0d222a5c5fd273105c606692bf00c90416082854b02e144360c5833f052a0bfc07e8385221a05c426b938f0d5a144a7bfcf7f044250428f4c18301c647a2905c38b24160e12a25c4b30a92168aa24c0fd2205511e2eb84650c395116a229447142a07ac513544783ca079c51f544593f228340f689faa6734ce40b55443803a0452910c0f505f64882a20c18f071950fe0e5821aa87b08ec135543b8cfa19dc34190b3051a0852a1cc25d286f013404e5435888211f401d80d3093e0f1c9d487d921ea1f3c3fc83f70a321302a19c3c7093e485c39d9431a1ea106aa17c04708a201c2a16c1b726de06d2a15c6270bc14de634d85cb26f21aeaa14c5cb0d76219c41c885d0d9217829d2c5ed2749509e2b68500a84b156426584eca17742ec3725423806e1d9a389c1c30e2550860839340a83f1c8c35f52c7a58e16e2a0ec54902d5506e38086f4a8331c0436f5417a502102aa0ac5670929504e1ac93f4a823087c7c3471580fe072438a540f806e033c047540d806e043a8e7c037019e473aa05c56d0a0547f61278090876b0ed48fe54098e961ffc2625407905615faa02c1c304151c9639286bea8071e941745401887a3fc29ffc4471fd54ff60e481fca7f718a40f682e927f34d142f450e984fe43a29fbc22b20314fd696f91168e27087438953f3899e4a4a750d307268538e675084791c7123ae2ac88eaa69b4d3488853f18ada48229f7c66505c94fb6433879d26854fae35c871d10c94fa61a8925ea7cf172c2f053e59f3a087c7e253e38bda3f129f0c70f26ed4f7e3ce82e8a7bb15b493a53db88723f9a9ecc6990dc94f5e233861ca7ab0d6485653d390ce4f463ce82e2a79f07ac88751cf811e473c08753cd9fc63a1a9e5c55d0b6d48d6009800524694d7e314935ea793178c333884c9fc710f42218fe2a78f1cac870841aa46f48dc047522f821613d28e1c2c923853e8e1e3922e8a571cc4409852a9eff3dfc1118fa29d07087410f8e82a78b4d1417153c3a28a0aca94fc7cf07ed20b694f882ca783) (ReplayFast.packedGroup 6 0xdec85b567f86f647eab3ec35b072959ce1f99672acf71634a4b557f83da55fab3cc36f23f555f6abe8b5eac9f593c12b5677a77a1b9ab3ac7e90fed532e2b894caace70fbc67b567187e659c21bec37d0c961bdab38c3ef19dd59be38783beac2b0b2427e810721295136b0a85e28ba7174ca26566d87fe1402b35c7ff0ed959a6265926d90ce219440b902124da14da96fc69925bd599e02981faaccb115429a511f8a2e1574346911eacc7037c26156618e021bdab2fc59f0de959763809390acb7037c13e8728a7d71a749f55659914213caa84c2c92a11563e0f6958eabe707acaf9558fab1e2daaa73c13705d1201628c810b109a425440294e6905b20b42db5657a93a595684c955aaca71a44374866521291b0618a86c0aca31a7c374564f8f2221024c5c1e71315215e1f78856ac9b428c997d2a705c9109610285f087c710941f14857a65e215ab25d34705c5493e0cd924eac5b1a94b16564986324c5ab23c0490235591616488baac87148c680564189b2546ab1fc4d9084e0f8aa53c68b294d58f626c8688a65f206440294249177042c45d932ea58f12fc963529186924a441a2563b82164cbab1cc2c92129566628f9598ac6f15c437c563583360e62934c69d24d158ce28d83eb24d349a4a125079a0f21ae242bc4cb10ad4c4633193109a2334444ec54a18a2e146c28f89d29a23146428e8d109a8b35142908d0299ab351429289ec998b321428a8c6a93e727cc66a4c1185520e52605cc0b182230f428a8c2a9817302ca508521180d302e605851b184927ce2908cc493d731d428d8c6693b327cc4ec851513d558c6b17834299171a6434e869b1915400e2af8557182d40061a28347010e58ba7b7c085010e0d1a7b5cf6b200216cc7b74f6b8b5a16ac7b54f6d9eda3ffc2d79002ac5f0b6c16e802aa12b1a4484a562d8dfe4b52b15c3430c2e1a22b14c70506de1be2b13c699269d4b1e29192c6ac4b1ad4a42550b899219c4a8553bfa77e1b9ab11c1e505c5542ea858500ac430b541bd8344ac3f0b541bd8342ac3b0794aad55398d3a54e2ad0c6c52b41513e01582db289d559637f9564ac37133ca705619a22e585e81688670cde4f42b0ac6652789584e36186990c4e4482b08d4dd0d7d583e0839274a90f521c940560da68a4a72b04c6292c114a3e0f681eb15b5354e2b2928e9a5f354c2ad85571a5d354e6a9855f1a55582e2ba949cac1307b494456078d6658162ea8688ac0715b427d560183da07ac57055ff9576155c55955fd9832156c61755fb8d16447aafcca3d0aae28eaafbc6950ada4f82afac4bf0b6944863459120abe707b456c55f194ee155c53c52458d164912af7c685068557b616a9372abd7159426884fb250257a61e995e780a21032af1c6992bc557962af8ab8abc71a6c56355e183ca2d22aefc6b1289d57769a382e8abb70b541bb8342abb34f4c52a55d7953a157c55d55d581b61c4aae9cab70abe2a62ae8c1072501573e2af8a72ab9b1acca2755cb957a157c54f55c9947a157c51b55c78aca1344ae2c053009e1402936d0ad02b249b2944c6912511570e2ad8a92ab831a4442755bf83da564aadcd5b9154156f615087238e461aeaaddc69b224156e62ab8aa2a3870d6c8e155b78c52213a846c559211956d69aa883eab671b740b58348ab6307b40f58ad0a11b0fcc84655af8ab2158469455ad8ab2158460b55ab84261822ad4c10b09dd569e28a83ef09d9569641d87c4ab47156455a55a189964c429f5c2c927d5567e1f9927eab3b1994171559b8ab2157455655998216238aaa2c5172a89565e7788f050bda3beaacac56b0b79477e0b591df068d564e0f28b36ab2322ec27a558f83d62b8aac6c01b2245562e2ae8a529087210c43255898c5207b42e59566ab0f172c34d902cab0b0b24351871cab071a6c5ec55818a2e30ea854c355215155fe0f58ad6aafb079c577557ba68a0ba2963c19b258d55e628b8a88aaef45a432e53118d1e4c42abac10b12ed4f4e9e9901aaae7157451e5571823236923acc80b0eb20502ab7c6650d7555b634993e0aad7202c3ac813caad31ac42158512aacf4d1caad55658d4a1bd2ab1c69b0d755586150955f8c5e1972aaec1ed2ab70b241715559a8061b42aabc84d107650aaa65c19529954a2694486d0aaab0d3416a83690689554eaa88a930abe2a8aaa8c5610aba2a5aaa7c04b013d550e1649542aa8f0d6c89842e7907e21043d288092a8e0b9aaa6c2a104d5552e1f9942aaa93145c52954a98a2e238e47194a8aa8f19c427955458d1e447aaa1c1df05c5550625a865caa7f07ac94e4485897e1212334c7a30f4a2024368866909e554f63139378aa770dec35786f8aa731a4492255378cf219d428951df82d6477aa45d48b0df154d683295338686062c0b55531a0aa178a9e9c2c927a554be14e865caa5b026c137552ba92622d2a94c6b10d11549e88882e505923142a92c65b04e5548ea6e86b8aa435484686852713dd5486290852513a9547e062838caa3b198c84d48318b6e20c435c55198112546427d551b8d5a1a22a8cc3d3005603dc27e529786a24a5aa8bc0f702295456345868d1885544e90c85c0a95b1bfca56551186b6530aa87c18b07155436013801d0235542e08382e4aa13042c17255078d321af2a82c6930e121b7a89ad1350d71)))) (q (q (ReplayFast.packedGroup 6 0x18f49185495895a5252bb7c0cd00d15db60bb80dd0e955dae35182052df94d8e9de9362aed32d3c57b81ed15c15d9e0f281e718855d96bb28bd703ca2dd2bb2c1eb03ce2d52ba4c0332e915d8e0198066aec3008c206575f805e0232baed69f022908f6328823d0c3d429607a805121495d6e07a805102295d6697f8242aeaf12cc2a49392aeab12cc9c9575383a61d1aba8c52f02d55d3e97f907c855f4514157574d84f64362ba5c5fb0d115d261118064ae8f00bc033574380325d0aba2c2d10655594e36196529dbf128c2568edeae87009c20656a58052009cb5247d58faa1cfaba0cab91306066c53e41bd81ce060c0de51c195222a242ba8a869edb03748e04f6b9ed63db2b9fca531416081455c573d83a60a4c1094d6d8086046a6a3cd611a8e145c6b6400f801a1074007801303f9476621d91d8ae77015c179573988ce48eab9bc5630b12153ab9ac29b0431585e2b29464a89b585c330944cac2f585c35d53c381ae4f0c03453eb8d224faa5bfd10f16fd5cce24e84c2a61b1a3498686610cbe54c298ad31521355cc6259846e933f5cc44cf851713355cc6292851f175520862bf815f0eba2082b97c56d09315cb6aa086410c395cae31794bcacdf0d4415f966eae53014cb555001a00203f401552c78d424b1a842c6a1210a216284ed09d09d95c9e0db81b50ad60ec28aac05522a95c963029202adc700c407880d502be5b8c0335723894a0f3420d41db8486076c30e51758b5a05e48ba572181fa50723a7c183029606da1d5c0310e9d0e7e1d5839f0dbd5c7e1e384372e3b13ac1fb5705ae0a1f0ab8dc63f0c3d514e2b29452ac6f58dc2db419f82ee067ab8cc3552c6d5c5e06b8068ae2b15c42db57138ba24932b88c55d2951589e1659626a1334264888570fa93a5c369de96a2ae17157c427570981be0e62b83c4550c395c163d9970385960caa413c3c1104d1da616882ee833f03540cf876900cd20c62ae851710615c06a8096a120ed542e3ce86c705961c7442785552a155bfe94d85f2adfb0b441ab82eea4970d3c92555b9a49a08ecaf7477983861de4a2b53af893e4eba1bec70106f9566eacd95b8a87b0d3ca1e51fd81a247f2b6bc5632dad32e63618cb8aa2b1a44a8a46c18d521c2436054298d1a50a2850c17521415bee2f6906927495be6221803500cd5bde02290a6ab6f1a34adb52998b6a4a6484d530b8d1a4c2a15bc2bd056e0322b7ac55b1099494e2b4937ea4a3494435d46498c92494ab79c591272d5bc614892eaaddf0dd41b980c8a65f4cbcb5156ed8aea2162b75c04700e940be30f902f0c115ba60418089092d5b9e04280890aa55b961808688abfb0b2c1ac879ea007400cafe55a18ab25682b71c75d0e595b8626584f2ad5f15c42e049b986b226e2662c193071527ae4f58cc499d75abc6754171843e05c2b1ec6b52c795b7e0c29290a9db0d64a76910eadbb149469056db8c865b1c32e56d98c86187ab6bc58524ad56b6ad68c230ab63052aefc4cf2bbd5b561659010ada7508488841e983d2443a65cc6c50d8e32e2b68c63d0c3d4ed611591cc9f93021404383489f070d649da4ed59f923b547c156ab81125aaab67c5a32896403e0c9834496db0d6c1ac8b6c9ffb3ff4807501186b20caa7fed0110dc63ff22dcc55d0b7102fe05a80bf05895b36187812706412f761ab8bdcad972ec49b8c4d726e15b268928550ad83031cb6056c785160a4430f56c58516090ab61c2a90451435e06190d6a59339f496456c181760b128e4c03b23915afeaaa831cad7b062407e813083e700940f956ab87a600aa64fd6ab193e146c65756ab8a2e5aaab5dcb35040a3502b5cc2bf04e55ade2ba836c98cb0f7c23749eb93d61484632479f8f3e0b8a298c7b310ba14c419554bf8d2252fab5ac29904295ace25b8430ad631a8493b56af99860d5c64656a386b20e5a9dacc11254e443a231c46309214b1eaad90f324ed31966328c670a2e31aa82cc6b317621a22630d6a318c1398e018806696130f4482c4b07960e2c5c1ab8b1e95fb157c9634afb96122bec57e4d139a26398c9da8f7cad5b079411256ab8a42326ab21c1e5221d39f605c80b707153536311864304852e565cb851717292ec616b8d4c97372e6c5df8515176135ae06284309a27344c73e4d4d85b200aa584c35b06be2c226a2c29b0429344668889d10a4a33ea688c51f0a2e274a630cc9706be31824eccd1113b2590c6a14d13844608747374c4d8d6a136c16c86888dcb1b9c62686e499c715c41b64cd99a9a344c6a24c4daa020d6462785751899331e16594e4998b331463c49f393e6332c66c851519c527ce4f9851b0a2e331a6a6cd1f1a9a14546b54d138a36145c68956a99fbe3f4c1c98f66ad4f0d6419449c786ae271a73ecfa1276a39f2b52c2df07a945ae02c916a991f014408d4c59991e0d7c62c56a386b60d6462956a18f56222ab4fc0f901f61a22b4ec18507155a6e18a830ead33443c1ac9096ad2f0b2c1648c4ead2b4cd488b5655acaa5402b49c20520ed0ede0e483b6ad232d341028d66ad1f2f341af8bde86db53049ec436b86d60db2b46c5710b7957760f695dcad1726ac2938c06932f5a2c28d851f132d5a2e5ca852713355a2617084f2a7f34fe41715687a3ea144ab0cc1ed2c315a1605c80b707195a0e147838cad03) (ReplayFast.packedGroup 6 0x2d8a4a9c053238a103a0cfc19f12a61a4c51e85171485224e2f9884b05d90b8694795e11775067e4e282e1064a224c4a9819f2fa2263cbd581eb1415263e34985a50a2e5eac15bc1eb1421067e083812505925e9c34981570636043427581330cf6263c2d285150a2e52d4bd593d10f52067c33086a10d4617945648ac5108253243d294eb221e41cc536419f8d2628441c886770cea1b6c369867905e20bcc1aa81ff040a0efc0cf82b71589263e164810702ae263c34e89d7204a282c1788355136d263e16486930db21b4c55d85c126fe26dc2b8898f1591275e083812505921a4c0ab831b07225e9c08681330cee19d436d86d30cf2146c34e902505e20bcc1aa81ff040a0efc4db819f1572263415bc1f5085653dcbd282b6938b049c19242e185c2254a4dbc6d30db61a4c18d83bf024a5e9c36c85c1135b162c83f419f9af236e40cf8dcc85c31a4c17085a5135926ce33782e285c31b6436985c709c613ac349869513d6320464282e10c1a320a4d6d54914b1254e192869512a626960938a4e92a70c94083889302ae5f444d289530cee19d433d86db0d261a5433c82eb06365e9c4d68c2b024a144c34e85710d76219481087a7136e26cc61690ad06be0db45f2862f068a512c30e49b38da61b6c1df8695184e2bbc33a859f0dee0adc4cd89b2936f1a543498c2b0d3a0d549fa82f1185a0b441b78be4935b26b4bd849b389760adc0fa8dd50b6636e24d6c2c9064a041c44982eb0d26055c18d869d0d76219c432879d0f4e0bc41aa955b2cde14de4d686950a6e2b5a4d6c6952b7d254e33b86750db61b4c34986950cf2254c6a18d3f184a04940938513063631d4164869d204a0bcc17881ff2d760d54a7b83bf09760adc93f8baa934b5f4419281071126055c36d86d30d261a5420a850d024a049c18d97a71b82350c69f8c2518ea1a7416489a5085e40941788355210126966a096bb0b96265e2f982f310971c9c425498f86aa4212449c325112613ac4c78451029a38124c7c6d90da6171c4c6c693296a2aec28d8a8891270c944c697d11126263c19285b3029a382a449c325131a224c0a68dca9127269402281f9039a07d44498996934b01140fc81cd03ea1b6c9c4904104dd265e1928133086611440a68e051c16381c2d9849f0a524ea4870880c931b05346df48938db6113ca4d938904dd14de0f58bac864b1b6436d86d30d260c9409b81390a6e147c29288931b7e35dc190831d05fe0efc8f58db90b8e263a449c3250a6e147c29288930db6265c8d192e301ce26344c781832f6606d40639445056e09ca4cdc1e716bd263e34a8d3f166a07ac612498d81ce01dc4c6898e932f0c9409c8d7f0a6e147c29289970db21b4c34a85bd1545265e34a8a390d2a4df40c1869306421b645038aa326fe161455594e92f3e5afc531498f80de4b8c0238dce931b468c9718d93089e3754a1a8dd08a6f5eb4bd84325864a1a4c4c243258cf61b6c3498695131a26ac4da89b1135e13ac27184e90a365f244d389b72f9a1a642b88585135a18344d9911727ea50a4433926d102e26941928536931b5f3c4c68695131e07ac36c899707ca266c4f4860d13a20fb4222844113ba12648c18d88933719dc33d86db0d2a1a6cab1958721de219431482cb2042266c4e2924d047618bc31f834313da0d5497749978d2a263c0f5899713d21a6c170867121dd265e34a898f0cee18344e8852113ca5f244f6979f2c322714b68899a931b146c27184eb2f9e19dc34a89f12f962634170979f2c32275c4e189972da308ecb6849f1af9e5f4c27184eb05c218344f857d389d2138cbe7867b0db65f24be685710b0a25ac4c3897d2f3e445c9368972afa31b6493c57cf8d2a4df2be6c6d90da616f2be5c6951a225f244ed5159a2b25c8a93fc62924fd5f2636c937eaf8f08ec95242e18b961a6c35d942910ce0b8441c85e4af671b6436997b301915eb6349851f2f595f160c992c49c2f11142238e16a81f1ce4a074e23813209ca6e0cdc31c463702be1d0e10f9940f681e97229c4716b42d98e22af83122c20857ab8d265eac560523781a65c8c23a9236af7f172c45357bd88963812bddc0d92df15ea601197a8af7306a42c785c0af6f1b6436997b2adb319dcb6c52518d3a4942bdac59f272d5ece2c585bcaf631a4c34a8aa893e3145c28f89f0af5f2aa4bd6c10b1485224e34a8892af571a545528517156d5e9e33d86db2f4d5ea636c8695002e022424a8410af4f3f2412557a58976144abd1c4091b055c7e01f971eaf43174430f579f83d65a52212c6a308495e7688e96acaf371744326861eaf330d5c80c83952a9b08acaa651cb8596472abcbc29927195e5691d811f823e153293fc1ed2899498693f9260af2739ac21f8f98a37b006c8de577daefa49d2bc8c1eb28995bc625d96f0af1f1ab42d086f8af1b0d7c34e8769264e445abc5c4bb096648c2807c18d201d5e2626b8c648ed308143b441a38b5e068abc3c27722fd0abeba48223055d586634c86292c315e1634a85650dbd5e0e2ba93d8af03158c0b5539b8dba09ba1fcc3c908b24e6c1fc4b5797062d5c0f58acea14b133c93a90a509f549a628b9268aeff4d042b4977d80a213eabbdc35f05a20ca2bbcc23b068e0d0c3428103283a188abbbc5d12da15dd63cb82b2aee703dc07d854eaee3)) (q (ReplayFast.packedGroup 6 0x52c7d180671d5a3aec016817502f205dc7558ec51d72021407e850f0a0e0e8482892c307aa00aa02ec0d500ba3ab438a80ef233d457eb5e8eab02ea41a68af8eac9dbf5edc21992231d76113c75e8edf0bda0f1c83491eeaf6f03a4bd9d4a100ed47be9118ebb01d201fc14380570bda21f425683c705d6441c7568eb723de053475c8077086610749368ec0a943053475b44238bda0f1c2568422a013112c2a54e9b98224a9cb114d118e02192432e49e593ca3a6c21e900893cb10d421c8ea293b3276468894a10a4e14844f256c99342278631589e0974f18a43138ba69333189c4cc4d3f8a3e149469f4cd799c2145c66b4843aac6210c95e54c5967a0d645874ceba98a339a5c3cc8919d20d5c65f4b7b96da317c1af8c9496db0d6c1ac8c50939b27345b78b7b06be2e424e6cb6d16f20d5c5c349c78a0a142c85949bf937e26e2303c6072e6926fe4e389cc937326e44df4c6198c233aaa81d01b1911324e62e835f19254af62e585f2a35f0d3cb645147894247e2868c51714f13c9e28886889c4b25b4510810b14293846380978e9b434b6c7904d9f9b3e3c9c23c8ec09b3f11f42398ebe9b3b03648d797d09b33036c909425daf663832046c25d057e0234b6881272f55097616082bf0fb636640a68dab057e0b043ed8d99029a09726ccc6930e6f0c8439b4d97893e16cc21d84c69b2b007421847739bae067c6d24737af6e09760cf8e0c811b097415f808d1b2e1cdc6c8819f1b3d1cde0a397d4811b1dcca818d9501b21dcc36d873700661a4c15f824502660c84bea808d0e7643d43978069043e378432b97050c0a38442f58e07094610826cac693057e365409983211c1536563b9824510ea36723b9c7370d26091421986570c2617ac6ca8d9d1c4a1dcc6f586051c3610fc7104773819a00cc10f93a7257a1dca6cac6930866184c32b8737057e0364223843d1b2a36646d08133064238326d0c6930c26451c6f686051c393666223844308661a54122872d0e72218c23884091c3136562f597d51b42366409986051b2a087c8a390d1274d5f9e0298410a633033498c57e5aeee184abeac6930642365a39bc73704b25f5239bc25d1b261cdc15f8dcf0266540e12288749b9f1a4ca81473784ba364c066807b0db609c402a86d90d261a5416082450866184c32b8dd51bb6110c21e84a31b9e3744204860508e212546e3886309620a1c39b917102e620d2bf1c3c92fbd5f86bee84c2af83013434a97c0afbf11ccbe897dd8fee5f6e3f48458afb31e0c11757d780a20472be0c3d32f81097612e97d58cee195c30f57d380920472be8c4732e655f3e0998118af9725bcbe4c1eb12d5528e34994a2af6f1a4c1908daaa3f303648fc57b3833e36aabd8c1eb16995eb66c5819f1ae95eae349831b1afd5e9686a84c2ae0b4c149818270ada31a4c1908d7ead9341940c58342ad7f06a42df56bb98ca11bc16f86889377260c553810b148126e64dc89baacef537c5225577aaee25aab02c6850c2e4afaaf0c6890676188a627c35906b6313aadfc55d140d55de505819b1401336e2d1932f019132c6081816898f731ec658835719b5552657495b11639095631582549727189c5c95529808e01caa74c0e900ed5326244853d2ea952d600d8029081d50a62679528a81b007c00b8114a7a30b2c45d5363a6c65272997c0c1017a022404296c8a60f0d347e452e186e247ea88ec2cb265d398687a97229c670b547e44e31810e021416a90649c5f4474887424d9c62093471782471c650936124824d1cc14a3e04480870c4549b63f0976c9cbf021c0428e5e9cf7021c042834f068d397e1a683469c6338c472f824f1cf547ae0f594dd222d0b7e014802705bd47163559604a307299c2ae8a62a1030d3c12e828f0692062c06450419552157455d50258d9e5e42704c55d154937f6532855914c53706532855714cd36de11d834f287a350e13880e5013d35062cb918c99f70d64b3b96a298eb4c14a1d861e98570d64b8296a296c7039c97049f188c218724dbc6770da610a44db49e9907218269e8866f0bc9107e313944c864b036406b8dfc833f067c192814b029227c4192819f029605246bf80310266382c06c80670e561cc487088130c120f9427585290b56383c20f898d8a1a114a20fc6930c2614342f5841f1c0d18260cf8325029605246bf81330062382c06c80670e5643844f481ad0306182434a81272f4e2d8c28697bd1c1e26342d58cfa96c719dc33a86d30cf2381c28997231c1212cc4db49e9864a049c4f449f19afe111c70549e9833e0c940a581491afe00c40c1860902661a4c0dd80b9019603ac0718df51b2e382c22380670e561cb4398873521c2433c40987ff13d213ac4c697bd1c0e127c21085eb0432378426382210a2e28424f4c19f064a052c0a48d7f088e04cca0685291b6e16aca758e0f0a92143470497231c0d18260cf8325026616940d881a9035e052c0a48d7f0062049c30484eb088a14a4409873100ce036470549d7958607ac50949c58d3a4c1caad49b7adb60322323c48b24711826bd397c90cf61b6c702860908665ef4bd997cd1c0e09d42c28e0b093e53a406c916b1b6e4a440bd83871c05182633b86750da61a4c34a861308125edcaca80c90a1a191cabb8608833f1b6436985c7033d263e5798c3903ce) (q (ReplayFast.packedGroup 6 0x7ca6b92ed1d5a3b0405880ad01de16bc2998161280e1d8a15eceb104f23ad4094801f04ea535c1428eb9019209fc75982871d8e00946c8907d0c2e0af46268384a9af3ac413f8eb3050a3ae41438ec704ea04a46c8983b307a0e3c16c8617061a535ac1ec2871d8e12d475f84b91d7a0f3425d8ec504fe3acc1428eb9016203bc191833f1d5614cc0b087630fde1172c1dc2870ca63b1ac1cc6f50cfa1872c1bc0ad02fe1c5417f8eb8b06712c4c199820b06b453c9d35833b06638aab7dc17d02fe3aac75c983302665beac19c035228f16ac8a3581f80aa16ac2508749106a1fd4813981f08e240e429780b2b063075c0e9861eafbb128c75f8d9f303e0f24bee582f82f240eac16c4a31d8160ae251828921ed60a602b8eb300fe1cac41a8eb720d33ae40bb9068b04f0884b8b58258ff2221ac11c4c108e2602481c581f8e923afc6cf849d09816026297857eafeb3ac40e18ebd274a1dec3f084ad0bda47bc210530381aa04ec0334745887a12b43a2817f1d724c0c2f597f4a60710f425693032feb1d2476185ab303d4c0e2f68eb1061651da3a2c43d0e9212b402c828300fe20d439598090e8a17b475893031d5e00ccbfa80688e8b01fc14184ad00b21d243a2580980b21d243a587e1301104a6c118e2b025210cc76080b71d8654a42208ebab04704a476084471d8504a60949822b0331ffc44341299d821d24c0c81831d5a04a4758805702e60a140c8903b1d891d2606c80dd0e91608e0c78eb8b043480c75d51d7886a475ac0fc7d7084160760a68076b03301f40c48eaaa943036c06b87499d5a40fc7154129825238ac9c394a08253606409481831d5a035402a81911d8a063c75c874902e6019439793872e7a3accc0584a11d8104a606180bd1b2200cc01a8eaf1d76072c10a82130d660c2409492b8ab1b181410a54a18186084c05b801b024a01ba3a4c0b701861d249c38213003652840374749818638ac3a492fd2b191d26715805502e617ac2ff86051d8e3af4256818f031206440c18eb91d563b1475682890dc601f406a8748b0333b0c09d81831d59605e06c9154b01317ac8ab57f5851a4c0cac6c21930123aba9d4c0eb23114b8e24e83c908b1441e24f87f921ea4ea281fd58d1d7a5fd476398171d8640fc824c49f1d8140fe073903f1d76412475897f51d8e5d4c9d487df2196441c0a482eb25c66064757558d889e5632c0dc3db086160660e1820b043a605e32b8eb4ab1b039cac6581586163ae2123c277048e0aca8a9cec1093e1284bcb8ebc938f364424f84a11d7a271c76242af826604c2116c277048e0abc8a9822ca32b05f40bc8eab1d5a4654bffd7ff1c5540ee250903aaf6f0114757821d2f6e3ad2bd9c44f2f654aae2278605255610c2c09c017011202d475f80731d82113cc038ebcb02303a4064580f82ee09ec41a580d9d560c8c0b4580b80fe0a0487b5809843e3adc1818eb0a5730f5495c5807a72e037473087f91b2e3b0ac02c6571d8d5d4e13a827704f209f47598eb12ea63b1ac01c21d038609e424f805901be12ec25a8ec51d7e0204c018ead02f243dc87a93972e45600e040849f00b24e5cb9187df21ea432c87b820b02fa0bac8ca8eaaafff4e5c75a80df044600cc034872b21c25ffc75897e930055ffe9cb8eb501be088c01980690e661e6439590e12ffe17acc0098039d8e12d4b918ebeb0033ad411180df04fa4c1415982471d655ffe8ad8ebf096a122476357fd87423adabfdc4a31d8d4126bfa8ec7053617fc10a801b20915fd631797f4aff3061490757f59d8205240c197f51d6a483cbfbc3b31d6d3b7e8b491711d623b7c75957f59d8e12b40738149285e3aec1e39397083643d43fc818301be131c2d281b6afe70364034558d80ee055475b5049a0923ada9d3c0df098d4e5e21d8ec2a323091c8c84851a2fa3ac40e5885121ea12242f58217270f0c0c75b4489887a1076256842087bf5634039420fa17e3aba082c283270d02a630c8ec71d8a12bc14582c504b208ec0548eaf1d62070c143863510a21dd49d3820f043e0bac7158eb7029a0c62054d3051d82181414593050c7a3b1c25185eb058a096c1ef8d911d7a196c36f8541020a0314237847109123aec1e38435083a1f7c87a88290ff218d405484c2820b4c1433f8ebd00b218f43058ec7094617ac9cb81051d723aac144807d02f618d43df8eb70e965db419080d91d5a05547155397a2e2498cbc59396afe31134a9457ef84b25b029fec07f27f95fb610e922d9d5e3b048bec5ed095a037cbf48e2b1d6e45f47618ead1b2e10ec91687f8afd717b425690f50eea107400993a4afd3037c14382212fab10f4a4a57d184f2015c99f57978a1a3b12b7dd4491d6d4eb60ba97211d554b0e38a8eb6a45b43d421051ef9d8610ec760515f9d6e44360a68fa39c5621f621f8ec28e2b1c54756919f029603f4755817d02f63b1475c83a3246a5a142c681b88e2b05d40bc81771d563b1475c96bd026605342868e2b1d863af421f871521ea1cbc9d647158a0e143c6c887970e2a5e5c75847158a1a44347598ebd2d7a05347158ec3087e04cc38a8ec722c20e441d08eb504420ad238ac05d25f2001c916405d895a17b40e4807f050e015c6c896fb083a088410f87d90fbe43d43f08eb51d5e432c39a887d05d6017487b915f0266) (ReplayFast.packedGroup 6 0xbac09842f9a942131a15ec29b0bfe4dea119c3d12011084ebfb8eac841b015480b943f1d663abc03f82810066439a0b0c17925e9040617c8eb68163186475f40a79d8212847624005800a01a2007c221304e0016002820a801b02c40778d9101fa03fc0808eab00fa003400780a71d8e0a4414e829705363ad475c8eb31d6252841938057041a3af42868ec5280e3afc0b084a721bd083600680a71d8e0a6c75882911d6a02c402b94a1001e03f4755807d041a41243a1420d801a029c763829d01fa0a5c7558eb91d660c9c14d820c814f00340538eb5051a3ac402b800f01fa3aac03e80b1042660b47d18742842703f4755800d014e3ad41478eb905163acc193828d041b3ac40e480b10465029e0538eb11d6e03fc080802506060af410b40a7801a02e400c80a704425fb4715917b1d79029ea50800f001a031c07e8eab00fa02c401380a71d8a12bc1068e2b04263af41db85eb089e10c21dbd03f1d5a015ca5091130f324ff4759829511063ae2109d4a10bda1c4c916420d801e015c07e8eab00fa02c487b90f52226432c1068ebd0bda4ec49d2420d801e03f4755807d01620034063810101fe009c6c8820d0866416a106d16f22aa17ac01a9820814f60b402b94a1001e003407e8eab00fa02c488987992196029c75c820d1c5640fc4418eac841b003c02b80fd1d5601f405890f70a1a3af443e97ea814f0a5475981c9274a1d1a007c00d018e02e407e8eab0162007c053817d02ea05ec7628ead1d72413c81f92ed05323b1c7158eb51d6208842868ebd10fa5252006c0fd1d56003475e800f02fa5e5a007c01f0252116c064800f1d5a0bd431d8ec727523ad425180cb04263ac407e8eab00fa0834be8400f8c763b1cc16800e841b003475e845b01fa3aac03e80b1004e17ac218850d0866480c2278ec31d8a3aec760981f1c55003e07e8eab02ea01f4058801f0252116c06480cb04263ac402b874b0ffe003475e8027001e17ac218850d08663b144438ec0801f084c75880b1003e04a422d80c90196003475e800f1d7e108c08080ff1b224ff4759861b1e4d003631d8ec70846007c094845b0192032c1098eb101fa3aac03e80b10bda12b41db8ead02ea00349d9400f8c763b1c211801f0252116c06480cb04263ac407e8eab016212a41068ebd0bda0edc7568175001d0ede065903f05ea4e5ca4a8e2a841b0834370863b1d8e12a400f812908b6032406582131d62015c07e8eab00fa02c42868ec502fa160a106c63b1d8e12a400f812908b6032406583b71d72084c758805701fa3aac03e80b101de083475e812d0a1a0e3c762832302fa437c0b0420d8c763b1c1098eb10bda083231dc129076e3ae407e810101fe364431d86f10d1204b4b0246f18c76116c6c8812901fa03fc08083b71d721bc475f8423003e03240658eab016203bc186838f071a0c8c1c8907f1d6a0ad43ca875d02c2143c76246f18c2a18644408688841b108c00f812908b6032406582131d6203f475580b1094a003c0ba8ead207e0bd49cb820d1c55003e8f7800e8c77007c094845b0192032c1db8eb904263ac402b80fd1d5601f408080ff0162364437086f10de61a24762817d0c2a3afc25385838a6645fc41285828847007c094845b0192032c1db8eb904263ac402b80fd1d5601f408080ff0162009c6c884231d7a416c219844b089e3aec7608e2b1d8600d41108eb71d6a0bfc1d092ed2d0a3ab40ba9303303e1cac76288350de65fea211c01f0252116c06480cb076e3ae41098eb100ae03f4755807d0162108c76385ed2fda12b475a92ed1d5a05d475b911305fe0e8441496850dc218ea211c2131d62108c75986570c323ad47608ebf044238ac81f98071d59108e07e80ff0202116c00f8129019236441098eb120fa032c1db8eb900ae3aac03e80b10456220434494d70de63b140be874b0fde108c30a8ebea9af04a495f92f385fe3ada440c6f1061a4afa22dcfa309360edc75c80b108b63adc38ac2ff0e29116e24d82131d62015c07e8eab00fa02c4889874b10521fbc4408ec708b612c4979445b81fa3aac03e80b10936084c75880570e961fbc4408ebf1d8e126c03e80b100ae1d2c3f791131052116c2998ec5096e4bce75e85ed0c69116e24d80270032117422d83cd079211c475e8ebb08961032440c49b097212ec25a8ebd1d8a3afc211c53311010ede21192f31f4603f475582131d6203fc080907d00ae364428786890c2e0eda979c4231f4603f4755807d016205ec1098eb100ae03fc080907d0e961fbc97990e501de364476294d71d7e14cc0b083271d66185c344845d079a144475e54d79d56015c30c83b7876e3aca83ecd9120fa3b1425584a71d7a3afca03c6151e4d4bce7d180fd1d5605ec1098eb100ae01f4058915322fd41f6760849f0e8d108e2118fa38e923b02211cec701fa3aac0bd82131d62015c03e80b1305a45fc87b882521ea048c83e8ebd08464be475d84332dd63e8a83ec0fd1d5605ec2868ec51d861b8c9798ec08e8f143475e4213a70e084a15ecd910d625d2a109c025042502c60588275004a084c05882bd1d8e0a24c0a42bd816209d4012874681633ac413f8eb3057a009c00f8019050e3b1c0128d910c2e02c4762850f29b102c6758827f1d660a1c76386191d7e0a1475c82bd067e3aac19182791d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x174a5083b71c5602bc13a829b05263b1c7598ec10946040475e843d03ee3abc42881050bd618d2082c3b71c560174a5080af05263acc76081011d7a10f40fb81d31d5d04060808ec1015e0a6c76380c700ba52841db8e2b2e4a181475d928d0e323afa080c0af05363b1c02e8ec105263acc03f827529420edc715843303ee3abc080810504263af2082c1050bd6074e9c3946a820b04140e9410180ba02bc13a82931d663b0403f82131d7a04040fe42138e265e5a0fec3b7082a114a0fbc033044601a43998799048d04061db8e2b04463abc0e592ba815f3b0402e83b71c5602bc75e849f020217ac2ff8ec704fa04140e982231d5e214431a41d3a9420edc7158583005a001c019886b1d5e1f7c0e58799229607da082c3b71c561cac8708488820302bc75e805d05420edc715812925fa3abc01982230b061ccc3cc9801042a074c9bd40af845a181409484b926f5017675a805d015e3ac4302821a815f3b0475a8129055e02bc251849d1d8e3afc1488089019102be75a98051d6a084c0808eb304fe3b043a483b71c5601540fe81011d66072475b8eb5042602bc834828f0742195c1628ec7048a0412157c1011d6609fc1db8e2b1d6e3b043a48eb500ba084c02a849b096e12e47628ec7306e07f603f933e82030edc71581fd1d6e087c7578ec10e923ad402e8055025245c40809455096e12c425c83b307423aec7628ebf1d8e3ab475c844301020a1c0bb903a83fb3b043a48eb500ba084c0948eb70c0645c4157849b096e12c425c8eaf1d8a3afc76381c301020a1cc1b81fc8c073adc76087491d6a017410983b71c5601540948eb300fe09fc8748775219618e430180c9093612dc88998371d89180e044860311f918e6759807f0e920edc715805505220a3c7638eb920d260aa301c5f90bfa1892157cec11d6a01741db8e2b025245c4a2a84b11d763afc054c0350886367202ec0a91d7a084c1db8e2b02523b043a4843d093e017475f915b21ea1fe41578eb3010e45a4758865709863b1c96d82870f2a515410f8eae855f3af410983b71c563b0402e8ebf22b61f7c865849f0e920abc758827f244e1c7c15ec2eb25850abe115805d015204a4a1d82bd0c4901760548129011245a47588ebd20fe0edc71586571d8e3b041438795043e3abc32d8d9100ba1b7c13281f480bb0edc71582870f2a087c75781011d661d147628eb7087a532475d83c700b9040614593ba81533af410983b71c56364424d863b0dba0abc3a386571d8e3b043ee8eb128765c1431c860310aa3afc2598ec50e8a3acc05481010d1121561db8e2b087a1d24094915b21ea1fe426385a51d8606ec6cb8eac8fbb091424d83b71c560a1c3ca821f1d5e096475981c902091e561db8e2b0e925f523a3c2bf055d18e6b9e911904e10abe10986571d8e0edc7158ec1087a1d24b60849b00aa003409486391d6207d47578eb707660e847568eb9060605dcb9e82af1d665d8c397980a8c730edc715843d09360a1c75b83b307423ab475c81770e3e3afc2598ec5110e1b8c31c87fc8c7736443a3863b2d811d1e12282130936364432b8ec70cb61b7c12d82651d663abc0e281048c770ed475b4583887a5fca109cec10426195c76385831d6217b475e85eb0c764a3475f84a9076e38ac09487490e8e0a2c8b882c5096e09647628eaf043e00cc761875d888e16ac8fb97f28e8f195c76385831d6217b475e85eb0c764a3431047198952110cbf1463b8b063ac432b8ec7050e04a4760871922e214347598ec500fe1c4a109c5831d6217ac1db8e2b0252195c15d8ec71d820a1c2f68ebd0c7610cc2258ec31d7600d438c91710192084c04497dd074e16cc7564719896e12c47628ebf01021c4a31dc749025260b41db8e2b00aa18ec94684b71d7e3b1404097fd1d721b8c0bf91b284270edc71584331d823b0c3a484a330524c0c109471388963aec7618433076e38acb7d981e8de34564034463b8192008c21845838bd6086a1dbcec1207e3ab41db81791d8a143475e9807275a3afa1dbd03f1d5a04a41db8eb501d2604c31d86f10b063b1c76284b31dbd18ee81f8ead1d7e601c31d8ebc8b0715c41db8eb524463aec81f85830e26113ca4d83d91d8616fc9558441164a5edc758471389420edc75a92231d76160c3a48ebd086a0f1c3eb841a8de312d414898108c770edc75a80e92f650ede00681291b220edc75e8eb7089e0534c0e813100ea02ec28482fb003a416a1dbc3b71d76011c2288eb7029a01d22c1d03f1d5a16cc76143b7878e10d424f97530e923adc02c903f1d5a0034094814d0262440c1758eb908361f7487a87bb21ee48cc03e980c800b3af475880051d5e160cbfa8ec6800b09e402c8749093645f476384b509763afc7628081079a4e5c38c800d025205e4756903f1c565c8c3ef87e121961cd403583b70009160e15098032ffd074e1508ec7096a3afc25d8ec5272e0f3404080590e92126c0e581d31d5e3acc13b8719232a05fcc0a422db062563210dd38728ed083605c92fd1d5e1ccc3cc872b0f0600341168eb90606215410681771d59083606580b9041a086c80b89c71d660bd48c98eac845b02e497e8eaf019604a417e821b202e07041168eb288b700cc065930300d23ab411180eb1d69108e110827929420034094872f0eea01ac00783b78266) (ReplayFast.packedGroup 6 0x443c174810b14c5354616593f89a9f134423397950a01215e34987070c22182c4b58977130607ac2e58d4f0c4e18a44bc896d10ae0b8c3d0883d0bca0f941f793f112f5215e16382c9059625c44b9823b24aa0d3c832856b0ace15b4b0f815912fe25f44bd89870a2a15d442b4d4f92d607ac30589830e0e1a4c348929d108220f43e487810f221e9488782e32ab60ba44b9866b12e2216c2aa925512da4d9489582a92d5a30440bb81ff06aa5894852897b0aba1584a114d3d81d65c9a685d6ef1c221922633c69b21dd0ef69b4812d25b905be38283bd07765bc437b416982d205bc0c6854c96473a6423a8e9696432c845918b2e96970144a86840e964f022c1248ed4964b02e49064b2396462c841f58b2696432c845914b0381c602824e3c71126ed270631f947a937f469437c49b9a072114a4aec18f05320e124a2c47308ee42f247ec4a7259d22562c1849f278d220e0c281bb01720e12333c84d0cce1782440c58b0b7d21f638390b490d70d44bc2411f823e1ef242ac0f7030205aa428c0e3105b012404f47ef8e1a1b7a3efc63f0fbb1ab4b3047958aea20b23c2c62b0c4e2ed23b0c1eb095a0ba23a8c46723d91d2628b92448e8f17640e547458e8a1d1c726821f1e991d1e111821d1c951d1679e8e4904423cea39ec04500e91cceb2785e28e3f064c85b471984760d3c138471583d60b2c87747138e1a40a231dc70d252918e634890348c0730c45788b6128f230ca2ffc63d2e2513d632191d48973101ca1344898cce40b21dbc4b909121a6c6a890b709722cfc25c84f5076e353a2c0c22b06510ede34e84b918fa12241c1895d076e1a5c3148bb30e025ed4a7e44f5897230bc25c97911a9d12e624483b721f1122634d86990cca19846aa8d5d1ab630dc5a381eb05c61e8441e85e50912183468544ada68a1792244c3ef095a1222258c6d70dba5ee2256c4cf1a790ede1db86990d3618f46ae448987ca0fbc9498d3c88b709b413986dd0c321252211c1af0b7d108632f95fa876f1a6c3228ab08613009ca2142f9821628f217acaa1021628ea15ec08909664ba2157c34d07790a4e4ee89df0a2e278a148c2bf0775091e7538ea90dc63a4a116c9e508863a7a10dd3b709e9084e3d893b4841f1d44087420da0a65872105c0db0e510806bbd8861045e1d840af41fd86b630420fbc23b0c45074e01585d90482072e233862282c31a1433e830e825312840bf8834820303dc0b540b1937226fc1ad835f138102be25080d308ea14cc0af876321ca1fbc39e8457000e023a053c0dd2401017602696aa801b11849184005800a0edc715805d01d63ab4006813b1d8500360808eb1015e454c006800500ba03ac75680cb076e38ac02a8eb705fe3ae40bb8285106a01fc75981011d620edc71580a7043e3abc002805d01d63ab476080cb28aa3aecb7c86570e6a3b1c3ff982d28b23b0a053c1011d6202bc09382eb001a438c002805d01d63ab476080cb076e38ac02a80a7112a43243978eb325e63ae40bb8285305620d4763849d016104162d7858082034e1c057c05d02023ac410d86b1015d0406002805d01d63ab40808ebd0a1a3b140bc8ec109423b0c2d983b71c56111ca2d800d01960154082816108562c946338945025105865a58c8311c204a61008834820b001402e80eb1d5a3b040808ebd1d8616cc286945b1d8a003406583b71c5601542f598331d7e058410182091605040600690e100ba3b041db8e2b087a4be4c0240af801a4384002805d1d8202e41db8e2b1b22086c2f5938d0a123af48a99156801b3b0c00283b71c5601740578eb104361ac439580eb1d5a3b0406580b5001a3644223813b08b65be47578ebb2232072c18492b8815f2034395800500ba03ac7568ec101960edc71580a7043e3abc75b8ec3088e04ec2d993032df214a40168ebb09c25154759916704fe3af424f916b0e2a41a2053c00500ba03ac7568ec101960edc7158ec3088e04ec035405d9d860edc715805d088e3b0202ec0a71d7a14347628ec3076e38ac75a805d1d62001406584230ff23b0425085ab098d029e053872b21c247bc75a805d1d6209e41db8e2b000a0884871800d1d8203b424f841b0026082c175919f1d6d029e1db8e2b1d6a01747588221000a032c0068129014e04c4099915f00d5029e1db8e2b1d6a01747588221000a032c05a800d1b220bac35a80a71d8a141c761843f08b601a40358eaf006a040482892b91d75029e13c83b71c56088400284ab014e05e475682f5272e160c00780070f0a1dea053c00501960edc71580551d8210f4053405d801a04a402e93870261029e8dd80030b05017600280b91b22049c02e8ebd0a1214449c6405d824e04cc75a8005019602e41db8e2b00ba1cacba4820e80bb049c0998eb5000a032c05c83b71c56438475b910d217e3abc1119749041a17ac21084ad0bfe3b1a002cec1014e001475e80af1d6201741db8e2b0a1a3b0c76284470b56108c3fc82f882030034094813302620bec75b40a7800a3af428680a6800b3b0420a805d015e3ac41db8e2b044204a4bf480051d8e04047598087291d04060578eb1039201fc24f83b71c5610f402e82790442528402a91bb093e0edc715843d00ba02bc758827904420404105877b21c61cacc1380070f09040602e80af1d6209e4a5082bc815f)) (q (ReplayFast.packedGroup 6 0x21e630886910d8e135c57e8e4d1a42554499b887710f21e9c3d88833258629cc5388a792bea15c495c52c3a586275a99fd76b158d4b0eaa896d502b2153cb58857114a6292cafa8a4c9a432a4c5558a751546293c2af8ea895fb1a443638d21152629d45518a8515fa25ea690c6c72aa20b2c34793370da242543e4810b29be25d49be96a303d655da5c3c96f148a28f45c38a3298e71a3cab9884e970f0d6485149dfa0424bba442ca750aba29e2149c9df0c224b0c2c28571069e2e1c9888c73110a0d4496d933f153a348409382929a43147cb6e49df970e049c1a7901f09ae5ce4961858518e622149ab89cf1a4233b429189dc939f277c6788519139d277e28a851d13bd4d5e36b8351069e22146398b8726224b0c2b8858526ae4c5c08c82ff14c229cc51b8a93153e25e41ac810b1e394d5e4ec933f94e62a7c99f8a9ca6a31adc309533f97f6298299ad49f2da94c4636e9028a2930d5c8a450bfa17e499297ec35114fd4bd60cd8a66a5e7298c0858972a5a70d5c96952e9869e407a5c3cb8725b70d3c26b901f2e7140a680f9464970f1b5c36d86dd069e221426b9029170e2a7a814c351110a29cc4428a4d110a28dc9618571293a222c621c7ab2d612e1e2cb8d4118862e1a639c34f18e61b7423384d72f2a4f72639c885069e1b7436b92812052041c96d92df18e62a7296fd0a521694b6e940812725b531ce51b8a61059642ac98d869d18e50a0614282811f3d4b7694092db81ea279296ac4d72dce426694a9274a0cb25dc6b8ca7103362a2265ed09927a9310e30a854c9873049c5234bfb86b24b7a5c3c4d70b2e519435686f92a36062c65849f797d22fec9ea8c3e910b4b0c2ca85850b2e135c36e96e70b321b5c1a8834f0c4e22148b68c430f7a15c45c38a6920ca049c9be8c3913ee35c261cd37d187244443cd902114f64f545614c39988a32f461c506595860d44560834f16f64fd25c3c627262e41945bd8b87188a2fac5eb92d385a242125c3cb7b14aa0b248428ac296f72dec5c3506588e20bec83286150cb94b3e35886a70c253a5e36b865c98874b0c2cb85850ae2189c1a7835102b2512c5348627188628fc53d977106b25b5455f87b90d3e3a5a442c34f19d64b0c2b88884a5871b741a792b9a03e495a675d01f2c2d339e31f8d40997b2ff475789b0910b189c23884d70dba0d3c1a89281020e047caf58c4314d229ec51f8359222218443cd88851581310e3138ac293ef32f46738d6313ee33ac62182cb2c994aae2cf92d282d305a42a952958222044c0154e9982ea3a62880c62722013abe0cd8eae9abb05d46ae4d9781ba365a93bc55d2b4d498634a9428a4930d3cbbc52458946598a8ebc47325c521ae387886a92bb127c8eb430b86162572919c70124910f7e07483de8bab15b4b36423d8baa08f2916c0cd2e8d466615f9198a44f00bcbb741bd829206f2910c6ad2f694856267977ea41b020cbd445318d8e14c2900c6952bbd47de3619546a3df1a3c9ab51d5886a50ca8ddc4b32d9d46ce38392d4a23f1b1488f51a58946596a334c68f0cd146563149488a327158cad944638ace118a8bfc3512d7145f62b585c6a14f0b5cb0344858abe12120e6c1f503f207349cd500781c648e2802c0e3013d3a7602790a69d33033c0d049e5822a04640288d5287530924baf439d873a0ea436f422d845a279421f843b086e3a62116c22d200a11142208e9ca00b40142238e94845b08b48034feba79a3faa8bdc70d2b2945c614c8218a2df157c1f9851724c13abeb5191271d5d45ae2ae93110e913c9e79390b4a2d3165ca3294492959459e3d582eea2bf1a8c3b4515b868254b4b1751598c8a51ea8abc2bf1c565ae28a9c113080a13fa8a5d4792b4a44aa88cc19b0a324f2a886d3bd213544062b0959ea1df1a2ca5c50e98b96109286fc51d1e45415634685cb0c4e41549b6463b8d2a18ea85fd1272d45170e386856b0b8508b6116900aa17b571c0fd429186a21c3c148509f8812103c026904ca0fb4de41f2956310ce542c43246fd83da4a72312c17902ee4b7a2cec59d20fa15442a6818b0cfe1bf22cdc0c90b36194c312907d8daa60e2312c5510a9a485433f86832c5253d437e92a90c4941a6346868f19f9419634986a72f121a22829c07f2201412626885f70d2a4d042c296d7243a5dfc07b85bf233a407ca3f82d52b9a4a3281fc1f328c140ee16f83daa05b03d4b435029a8ce35041198d52a01309040ee4fa38dfe39323a0c4a30e813d361c38f5c9e7b172caa54f27899e49d427d8051081a009c1eb83d10a2606440a3813124424dca76fd09f05dd3b5634e912082df0dbc0b796289d8f0d7c5c24ec58efa089a761c1eb10b53b061aa85809d7f1b1c168885c9d7b165c75dc4d724d53ae642384249d6b200c348968910b91f5601d83f70faa023a42dc69110b61b4441e87a51d693ade31481ed10721e7475ac9b30bc53ace2e4866126a2187a758c1cb0d065ce209fc055027d3ab61ac94a724ca4b7c43885a91d593abe29292649d570d6434c8eab21364b7c44785b11d5b1f24b514eab8ae216a492b815918553aa635086910d86213c3d492769d4f4cd49324e97911e426a402c55d0d222012726c315262d38ae0fa913f03f136768cd86228cb3196436f4d91826e3db26aec1352dc5356e0858a749aab) (q (ReplayFast.packedGroup 6 0xd6452888b1115e2964527869927aa147c27484cb02120434444888b111e214c3ce87b3102e1f2417185352d4644a41e7871a8fdb1ab440a44b19faa0d3c1a886dd0dae1a9c3f684b114b620562c686f9264a06144df44b18fda3f54639834f06a22054a4c86d7063212c461591fb148a284c3058b170f524cfa58bc79d13ae556a40ac7ed02b60d3c5ee858d17e2184465f8ca7162e07acaad87a12236212440a860b1981205635182050b9617cc21f82268fdb1b7436b968d1faa0d44a4c86dd0dae1fb49a0831902a2171a3f6cc730dba1b5c3f69363032a171a3f6cfd518e60d3c3f68359148d1fb61a78fd502b60a4c3f68a47145e293c27484e314a227f48bc9021102a1ec43758535239a18bc22a822b0c4145e63cd910f03d629523f6c34f1faa291c6398fd50526294451791110f361e8c3ce9021102a20243e186eb213644a434f8a4f04fa132c2ac96530a6a13cc1e484770fd941b60ca93629fab41b435a8c730dba1b6c36b8127025e04b42de91790ae21634283850d26824ae416085c70cba06547ea862f234e526430882fb0d1218542eb909f045a2a441ac970d0dd5469e36b92b90582197431786dd024e056c2de85c7032a04b48bc93410ae241b463991a725120db45c352b9824e1b6c09786dd285a49e2241c4832631215e4c0885712dd4ad61c5828f2a5d449e1cb9127222d4a261ac911d072e1f0481090ad1485469e2c689871556147c56450a5acee2aaa836c15b069e1b7436b906d1c9a42944b98a630a3a46963088a5ea14b4294a4c51798232485408a5149846e188289ac027003a0472836c12725a6049c0ad834f12e6298c28f8a6c9fab1b7436d80e7285931366268127022931ce6399341242a1b7436b906d0b8d31ce5ee815b05260d442c68fd514ea25d4540851d18e618445384fd58b1a0d4454086d706a2049c36e85c70b1a44d47ea8a7ea26b15c41a7835121633b749fa4c55857219720adc15b024e056c36e86d70b8e0d3c1a88c551fab052ca4c4c558dae1b742e381950b7a15c49bf8fd514ba42c462a8c530d3242ecab09134a1634d8c5374fd5832a3f54858835729865c3c56450b19faa296c5fd8a589fab292454092a314fd3b76592917898574ad48d34b25a2922a041af8a4889df11d424e877082b70a4c1a783510dba056c277937f148913be36b8a3114661b742778a43164a4b7c08c4b25946228cc1ac86e114761b149a08a390d1e15642de85c70b1e162c0ca8b25247e0e2cb5191311dba3ffc3e18481100628dc858942489df1b7436b928882b70a4c1a783510dba1b5c96086e117ba163c0ad8e7d05eb06d42e3415b8dae1b742e3834f05262f742c785710dae1b6c36e835125824ae41228195285a039c07592db09de4b5416596a306b230ac88e87c10f3e3ffc7498fd500fa0bd4810822300aa056c8d286ea89df29946fe8a6325e6132cab584eea5b748548369340a5ab29dc53a8d5b1a414b0696a92c126fe29ba96ad37f15694b062de858d25822aac969d21520d64d02960d6771a414ae64be897325724dfc4c352b992ea4ae4a4c90a506b20b2c362869112f615642e381952d4644c43cf87c3100650942ef8980a57325d44c29289a17e2fec92cc1952d5d1c6e06d871a9d57200c4754ea9872e1f0c3e2879d10d24962690d3b711d51c6e195832902b6071438d4c7394ee29d453f8a332a0e25d25eec6dd0dae16f25c3d7af13090a4e36b86dd29020a4a57ec35b06b22f2a43dcbdd17e121de28b8a388b631b1c537429390ee0d3c988829310f616c45649311157a29bc55586c70aba55122d8d2dd06a20d3c14988770dba4ba43de887b15fa4c4493a8107170e2a041a78abd148a29bc52d86c722224524165869d212a1e749a785b125812bf69888ac890f74ba443b835110f62bf453f4b87a502135c36e84fb00a20f4cb7386db2d96176496a4afd8dba135c5c3834f10ee153c2b88a6d2502041c1ac8abb14860b2c969964d15f92e1e36e84d70a9e21dc1a88a7f10ee2aa414988770ae22aeca5f86c32082213c41791191112527457eca5913ef049c4c2487b8dba135c974854f0ae20a4c34583510d8621ec4fb8885109e22249ec862f0b321654b7386d729f927de43d8351069e2974ae889f710f60d4457e852114660b2c5c395cf23b629c25c3c6c30526425257ec87b06a2589c51949f790f60d4453c487b8dba135c974854f0ae20d441a7931115fa21eca6089f690f72bf436186dd09ae4ba42a78571069e0a4c51893d506b2222443d8c732b9228e48ed8a350a423ab257ec6dd25d21ef41a78afd170e157c755846714c12e1e57e86dd09ae4ba42a78571170e4f541658bfb11121e74172810709d24a045514b87869e299a57ec29321dd210e34d884290f30d5cba24877869e21e4988887690f3407cb6b4877869e4b6c149835110f228c41a8834f05264b6c43c86d70dba4b7c348918314de297445a8a6714c61b0c402887712e640843d38e4d148e0b24a4e928906b641dc4ff85770af218e489882052ba921e636b86dd0d8e4b7c43c8a45147228cc1ac8c730f521f0c5c38e4d145e0b4435082f090f31b1c96f869110f2184457e8e4d25724cdc43b86d10f4e1f2495c82cb1a424b0c7548abd14a6282c894821d20ed3aa628a8a911d52292a961ca710a2a29e295cd5511a41) (ReplayFast.packedGroup 6 0x29048539201145e0b1c34e847b86ae0bc222dc2931476056c51e834f14620d4451995f908b62914356882f08f625ba417c6db0dba0d4401e815b069e28c41498a3b146628f422d8a450d5a049c51989fb0d6e28bc18d869d06ae406c433886510e2200c3d387c911d65bf41ca8a39043a133c93a8f8f022646fa274c64d24610be60739186807b00f414982f9135e28ea17cc15b007a20bc4a282f909d21ad414995f9115e0d445fb89ab03363abc2928cc1185926be01e894512de00f435b815b105e251417c89b509d21ad414995f9115e0d44519819b08b6330452242f9984a0be44d74945824e13a601e84e9145d20ae00b9760807b00f4457815b06a220ac8688a7b140207ac663482b905620be36e960e90570d4401e8a74838f0d64893403d8dba041c93a84e9038e2694149815b0dba041c93a959b115e00f45568a0b105613ac41788670d76198455b889d83d612b4887482f82b61e7488781eb156d20aea7186c70d161e74401884f221e20aca1241c7838e1ab4149815b0dba041c93a959b105e00f4a5b482f954625ec292847b8336330212fc82f0f86066c65f90a2807b0d3c14981c70dae00f41aa978f02da145c45784e90d6e056c1a8847b024e27f418d8f37064e3f2c12f825b2e7a3e3c7e9821d1f6111ee1aa835103720c84b548f3704b60c9c7e543f9824e25f201ec10d038e1ab401e8433115e0a4c122847b1412227444f84cb0a2e157416586c70d161afca7295fb1982219c4378871033206743d98803102e20cc3e48329284a0e5413b85df07f215cc394447b8a2e22bc165829308f653942bdc1eb155d11ee28b88af059611eca7243f98a6a16d44a283f888f7043408581c7007a10cc45781eb0af6132c28b855d0d8e1afcafd886710de200c40b8833284a14d42da847b07f312741fc457b8d5a13a41a783510dae15c42bd8971024a26fa2bdc5170d6e056c1a8812703720c847b385af1fe1071e083815b0dba071c93a857b0e9b2af428b8aaa8af7041c36e9275115e0a4c2bd8517282615d4550457b8d3222bc1ac815b020e1b7493a82cb0d162a8c27191170d8e219c43287b310ba40845ee8328838f22bc165868b02b60a4c122874d17e2235455e83590d3242fc5fd92650af63a9c99a817510ce21c43d985310f920ca40e3912904ee036c8294bf18d7e22bc149815b0e9a116c433879d13ae443a3a6c2cb119e23445568ab506b242fc5fd92650aee4cd40cc819d10ce21c40788eb302bd00f645782cb052630ac639803d02121d345f88359217e2fec9328577266a116c0cc819d10ce21c403e815f119e3ace3d987c921ca0ca4bc3912897e32a4455a84cb15861c9639292768e9b30ac14988af05961d34a7288cd955e07ac504474d807a04340848c2b0526056c36e810724ea566c45782cb0d8e13a426586bf29ca57ec43387b31006524ca1285df15160f9c1f5874d157e295436b864d27223b04bd0474d8d7e219c34582450d3621740e388db0c5b1c5c316459f825a00aa01ecc7318561b740839275115e0a4c550845b007a2aaa22dc57517f500f66398c2b0d7e21c43e4886f1066219c3d988af0596539401e81df0dba041c5f8927509d2293c5428133048a116c1aa970306520e5407881c504ee043cbec874c88b71ad4466829302b6566c36b86f92f1e4e442b8859f2bea45b43248a930132116a660c6bf10de20cc36b9383197f5c642db4cbd906658da639c6dd020e49d40ad8aa302b61b74083927518560a4cacd88af05961b1c55686bf2bf6219c401942529ca20ae2ef8ab68edb20ac3b681a098571b74083927502b630ac544851b154530ae36e810724ea145c2908a8489df034c2774bf1820e1adc0ad86dd17e249d44ec4bf198562fc40cd86b702b60d440dc83211ecd30ae45782cb13025f24a724bf182b652dc0838aa30dba49d2457c6dd020e49d41a78c2b05262994265815b14ce2fc46e088af07ca1c9427648af869e22bc5308a690c4e447a457c34f0dba1b5c24c8269115e1972615c34f14c52fc636e834f02b6041c93a8c2b14c522be317863f2d6e29ba274c15b069e13a44578bf11857145c5334bf1915e13a4149834f02b637045338a65146249a436293d32a72177c53448af8dba0d3c274810724ea298a274c15b06a213a408386dd115e49d453c851714e922be0ad829306a213a4af886c7115e29dc51984cb27a654e49f585dd14f522be36e835109d2041c93a8a7489d30b4434e8357265912c643394fe879f09fc0e4822e82b70a4c1a7835118e63f54258815b09d20f3c45747ed8dba1b5c2de85c70ae241b21e7c6d70dba1fb41ab83cf0b8d2c5e25a846e8fdb041c9a086d70dba1fb456494bf06ae0b443508b172d464d8c3e187c10f66408455990190a622f761158eb2962f0d5c16881950b8215c484248af82b631cc27482d10dae1b741a8834f1faa1fb425888af14860b943cd87a72d622b22457c15b18e613a41a786d70dba0d447ea87ed102a1a741ab92510d76065443285c1204215c49ea8a44902b0b4498e471b8f4a21c4a7f44e9869e31cc36b86dd06a23f543f684b102b629bc536835b09d215c49fa44e98dba1b5c2e083cf832a49420adcc731faa0d3c1a8829302b612c452386d70dba1fb465c8a5b17ba15c451783cf197a29621e7ca2f0b4a041c9a082cb297e)))) (q (q (ReplayFast.packedGroup 6 0x189c5d2415b896a4e4a055c467246100f61a786dd02b600f410986eb135e02ac55d8a6d158a0b2c1328aa924ea041c888879b0f4e0a4c0cd8985024e2964351847a8527041c888879d0f862aec1cb835714b2049c4c2819b21465a8c1aa87df15910996055834f007a29b4363815b052657fc375826515823b0c5084265815600f45608265103602ac01e8213158a0d3c53686eb0b96189c54e83e714220f9444e4265852602ac01e8ab309961bac1a78a6d05961b1c1098ac511ce1a4436b87b71582172c3138673153a1a8c34f8a59159215ec91087df04ca0d541c08383239a03248b6822b013209b22bdc5cb0ce61a7c9878ac887cf0a4c055803d1566056c55d86dd0dae126491e826908aa1974a6d863f1591097e34f8575213507a676f8396821325dc9e88a5e815715ec4d788d50dae1b741a7821325be1bac12f8e4d07ce30ac0558611149502ae316810901564692084c611151902ae1ab84cb05921b1434886a32ed608143d487ad0e4e1eac3ce87b310ba212444787c52ab60b940f494932032173c2e696ed072a042495682a70f0e1e2c38b87bf0156016431b85f48c5b184450143e78dae097c72689af0dba0d3c10992df0dd618b44ff8a07141e27f4165835707ce1a8c3d482f08c5b1b5c12f8e4d0af61b144d788d50526056c36e834f04264b7cacd86eb0eb2132c28a83e70f52215c164862d14d629a435189b48c5b5dac3168abe90af2954523862d83d649dc450910e87cf235428a857b09961b5c12f8e4d0d8a0a4c0ad86dd069e084c96f959b0dd61a441228803109e23aca129277021a04241f383eb14aa29a446d88dd157e1a8c75f85cf0c591d665538a63149e0b2cbb587a90f3a0b8c0f58aa484bf15ec46a829302b61b5c36e834f25be566c35389af0dd60d440dc8119187227dc3ac8a6312f6148c12f879d222235540f5937c84bf066c3e1825f12891d661a786eb135e1b5c36e92df11aa15ec61c815b06a206e408c89f710ae14540cd80632c76042c3ac4c3993fe25ac9e88a0693ef27dc0cd8c2b0a32042c7774c2b8c222a124fbc61112ed15ee4d788d50526056c36b86dd069e084c96f86eb06a229945588a090af627dc3088a868af73934528976b0f521e742bd955a93ef2a840dc811912fa066c08589f691ab0a4c0ad834f042626bc3758aad0dae1b7496f88d514cd27de28e8eee91ab1b1436b8aa31572132c46a89f712fe348428e8611151127de7268a532222282c3cd87a72ed5235646b88d505961a440868109296e393452986a306ae282cbb587a90f561e743d9885d0f8a556c80c85cf0b9a1c5c3c392ad072926be149835114ee1b5c36e8351007a26bc53f92df14e926be0ad8351135e27dc30892c293ef00f497e49af807a0d4453f8351069e0a4c0ad82130dd6132c36295f10dae29741658a7d135e393452486a30c2229c453d89b58b960fbc8f749afa9a63482471c8a111d522b636286c717cd20561ab91f32ed51bae40a815b0526084c1a783510dba1b5c3088a3325be29045188a3d147628d451c84cb147e27ec93b8801101640843d387c92ed61bac5178a451c9a1f7c927896e90f321e498f976a902b00f452142138526084c01e860b1565084e01e815b115a1834305834f007a0d4440a821311c627da375c6d70aea0d6489495610dd5238e47185230c162a3a471c19b11c60e5c1aa90b70c1629b4b518ac8928b298cb518aaa91c7155c3e38833250616dc2b894970c162b22456c60b1575084e01e82130c16290a109c03d0c1629641a8834f007a2054536835714222b040f5910f0f36084cbbb48158c1629fa22dc6ad07a24aac21843bd9d56219a01ec45b007a22b488887a510e20ef440a815b11c6294c35f8527024e25fa471c45b007a22b488887a510e240741dec45b115a0b2c363803d02b60a4c1a886dd0dae238c4a291110f4620cc40a89af136a482493a91db077a155c2af8a94877b476c20284cf212a2fec6158127022a2fc4012852503365c541de4c2b91be189c4634bfb949a189c52a4bf192f2189c4c049b5a2221e743e18a871496155c5f890a313692fc635a91110f4620cc1aa835915221be42b88bf10b6e049c8324bf18a4a26d60938976935f00f422d88e30526056cacd94a9115a2a1488887a510e2558c3068aa6928b238c22d803d02b60a4c1a895f1295229c453a845b007a22b488887a510e2056c14983512be20b2c36390950dba1b6c904840524ea476c40a894514f6189cab18cd10ba231324d5c2392eed251662f862718ad238e22d88ad007a056c88887a510e2558c55c815b116f183454448af8d164fba456c15b069e299c149834f02b6370422d803d115a22bc28b8a62915f0d3c4718a62915b0d3c1a88a5d099e0a4c1a7815b1b82116c01e86dd0db61b5c45b8a650d8a22b4292852124ea13ec4b98a5f07ca476c1fe8a6114d24a54313953d2c2a29ac8538a46915b29946e088ad25ea25cc45788670f3a0b941648c38915f406c61c48ad9d520d54456934f05ca1a5c34c87a3197a29ba456c66505921ae4523886f0d6a20cc2db92830ae21be4537482f8a2e23aa22dc15b052657e41a8868b069e1b7436d8a33146228f445686c708b61494290851712de28d451c9275022248248ed83fd146e28fc94a8627109e1ea48ed8a3707ca133c8a988ad2a7a) (q (ReplayFast.packedGroup 6 0x25042c68d049283042459489411292346a4a0ca8b12822a0c1f9953d1a01406641d86f4965325dc0848b29151e566451a4b298e02155459485892a7645ca68dc58d23f643e41bf84230c91201622e8a35151220144bb4d178996596268ac5d72c8116761f98a828b371c0431f932908ce166c687859d29f9343e31f84670ea24f5c0ed867d052a48ca2cdc0c7017603142cd4b938c522e4a084cce702111e2631f8589234e47bc3c4867f0d5e5c6c95497369a1b15745444d078ac20fcc80c86610cc656d4a154c9d8a3e4402084c1091382303e12587c1a442342c185c2c3193904265428c0f06161f045438701146a2a2472681088f83303c52f860b150e29c426590691516117451a8a8d0f82292a429c35524650c2e60786a50d260c2c2b591a12de60d4c4298d058c7e5592429d35b0e02164c8b6930e8f83172c16583570d465614429879b0f821ed49e7955b072a0e5c6cc83289a0359ec5464cf9857e327631f9410981f2a146078c9d150e2a2c67c8cfd8c52287267cca8f223e2a22652c5df29c9328eabc8a8e993b1c0431f8c9d0cb9327ebb88612993b0b043099497216e5dc4bbb84b32f89326e2e8902e98d318fc87c4c0f92820c2a594c559150d25062b5937e86e73afc2ed942486170c2c1b986a50d261c0431f9329246655941ba883b08ee4a5c4e1856e86e70c2c1b989410d4a1a4c380863f246655940c9883b08ee4884a7e49c38e025bcca7e4477852a076c8f8974e86e70c2c834837319f233f42ad8627193618fcab2883b04561a94919835508ee0b2c603447788ba4c021b9c30b20d20dcc1f986270ac21a9431f8477246655941aa819310760a541c289c318d20fcc31393e70bd22ca40f58c0e98d308ac41b87b1239a28d24e1cc9d1946132c9f3883f101213cc822831517c2042c4e143738ac232846648d070d4a1c0431f92332aca0d540c98571107608ac1b982950cca0e1419487b71c9a43e441989d5223234321b9c63f2aca15c4352923306aa3284265845d18d20dcc19485c90f6e187440d966498d30b2c606483ba3da45e4b8d430b86162a0a23bd497216e064c32286ab0e021744bb897772f1640e4962902f058219721b9c853240e1ed422a8329045647b2185c30b0c261aac3229497216e51ec1b985d12ee25e2c81c846f005256aa185c30b1a0e33e468486272ce2117431f90f91a0a145c8b5430b88ee189c2ad8c9f20d211741858d010da21ee441d8cff292e5dc485b97770ae211541aa822b206219c4194483b88ba56ea185c63f10761744bb890b720720c2ca78483b88ee41a431f83f30c4e156c22e884d1076552c9f386611a36406487c8d0e88ef327c67e8cc91a2e132c2ad863f18d211dc68a94972ee242dc2b8845506aa14d4847924288ef156c34d847724ad31a6a598ca488ef18fc265855b0e0242bc43387b31006205ca1284770a6a15c437a867d0d5e5c6c9fb8c68a4af18fc22e8749194b43e46864c9f9942329464d83f30c4e327464d863f193e5682928c0ff2205440688094e2993f43e464f51f18cfe31942a291f0a49f0d441e151e1880e478291ec68505aa458430f5205ae72059c9358467067e3674310904f012e50528c7c23b2bde07da22ed18f0d862a421f3c3e708b9427e84f907aa403158c9bf518fa31e339e3808ce6a3e73404b398d16a3df158c2c486830cfa153430a91a6a3c31034b9c816703a546fe8cd8688867b1a942b284d10bee1a5446d91bf0d12154c19e9232a37f119caf551a78b124ada8d2c5670dbd166e235859aa31f1b1454351798bae5cc28b9d6bd24ad45be2cb94aca0631b14818512787fe580a07dc851022a046407d87aea2170cfc0b64e35874e5fe2591cb231c693a5673985ed1d2943ce21c8fbc878f0f1c1fb50e58c4e407286ac10b2699434610e8d7a9c833c1c720821f1de542fe2b187eea14f159493e50958daa1972836d0e30e56609a832c49f0835408e3579232a03b1b14b7a50198c4e45ba7f8c6270b96555a750c69d1d413f56386865c9fa715a42de4fcba7ae1a0c9354f8f844639e279bc24106913b7e34483412eb105be1a6836f1ede05ba334c66905ca19ac33892849dbb1b3ca584ec9a1e60bca760c3831c21342e68596ef0fb91da61ab8769264e558a759c37b24653abe23a88629c13010c039498f9c122ada170c2e1131d3aae36986db07853aa601e82729d4f0e14a7d838e9b8301ec0408ec88a8b15142598c649aab0d3c1a14d31893a11d426090d5012134962b485029a4313542804cf5a52a13fa26fc68909bb137c26e802a99a3128c2634cc78e0e4b7a661c5630e125202660d18f0b8d32fe2479238896b07dc25a924c997b012c0fc4c738abe282a62bc1af01d9313636186c7198530e62ec82390c3d30ae1a7823b04dd2e5e0439490964b01f488549f783160cf465849b599ea34941f78d30935f3b745928a6e928b172c0f585e491b7175c2ec929487c35cc409385d707c2187c19d96ba91ab1a548f048a1869a0d0a44ed01b2046540242bc51b0a2e2e5a3c5d58f0eb32be40f381eb16d51c5e380865c8dd7011c20846739552158454e45cf870e58bc94845cd97625b922bdc18f0306481486b446387f6118a23dc07f04ee43da1f3d1732e450a4e31482a903ce1cca132c495286e1242109c2131a6618ac5e142138c52) (ReplayFast.packedGroup 6 0x1752333c68d0ccd450e0699142a1cf01548735315893a5f7a3bcc0570ef1456e36193149e4f1a9c7934337866e456a399c6290e651e562ab87948e9315743a4534d853a58123aec0d90eb91d0613e8740a103020c840482182fa208244ac43d112912263648488964f0a845934d4f8ace353a007c279001d4cfe06d980e814f05e4053410582f204128c8c277232102be0be80aea66f1a44ac251d9893e47620d1c17903450eae09c83aaa0033dbc8004b9b8d8e4cda42bc85717354cd67b79630a65b060491f532794f626040cd8ab6975752bc51e4b958e1a495242bcb9510ae14845d545898d0e1624b9b49ed8a36149c4f6532587de0fb4654531f949e1564528531d88561ac4267902d24f54c4626b85852ad14c3e579851715dd4c065ea851717a14bf6553855d15714bd6502855b141147c68f88aa6a5e728e42b08a36a5d303d40ab46ed83161bb2807c18f0df116862d0918c8aa705942a985510d0e403a2a9c1650aa509668b68259235d4b760d682c300da03b269cc7012f1e19243ee4d23ab5e348c2ad8d389ad30dfc7084d4b8d3a560a69fcd4b0a2e35a2641d581185131de641851718ed27be69f89ee89b3009c26c9686a5b72aac2b08a9ea5ab29d42b08a72a5a7562c5274c7398e62812961caa50ac22a62960c35718f6145c65d5031869a40c2942ca4d0abe294a92bd257140d2cd694295bf166942be071826e823f047c94049f7a6820c2485745898b1227da95cd42127d927de4fb9462a56f163c7e94cb1899e15942a685532262166465852a9955e156c54c52898a422ada942c55d14152af62ae8abca40f0d3c44ed20704d5082e80d88710f92227425795112cfa05e4105527d8d3a0b24085851f269d279e293851b13cd49a6072882c874b4c141d2525981321252325d57314710e061c0864b2cb948962cb9224a4af158450243a5842a0a34135439b87360e92921c12d0229481eaa7826ea3f702ec06281ba8b271abc1c185930df147c62b08a9a93df27bc28b89e6a38b189cb8551a78ac61b7a8d0c1b124f1076e0ed8620823f13442b2811ea2f31a0c2a65173abe62bc28b5c0b70176168a8abc35122ad44c634a84d10d11447ebbe802a8a03010c280511987020322886c04904e50dde1bb83790191440601e8270a1ab5df4a8c45038ada140c27e84fb07fe4a52281c56d09a6135494a84070a0513762b394150a9a025c26e4cbd84d632f413750bd811a435a4d3c51f0a36269a83cc6990aae15d483c50afa42a10349f9506389a2418a4a4c9490191423e8868396855f0da4157507d8ab22aba834d10f254e44a2831c6952179410e1a795b89a1b3434542503186d658c27f7c559099659648884fe79a2a2a3a374d13124b21ba268ac8531516297c51a979f14053446b768d0ba5060d540ca966e9a0b06c4585437389960dca67ec4af0e512c2e386917c90a70424548483b8a3e43523d8c35f20421ec442c85712e8a0564a2943718e224d6219ec64f0ca20322084c371067a0c4c1b8833d02121a941b79232873b014c93d410990760dc4352833d049604241ba8ce710a50dd691983750c7e1c0434a856d128e0e74688483b99f20cf21f0c26f20a232f219ec3710d4a1c04084869516160cf41bd82d52126133c96f86dd2c550cf61b886a523660dc408483e116160cf494043e199fa042458583710e024b7c36e90310ada155426792210d4a1a5422e863f265248ccab2883b07c24bfc19d95e11a2a172467a83e515161a344534cfdac5a0dc223bc7010c7e11dc9194b0b82120dc454592530e0233f476b8b0b1dae117451a8a831406189c0f59336961711745f08c991616189c7614cfd8ada4b7a14ac29510752756352863f246655940c989c38c7e4ca44e1437186e22a3a4a3c2c30cb90dc61988a8b06e218a467c8a1c86e30cc41b88a8b0212251c51a927f1439251e4358a8686e3251c19883711a09251e4a38d0b151611745258a1d151228d42ab9608928f0cc4084869520c6155422e8ed51495214e31f86950d5a133c3ef94fb2e9e20ea198ca8f1fce3fbc818834f19fa3f9c7f79031069e1b7408488530d2a251c4ea8b990c5633cc31f9447099e1f7493a83310c26471494a50318e02042446a9785206234045c950318e020424bc288d519e618ac5cc8d018d5a34027f3c70102122a2c7f790311fce2e4a818c7010c4e3f9454150198b961a6c80c502f87ca041c93d50198d1641f27f7ca8b146a5e445014fe786a623527f2c03d11a934063808d0090a7342c5478a7115121ab4429938488ef11dc41d4ed98ad21c0c26892812e6e1624a8949e5aee6279276bca890abe2a0a71cc0b9208538de05d80c50369346e68d8e3708ea11cc76b4e379fca11f476c4b23964638e4239847d1c6d346e76d8fef08f23f9a575c37104965bba569caeb03da2b4a274c46709d1342e92981089a0b42dc3094ca3a442342a4a4c1b30b8d250607280a082130424542480583ce51e415488410f024052084c9491282488408486a520d22a2c402862906fa1c0468248058e02343422e884d210628d44028a031c9a07acaad8a4a929325046518a8f02121ab41be922112821c048348a8b1a1a25243148d058c7e4ca4919837f019219741608a1c9a0318fc11d901896530d543ee494988ba2134434901b215e292cb408a8c9283))) (q (ReplayFast.packedGroup 6 0x4d7c1f29512aa3f2d7431394fd15955246a489486aa1f30741f98c28a9235244a87961929fa189c50f550faa16445c43386c32b6e2852a43cac3144e543c88b88670f3a1a643618d332242283451f92a903ca521aa8dd27f1489524692b9490aa3349fc61655139aa64e6cadb551187e617a2a87d2c31a6643baa85d02525e5541e6399490a00743bcbc89002a4db43bcbc895c8883749b420d54fdaf222852a7dc27d281153d6b35888683af075c30f54958c522dc4313938316b9315e0368c5695bb525456e49e1810a02242a84999ad9227844cc54f18c4e18ac5134d3181a634c2675c62f2e0d165e2b28ceb0b2e4894af6861529e933d62678cf49c6f049ca7148819c6e220285cc0c7217139d67bf8e751cd1538e9a0921524850dc61888370a7b753acaaa4cb39966509465750f98b1a43e4b3c824b27b616faa6dc51b09d94ba6228815725d25f5a995d32b17c916c634e912121de16c2a6bc0e904e54a1635d88670f3a5874b1192850cd64482a69c36f0fbd530e8778a44a7b706ac9ed54c18e2250442e38cc1297306cc27a54b3a94a4482a57cdb7009a1c620d4c1a9035e13d2a54c6c5156927d69e59343273527b628b89f493b727b4681851f13b52c66a628b18a9431c448d3549f8a3650925b8c6270c522dc2a4ac6270c522b52655ccab0c562e0aa48c6990d86445c890886715ba56dc3138ad4965f0874b7e4add95ba18ac59753998a322cea905d16d28a943c632b9490a193175c31f920b23d90f3e86490f1079d3a0694693990c4139d67bf8e75043a3a02a48c0ed0c91523e23080c8a91346bc0b55481909e1ea4bb542958c7e1c0435682950fbd510e28b8372852b510c14a86f4a8f71a8c10296ff28f151965068a0b140e341c502539789a247bc9cb54639566156c54e545b83ce50027f8c3f31fe147ce36286c71701331614e8cc498f731ec8f9515d8d1a4572a21c7010c7e510c91946f9a3ea1be2a2ac63f0e2d514e30f86210bae11ba37cd1030df1512e329861ca89336dc0248718a887478c37a45838066160a92dc5c924b550fe27a861e9a6b2e9c69a4cc5aa1e33142a7543b805611b46ce520b8e025cc423786fb018a482aa19c19b144950ae33094009a9b17246a651f78b9617c2814d5a3155531de34d869d18ed403e2cb86ad20521b5480789be88ef1c0431f84770de9324e51085591445313e1f28d4e86af0d5c6278c929747189c3148ba2823f57ac08f51ad94fe066c55d4d359a6a18ac5e24d5f8d861b146af4d298f0a34a25c4c6270c522e2268fc68d2f7d332e1a48f73020131ae6658d1f23ee31aa8b3c5710c5e3f2a7f1d6bd2522063c1a2438d86860e347b9c34303160d226a4d28d235a18726a1cf731ef2110c72c4d338c562a62672d28d27fe32ee0148d328b3b2a142ce8a8a85eb330417a4c87818e547a1abccbb19ca0d5c6434d338bae35325ccc6a10dce459c4454b93972633cc3158b989a4f350c1354c7b9a4e34cc6a44c599fc62aa2625cc7b18b20d641ad8c4aa8531b0c2d84d3387d60fbc6994d2787da0fbc69349e18c522782a09c55d12f51356341928f09a9501e7ff8e93087a3feaa00c68d2a614ffe2189399251a031c0ed50d9a1b2393a6a6cd4d0c394ff6013856508da05a29fcc6ad0ca6597a8a2c4650c453c7e259862093eb147c4fa47498d3a1d22745c193071d39ce21c8f98935b39cc8a240af81e202ba2c7c58f1359261e1af89869b433684745843908863fe26d0cff51d1a10f47f94983840a260a6cfcd9f1b423c7a9fbc5d124c14fbe71e821d1c7d4dbe06290d29fdb009c2074e8b9d1e10d47484e879d0e3a2a7d2ce851fcd3b6e2b4936e9cef605c8aa80cd1db539ce7398e77088a3ef2739c447088239ca7c7c6850c3d3a2e7f694011d153a0e7c78e831cda08847c54f8f9f4a3e3c7c053eb9cda3e7421e8f9aa7cb4f9410f84431f2d4f6e0d9864880cb09e403251459cf23efc2218fc4a1b34fac7b24feb819e4362032c0d704420ad48a280649f833f047f550f383ce399a735ce691cd610d47334feb9cee39cc21a8e749f833f04221843d1f753f068798fc09d1300c40178004834b03540d24e859fd63a149ed8e889d0f4fbc744843b1d0d4fbe21f93fe9fc715645594e859fc610d474250fb818e43ea9f5c4431ebd4f663be8228a30b33048c253d19476156451c52b394121564503507da0fa2a922e9d2b30ba641629e6c10918253b86239847d1dc11d76250875ca79729342ad8a50a77b49fc50b53bba212171a9dbc6bb0ccf219c43488390ccd0dce4018372a7671b1c76a44f38cda13ca1bec03d06fa4ec6043808304e10df601e86ad244235a41be916d1c4603229d6d3891cdd41268ed904927e54e968038156a73728dc2ad8a3aa72f1aac2c4c5890d114e3634e82c928424c6a9c3c69d0d76219c3ce960f26854e0e0f5955a9ab744ac09a82289393534c6ad89c8a6ff51dcb9a865c96530a8432b8b2907291f7610c973505321f729b6c20517fd4da6ad8954903ce2d629b1c70124a94d66aba8a34a6af04246814aeb86de2baa683c5171a0d334606f8cd08ed31a6c3b443a9819a0ea2244c65f091104162508104a3b303748ec41a381ba068a2c4c6810b11442e0c5910aa31f0d3c8c752ab8d5a4aaa68cc1091a31164e38185929b8301f46e045d589a6) (q (ReplayFast.packedGroup 6 0x189ca6145899796189c87797910cbe0fcc59e43318c4e2fb2169c6270f120b4cbc88331114e156c92b8c730d5e282434a84d123de1622453c62705a65e4432f83f317da281a198c2d30c4e229ca2681e32f222be412283310ab6158445489ff20323b645ee95cb17ee579276ccab515622fde844835904560e2431797a097bb189cbc889ff20321a542aa87890bee1344840945d2efa041c8558ac717a3174482c48c9a1120d645ee48a9a5b6298c46488cb0d3242241ac81c70e4609dc11793f50712036c87584af02f21d0a198c6272f22197c45783e5020e49ec313865f07e643bc59e42d395f2091445389fb05a60cc45fb950a86631e244538af9048a27ec169862702de1adc345865f07ca0fcc1f68331115228c436391210da219943dc8bd10c9a5e6c115832906aa4e4436a92089153197c345932b10ce558c306950e85a7189c5188bcb298615549cd88ab11522914268911706b2071c433887127ea0e243d987c90ae212bc0bc91290a9e0ab415381590e86404419690eb05a608ba5fbd5c91db24e6a5e8c69b14812be6313878902de0d4c57c979117a21abc3d886272a1649b432f81e707e62d7a5e8c6272f222f2c34a8bd114892be657c927f13f12fb632f902f115d2be60b783530f122be435787b10c4e4bcc32f83f315dd1ec638087b095f32f2c34a8af917a3189c87785550fde57225e5c62725e643bca43865e914f05bc45386272f2228ca3d8c6952f0a11da3c4c789250a293434e86bb10ce1e743d84b678a5e40e23d8d383146d1e26942816f0c4e5e445b387b12b921e249cd47b196ce189c9428bf72f22542c9cd8a2f148a445c1ad886510e21ec43e48a3118222b5450a4b678c4e4a1432f83ed07e649b40f390ef2f2205bc35b831b279a2f2c76a8a450d8e18343ee8de3040a543c5f68b6697975d945e88ad517961b1c890860d1a952fde942816f17ee40945194bf78c4e4a14bc892c10d3a4a14313816f24da197c89081e707e61b1c5ac8bf715aa2f7a960c627250a05bcbc88bcca50b28144fd928524ae31cc9c689fca50b27ec313865f115e0f941f98107140e27f48538ed50d8a2822864d0c92e35229e0b78a00852b339c14a465f8d164edc330865f114d27d66928d53020e27d25f6cad517d91d66a538759261934b6696862b177549263639400a47b28e46838a36a45749fc50f4cff87da33fa4d3c9a72d1534ce6998a26a40f18a43138b5ca28b28842b08a1e915f22bc32f866b2635449e93f8c92a1f3172ca3d50098bb24022840c4d127f9251e3878946a0df175c8a2505f89a6449a374c6c30dd1400e1ad92c09ad31564b344d0b816e481a26ec0b509b92fee06e982e96e30f2498a4375a6520dd25aac33b247903ee02480fa8e4b145c3924337810a0cda4f2c0e521011c6e2b289e52501060611d9249291505be0c0863f297a06044e08d0b17f606040b78b550e362b746398d688e371c6cbc84b558302342c0b795c916aa2b7457393b315c92d5668581812b922fec0b7871b16aa079c9364b5596aa1a745b84d69a4fe2b3c9d98acc96e3448493686c703ce2d5a38dd4950e362dc2637d26d2242079c3628b6097f706044e090032ba606040b78bfb15ba2c4c9d98b0497f7574c6b48bfb0d3a31bc5ba976518a232ae3158b9a97f7574c6b48bfb2ba644849428caa97f7574c5fd8d6996ca306c5eb8beb0c564eca0b7c6b706de397c1a687050d5a48846518d6902de41fc18e81ad077d400e0c092e11a1743e40c04cab8d8e2e0a5fdccab0d760b2c433879d2c46289a0c0c18117f641bc54f8a130c4e5e42624c627153d2fee0c08ac2961b15845864ad5847636dca5794490032007485385fb0d0a522493745fb83ee12d42374181830241bc56a86b7233245fc11585fb20060c745fd8d0b20be21ac62486272a0e281282fd51f28c9342e88b886f1066219c3d995d3245621ac8778ab717e229a455785251a1647325fdc23517f5400e989829120be038c9b54bfb86d25554b37905f265917ee56a818120de2fec2fd951310d63126877900318e517ee5fd94fd15aa45fc914911710ce1e743138a050c4e41bc56a979f0bf64e0c1888c48a8cb5194a83d79f14c12feea7e8181222e219c3d995d321de41bc56a917f24524664115950706222feaa83d19904560a442fd8355239a2c4a5fdca692ef62feaa7ecad5057e50f2586c6272b8106068378ad5233245fca7e81812a0e54b476d869912f254bc28f810b1076548c0f58b0caa5f32a4bcf8b2aaa5b541c56a906f1db6547e3139513af22495c877550795aa41bc8cc917f29fa060476d922ba6fa42ac5344181857e1c4435b82352a0e0c741b495552cde40140c081b3247e0064915954102d62e542c386790a99541e14883552e560e22a7ec2bf0e2206c4b3783552923557c1c4548787e630b2837d06f14890abe18882ae9db71a5476d506f95aa41bc51f542baabe5e0a99dc3550c5e410a837d33b2b9241ba99dc3510c764bcc837d613146d2b8e317933a8bf745fc8cc82bf0e1e0a449898d1301c64dac98285fb2e592b56a438ad520de34d493f979115c549b6244942b224141be5228ad5a90e5244a898ad52c32541c50f862724d92b562b496190d2a53f456a979f20de497aa7ed61913f2189cb0c94fcaa27521ca48951f222e219c41c86c313f6) (ReplayFast.packedGroup 6 0x10942cd89a90eb21094a698907a4fe28b23acc64b29a630fc61685170d7e219c3ac8b6b0d9256da3accc3f0a2e1d622cdc4251352166a3a4d27f16f1166e3a493bd0b36566c34e868d24fe1aec8f98a191442288c512886728863b522cdc581120e166c5558a5b157a16c23a4ca15146228bc51c8a3d0c521b1c3a449a98b0210944d489f50c5231a451649f59152511493648ad8d1a213c98588ad03da47ca4d4c70f0e39241e314859b1459229e1a8871120564a4a436c40127e51646bc18ceb26cd163623381f7231e1a0c902436b8476492c25a92b106d51096212863d297a229a212c70f0b1a160488b88670d861a34453835111aa241c212959b109d10962c0870f114e0d4448382bf0b1a445c43387b30f3a10942c889c52706077c8cc943d04565dec4ff4591857e1c3c2c88a508bb75cacbc14591a22e2194810942b14a510962c0870f06a2241c46a82bf222e2194810886d109226a44fa8591285610946124591a61e16446414425a22e219c40182bf0e1e2194810886d109250aca128c3b15e6176cb95842493eb30cc57885cb2f1a10945f3862f0476271e61c8cbc93532f54a158bd2920f469433c8677115d229e2c6911710ce1b0c2c0868d114e213c48394452899241e88b8867107257e432588df89a222bcafb925b1a9d16362c0858d11934d6c2b582bf298116362c087110ad6445c43388390d861a34453884f0b1a174431e977711925b6c4a382430036027424c83e5288a17a238ec56b08ce50548b182648b1b229c38e94452c321632464c7110ad60d344e388d50cf222a4457d3d724d618bc67148a9a24e4f42453c6290e3b285c50a8703a88a2712365c3ef293d06ae0d594b88b2f1b0c3628b468b274a744ef88368b03164c2c082d303be271452645938b0228da2c8d4bd0c5e43a22c6d587148107ee8a981fa8b031604169858983be107a2c0c581148a28bc34e86270b120b4c0ef84890b1a5724890458d8d2a0b4c0ef958724da29049cb939a8b1348f46348a3c8b030b4c0ef8627222e219c41c85e907ca1e74370944d26162f2c4fa95c885a70b4c14a8a9889630b6c8044331869e062a14ac33105a61604ae9858d052a12c48778ac30b2e2adc55786c52bf61494093898089630b4cae98a551daa22bc362810725022aba14ac589066216342c0829505a6237c699803d15aa22a4453429585a6133c0b78ab714aa34cc2c882c9007a2b54819901b14d20a544c0852109622b0c54587b32d4e454c1158d268b2321c43e488670f662954699803d15aa5e64534458186624d0408382d30b0216342c888af2552049c2c2871a8b234d0408382d31d4229522c6c2d3147d1606198816f05a6162431585810b1a1ad490a84cf0d2a18ec01e8353120e0b5409691be8b1b4d0408382d30b1a4d0c3cd902124a61c3431d8fd3007a15c4a4e8bc48b1b108c5ba458196ca108e01e863a8663164409383310b020b4c9618a3f156e295455285172a72529c3628ac319ce2aba198c58105a6164496186cb21de237c561858d0e06108c19845818b12164c38e94f1007a05bc1698a3f156e2a9428b86bf10ce21c43d987c9119229a416588c715861f7c1c08ce706aa160486448c985aa2be2463d0892a9a44a238ec5930b120b4c51f8d33007a1c744e188a794d22b0c1ac86992112553439146cb94aa3b5487786c51586480455745938b120b4c2c994f1007a1b2a3c4cea119011b2e55b8a55154a145c35f886710e21ecc3e4979914d250f411d8af905421a14b3e971b1585164e1698a551a661a7401e86bb10ce21c43d987c92f3229a40c5d43d0316023485f459185a64b0c2c8418b831636dc342801d0bf5164651f89812b322a922c4c16f05a629ea2c3c03d06a50ef61de92648663164c35786490dea4e442c8911885a71b2c19882d3114d0cc616983310d961e242c385892f2231cc5f6458997c6572460c86c72bf6149409389a88b0f16240b782d30d961e242c38a9f118e22a6357923307061ec6910920a8b0f0d4c5d386af0f610cc619886cb05a6494c54f43318d960b4c0b78a370b0e49fc56a8330914f2b542c346cb85a61e244538a9f0d5e3acc365955305a62cf445386cb05a61e240b786292aa629cc54b8a9f14c228dc54985170d5e1c04165863f24661afca7286f506aa219c43781eb03c615c4a0f87b3106616d486391cc914f1b2caa988a68d970b4c3c4816f11524bcc96a927f228a1c7436592db15264804a2f471d85aa062a365d11710ca408434c86cb0d16298454982cb21562324273871c91530b4c3c488a711520b540c58587a45628da0c5c7191b6e49bc925943d13ca00640c5816b2f0212d42c3846b22f122a64548b3d8cbe298451b8a930d8e22bc27595fa915322a462489c38d5e164c4e148a998d234d2453c2d30f121a648778629114e0b544544af9a49642a4a1e48a982de29cc50f924b287a0d54ade48a7a1de162631482d302de0cc688b88710f92219c3ce8a7314c228dc89496a321125e7c88780db22810b4e16987890662156e1bd902286631e2416982d50c4e0cc42ad8589114e49fc454937905aa2b545118a290d66174489848a9a4fe156c2af83e515aa288ca3e8a24914f189c52295c92736445c26888671072229c9bc85e1148217243599130914f0f949494589aa16495a198c5890662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50fc27a823f291e18723acc1ed13151d362ae8a208e9311840ed45d385aa174a1e3d7c3078d1c8627a94bc8e075e84311864f18c91b960678766867b0cf4006465f88ce427a232c465005519664f68cd48bbf488457545b189c63a722cdd4470c3e090401545818b4644144f844e380525332210c1f502dd0e16314945a86eb1c3c1a8875886e70f942f2433788c21882159c34f047650f438c906f0106026cb179335190e2792058c581084202c4994870105660d3c11d818123da0dfc230920a85670dd4058842104171c0431f87df0b4231541c240b188420dd42c080b10b36082c34a856d06e60acc2ff8c8b0d762194810833706aa138c2d88723054250f40ef89c514a2296c12f8a568b631084058859b041616041ba83730566138c34a856d066e0d542ff8c8b0d76219c3ce85b118c64e0c58f45b1a7ea15d453b44e38b020dd434a856d066e0d542ff8c8b0d76219c3ce84e30e460a84a1e81df138a294a19bc23b20de0d3c821924b068e196419b44e398ba4e0c58d42b386ea1084058859b06e6082c15985810ada4e1c52d42b386ea09142c08699222e219481082b309c61b943178c39135e4fd49c2857512fa234c28144e3a22e21948108375135e29dcb768a488567445c43887c910ce1e741ba83572d2e4fd41c482e3095e07ac53c8395072e036c13e817924260acc8448793126624c441a4373a94a1aec43288712042138ca5286bb10ca408451e87211489082e2cd8375016210842c08373069e08ec2ff934b20de322c35d886510e240843e485b10416296c4e28a8103be177638c8af9013658ba105c37519161aec4329021069e09142ee85df10ca40841058aa12c16293a105c8652042219c40b879d0a2e082c2ba84cb1ad21a142c8420b94a2233c4688ab12a024e0ca4e86330415177eacd90ef0d861aec433959b14a62ab455c8aa3138a172c26585df1d69177653b8a790aea5e0c99d93f48b630dd4271ca450f9208ec1a78a3309c628bcb058a3a89c72f54a80967d0c5e0a844e343738162166cacd842106e6138c52d869d0e9a16c2271c03d19720dd41c3959b222e43bc43887c90cbe138c4d793f5072e17742d68ffe8bbb445c43887c927ea16bc1cb44e3a22e21c43e488670f3a1a6434696970e064c6c17181df0bba231c42e84e3195d197e1ba8a7714f215d48584373948a0dd42cd80b1294a1aec51988710f9221943d3902108420914372865f0c1a0dcc980900319065274b3e83970c6618c406d85ad02f2245448b8be92ed61ca21b9d4a506ea1aec4338865204232e445687210d1a30bc6128bd506e62fa232fd4a506ea1aec43388652042200c68a865f0e4326bc51796ed14751c7628d852115451c0e88b88710f92219c401879d2d2e0b8c65281df118e32ca32fcc2f0d9630922cdc0b10b021084212c4670ace4cbc26b845f0f7a49ac0c684950132336c27a914884d354048b3949c8163160405884210e1a3f92058c58106ea108435b831b0e1a15ac134838726b600f48be8713011a380ca51865d1896147c0d480b084b71c3431e97770cba023412d871284d30d3c11d92552db219ec1c6426384760e320b1d35b0e1a15ac233875920f61254026809904d2098c32e8eb11b3a058c27a44218b020dd435b84250e02108446a83530b36476c309459b8e024dd485b8b5527ed108638e84210c1a166c35f8c770d75166e1ba8581084a3af431f84210c1a166c380865d10e21f2432f8b2916de56c44e2465f90e21f241ba8581084a3af431f84210c1a166c380865d16522d622cdd27f1a96197a210c71d0b02109475e86b70212108442b86bf10ce200c2cd8703142d166e5af86cb16c11086acd86b70c5249fc2cd8c0b08411c7663484248cbf18a435d88a924fe219cadb8c6f0d8a2bc22cdc6290d7622a493f88672b6e197c36283ef1845109621285810e420dd43a4871d0d76219c2cd886d06ea27d2436c56d265e13448ed926b115e15c42eb93f5139a478483d459b8d8615b441c86292c3256dcafc932f09a2166c83d9739115e101c0b3919a8e431d2438e85810e4226a483d83e5145a18a4a8c8abd0cbd1c861ba87490e3a1604436872113eb285c50d8a2514460d6ca6847218ace119cbb8849504ca1c8405c80e50d6e0c6c0fa82191a2627e2483c5711f9521b636186292c3222b23a4c6990d3a1d24a52471d8b021c74436871d0b020dd438688d506a61c3446a9351066b5ddc19a93f68e3b160438e8907135340a435d8867145a49fcadb86c5186d241e88b88710f92219c3ce83750d86160438e88a92b6e1c34585917b032a15c41b6862f0cba0a841cc8ad116de4e0c5ac471d8e1a1c72456c64b296510964838a4486eb109434a83750b0215b49f4442586ea33e4212467f8ace4cbc2c644258b0244cc15f8425047630ac83792b1013640c432094bc884b160433f83510e1e44cc3ac8cb9084a566c52d869d1daa10943a6c6bb10ce1d343468a6f1556296c1b98ab48eb3159c23391a50cf219dc2a6923b27ae063492c84f486df0dbc0c0467f99f244cc1a8856b0fde52f433d86770356190c1b5966f1d16170a2f0d5f91159166e2b684d108ce353c0b483e5004a35342f043758b361d642c086b713520dd433f86ab0f5e184a4d4c4250e92563c4e247598b02166c3ac86ad06e91d662128a448b37) (ReplayFast.packedGroup 6 0x8fc5ee81df0d6e06d468d8fe9182a149c4e289dd024e31b211fc6b70a363fa40dac1a903560c82011c0170046102c2a5822c836701bc460870d1fa601bc18285be82b701bc3868fd322f616fcbe681b302b60be411f88d9036a0c1654281a926b106d603781b302b65f342df870d22f63f4c2de82f9047e1b741828c05036a33b211fc409047d06d62df870d0b7a01bc0d986dd1fa645ec0da83058cae102496c81f513da518489d86191b3d06d62df870d0b7a01bc0d982f902b6158c2aa8fd322f65f340da840919e608fe182822c836b06d41f7859c836b10240da88d9035106d60ef811916c63c8c7908e43088e33bc68b82e882b7290c3868fd300de45ec2df815b036a2e1c11f8a9d07d62a3a11fc959035106d63868fd3155201bc547917b0e1a3f4c2de856300de056c11f81b30b7e0fac4a881b5101623ac28e81a913c508fe69d8d2b07d634220adc70d0b7a158c559870d1fa606cc2de85bf047e056c5c3423f8aaa06d440596e1155106d60ef9402836706d456085bf22f61c347e9806f036a06cc49081a903560c8411f41b38b7e45ec3868fd300de06d45478c7b081206cc50881eb1f1a3e547cb8613064210ec22385fd02aa39a20d9c70d1fa616fc0d881b302322e1c03b8ef91e4a3c847918e4303d607bc3ae41b58c1601bc38685bd0ac6155436e8fd322f616fc0ca97cd0cae0c141d194e1262e1a1c26d814b233e060ca75910306260d140da80e304e62e4c2558a0308ba26a449844aba6fa32846068d19223a33221d1d7cd0b7e1c34037830522f63f4c204822d01ce01dc0aa9316860b152c98b80270296060c182813080df16fc037917b16d20b4c308815b91ce06a2037c5bf22f61c342de8b690c821b7403793b10cae09cc4f680e3052e4622037c70d0b7a158c8bd85bf1fa62da40ad806f2072195c581811905a61694308844f170e2d3c0028d9f1dea3bcc77f8f031c7a3bf477c807b1422253c5d283210746035c58382a31dee04a43fa406f8c82046416986dd0c22114c5c380e7245201bc32b8019003a09cc99c846f169e3b8c6cf8f031dfa14cc695415ba2f61c342de856302b616fc8038fd302322da416984330dba169432b82730c222eb41198b87169e3bec7798eff1e0638f477e84ab01ae1f5cb914b698cae077c38685bd0dba3f4c8bd85bf11b2138c0fa86110c1a5f9c4f68619227606a414b9305045631a40d58c2b06425a7468d8b69153e445c54c886701621e7435a830f058e0b8c51b4b699a6e32b460f969919a521fe01891f8904f1524b9848218ace45a2235c46b1042395c21d8e58904310f421f8f7888d73dd472984471eed0da6223843f1ff10d0e2998820847f046420482d318f62e1c78d4161aaaa4a9416a930702c2186411f9411031241fa11fc1612aaa11aca754161869a4a9412082d52ee20d0cbe381f50e1e55541b4831306460bac11f86770c2e058436f831129d614bcbc291a50a7e04640b78b4f170e3bdc7828f0322a2209c43f423f869a4a9416a97c703ea1c3c11f93072aaa0da4189861d0c824f6c0b2978520fe03241df8bc3247e0464a0a816f169e2e1c6d29370969f5da45a797672c022da25e1c1ad055d2d3e5a7976717853356a0a904d22d5333684b911090b31a8417796a110b132e6164835b2c9932ce16482051d925872657c205194f5874154979c8a871e744018542987b30f41484ca5840a5e74b0e4c9b86be457a2a1c2e50ce256a20e3c3590e2a071c844927f07124fd439180db02f20a0c67e436b86aa22ba0e8c34d04760afc8cc8c2b197a4b64271804b03a20b6c83a8d9d096a0dac2a14c2f887a30ba641c68d0d22303263bd3eb18df5e4c223843b1cd1318e7c3843f1f153176609910f194d312635d91170d36347261fc34f0476477a61ec31d063606b4b374c3b94b22b141028a10986f3a1c5474c2f9d12019a613cec716ed3096b658130869758bc1a54c198d124144081972897ef03540354beda44619725f4d66f06a227b25eec0e32a9d2f5613c821d28092f2e07a83d51d392efe9b4954917fa07945c74bad88a25baa5d3c21d1cfd2de65d69593184d174e71985d295a726a45694b758a0a416a5b7cba31a592dae937868503ed2d560f691e493571a44aac4967899e580c1f28d630ada5df49ee905f23b62d344b394710229259e0838967252a30f43b085cb27f6359c4d58bbe968f4e645a64b3d960e59d49c74b29a37a4aea58fc86710ca205c810859081a3034423d4b07893a11cc8134afba7ba48e2579cafb160d2bae747843b1d21260e4c18970957b5b7c9d54ab980323fb2540d1a329ae01da53cd1712e6a424a13fc05704fd1406038942f0a01198e331909c84ff072413f905293eb5ad46a2909286874c14b5a834293e30c249cf49eda15e22724f2d38909252176828885c939b159c94b41698ace119c0b449c788d6076a173c2e70bd126d634691c4935307ac0f38b5a9337193464d499583d6266a4c5c1091999262604c80ec8e9b1d345124933a2e657cc0f38b608eb31d644c481eb132924c682b94010b9621b2234c3090ba90f8e23483fd07c5245e1f78c148ac31a342b08ff0922b471c20684fe915b18a445648c78d865002457c2d5249522b60f6940091533e4c7ca843d1cd521b64da83f319fd217697f8d268f270b541bd924a8ecf)) (q (ReplayFast.packedGroup 6 0x11d40e0441d81de39bc7d8802f06ae4c0c396873923923eba077c0ef1f56143405940ef81c23b4c0738f4f1f6202cc7d780b51bc210747d480470e9a11c423a8fad07a61514baa88270a5e3ccc0ba876302be03bc28791be8ec71d8c3ff8d968e9b3ebc24f80e71e9e3ec41ab91d90ff21fdc87a87392372160e0708ed308f7032c047441d81ce3d3c0708ed31f5e11f488391d8861b3e847be8583225e47f2151cf3303835d5c7d6412981c239bc7d58357019600d4033872b1f5e0416870895c81673ebc7d980b301fb16ac7d840d1848a093c1248f7d1f3e014c89b40b39f5e3ecc250835712423eac23d8ed301663d3c07380eb1cde3e8401780131f5a11d419f8d3105464e8a009c0e71cde03ac7d081051f5e12841ab80cb002613043fb87391016218a009c0eb1f42039c737807b00b23ebc2508357019602ec05b80b51bc211c423e86190c2a3ea47cf83d3272609dc009878721d61cbc3a1922d0b0605f409980531e6603f46124013849209dc02c822f255a07040098f7d2e5250c4068817d01fa3cca059c07b00b23ebc1ab8bfb020a3ebc2508357025239bc0748fa104ee3e7c05987f921ea1864b918fac825305e47d784a106ae032c05d81290ff2208c260847108ea11f47d68fa930124e4a094c02f06ae1cbc4a841059f6a04a47d080eb1e9e01641ab8faf061a221c3fc87f5083a207c3198104883b0d5c87a841c861b3d3c03d8faf06ae2fea094c07b00b23ebc2508357019602ec05b8de1054209f46688bfb0ff21fdc3fa8f4f0e5e1ce40948b2501ce160c7d38f331cde0cfc017922d1f5a03f43a6813308e211f40988fa9061a5e24828972888f724847d58fb30fae3eb40708e6f1f5e3ecc4a1847b1f51250e58387f70fd2475a23dcfad079a038c7a7817901ca3e8402c8faf09420d5c06589431f3e50c423d4943809a3eb407280e11f5e250c89c85839cde344c2c18f7c92870f347d784a106ae4f1a3ebcfaf09420d5c06584c701c63d3c02c8faf09420d5c3fc87f521ea1f5c96b80a692433ecc4a189211f5a253c76987d781ca1f5a4a7cfb3128624847d6894f1cde03a43ebc7d71f41253e4908fad0fae3e84075894e8faf09f413b87d71f69253e4908fad015a3ebc25083570196253c3958735103e1ffcc11494f9e9e00bc1ab895092433ebc2508357129e1fe43fb872f0fd224847d080e501d603a47698f4f1cde00bc4a8d3031f6124867d7827b04fa09dc7d38fb51f3e24849c7852f0a66442c799494f86ae3ebc06584c108ea3b4c07293a71f41250e7d78fb3094201a476980e101c602cc7378f4f1f5e0d5c06583d9126304ec7d843d980aa1fe43fa872f014e000c03340b386ae3ebc06584c680d301ec7d78fb309420d5c06580bb017202d40598f4f01ce4ea47378fa100aa00bc19f8fad07b2250c59281291e663e9c498983500d124c607e8e6f005e3e841ab8faf019602d4689894f245a1cb439a87390ffe24c43a6494f81fa378409996bd0d6a14247d88e9d02723c224a1c3571f5e032c3fa84c11263334423e8fb5124308cc7d4433f9cde00bc02a8fa100f63ebc2508357019602e423a8d3109824e8c12282490fea344c7cf8b2502524b94799833f1f4d02ce7d9817900f63ebc25083570196248441a80b30fea14bc260847108ea24c2490c19506ae0154737844f0b7e250a1abcfaf017637842198fb1088210ec7d48fab07a21bec1ab850920b51bee7d786019f6210ec45b43579f5e3ec42208fa9088e39bc023843b1f560f4405a8bb12c5e039c7a785b30176480c300823301d216fc49083b91f4e1bec1ab4931a0723eb2490c0b7017202d4b178bb11d4d23061198faa916f14347d54885a632202e12487d78c323e7a3a6c09104924bc47cf47338dfe1a94ab291e30ded1aa63fa94588cd35694a3c464b83ca3e0a307d36128f116761c080c889e71aa4b4d44ab8aaa12ac4c780b120824a2c279864b166a12ac4c780b120824b4c9c187a1107a51e430592fc8957263c2aa84ab251641043259025166912ae32584f30b3a12ac97e955308e22cd415481e5131e172ca3c873310821e94b1182e9059e0aa43e48781182244ac114813502ee473c2ae94228b3b12ac4428351069a192c8c18b3505961d3497e96230f4220f4a3c898e895712ac4428351069a192c4c791830e9a554cacd81ed221e1e8441e8b3526be0f9483d44ab895613ce01e874c89572cd4122839106a6263c255855d0c961b3cbc8904103ca0aa43598eb70efa1f0c11496ad072a07fc1aa9485062a25fc03188b68957192c0f282451546192c1c886d70d9e263c0fa97911552393430781b928263434291819b1e91104e9ac8a84881751a48dd862087471a143ef833b2e350da63478668860b08d413742f982ce50ea11fc80909e506d60858edd082506ce28984db233d056e351869f191901be630940706d22baa011cfc51fb208847514017a2f616fc037815b05a62f7401181b3036a08fc00280171e463ca423e8a82802f195c01181b30e1a16f48bd815b05a6077c0378fd30b7e18fc31e80170352269ca6e8c48802f1b74043801701124d248bb423f8b7e1c348bd815b05a63f4c08c94612d7e06bc00f84f4836b45ec386806f1fa61022011c70d00de45ec7e984090b7e45ec38685bd02b601bc16982f91fa6008c11685632072) (q (ReplayFast.packedGroup 6 0x1b40098f4f0006378405a80ad1e1102d609988512212123c0c1942c816711d481e40a791b216c2036c003026601b47d4942f1cde3ec409c975b1e11024e06997a5011d01b6099800300da10cc22180771cdd01b6769847d07ca004c7a7813300da029c05e8e350126483a053c0131e9e01a423e80d309861fdc39c91c881273e9c04280870112397c7998f9f09260c9c495406d80da39bc7d08ed3012611f439d87eb0ff2218c92282491f6a3e7c30c92e31f59024e73781330e5e489c68980ad1e12013c08a80f51e1101b60368ed2812304143e6406d8266000c03b844f1f6250d47d54069894612847da96f11f6500e623e87d4802724c473780031f6204dc3ed8f08800701a47a780131da603847378003026604d4784804920d5000e0098ed301c239bc0728fa100063ecc0348f4f1f5e0d5c0368f9f007209846898bf730321cd2036c05500fe09dc5fd403980263b4c0708e6f00aa03947d080031f6601a47a781791f5e16bc25080b30d0a1a0434380cb017237840ec82431dbe0cec7998fa700fa0e4cba6401380063ecc0348f4f02f23ebc2d784a106ae032c03d801309821fdc3fa87fb0e721dac0d181a1011e04cc0008039005e029c7be8e6f20e23e84152809280273ebc23e8fa900263ebc05d847108ea4e4c7d6406980063ecc05980bb016e02e491f80eb1da63e840348f09016a1d7c0488245049201b47cf8f3302fa076412180f12361024605a873b016e02e405d923f1da6039c737802f00263ebc06592171d5e02447d48fad08e24e4a05ac0691e1202dc05c80bb247e3b4c0738e6f06ae1cbc91680ad82723ec2034c01300063ecc05988551e6605f403480ad039e07e2056c0b7017202ec91f8ed300f6039c737802f01d63e847d780031f6612841ab8d131efa489c73b824f0e5a09f413b87391f6a3e7c75786191f5901a60758fa1016e02e405d923f1da6039c73783571f5e013c0288d131efa3ea4913824f225e485a009c52f1f5e000c7d980fd016a3d3c07580e701a23b4c0018fb301de02b4034833f1f56004c7d640ef81963ebc1ab80031f6612842bf88250ff6131a05acfaf00063ecc25080b3019602dc2d780ef016a3e9a077c0031f663ebc07781a307263e840748e6f22ea3ec2077c0031f663ebc1ab94f481a33ebc0018fb3094202cc06580b701ca038c7d08f4f0b5e05e405a8fa70726068c3b2881f0afd02d607f8179060e04c42bf81330ed901b605986850d021a1c05c8de1048a092405a40039f5e01b47d4800301a239bcbdd872b21c2257445b40d1916e01b47d480e11da600ec7d7847d12ba1f6439c8582800704cc0368fa901663ebc2868fab093e03fc8fa8fb1060e50d47d380031da501b67d7806d0946127c4608fb4816b3b7c7cf406d9f620344059806d1cde03bc09d81391e9e0c1c8ce8f0880db038476980e91f42011c05986810d0e0d5c7d780b51bc20c1c07f850d2d0e3eac03681451e1200dc91b8fad07a65aacb7b81d9164e09b450e40ef81a202cc1ab8faf1cde03bc7a785b3060e03fc286921b1f5601449d788130a52138408e40ef81661a1418380ff23ea06bc0d6888322c20cec30f40d181661a14340868706ae3ebc05d80b9016a37847d380031da603447a780e725d639bc7d0827b1f6203bc0bd8f330a1a3eac094922d0e5643848329723078a3eb44138c1908e20c32094c13302725af478482d5243103be737802f00f602cc1ab80cb22aa344c0e792ba81a33e9c0ca80d11cde03a402383b91f62034473780e91f420e4c13d817700063b4c03d80b306ae3ebc05b80b50b6603bc09981371e1214348698fab176201641e2841a81df01ec7f5893b1272315c44c40d182ee000c769807b01660d5c7d780cb00aa00bc7d885b302764c0c3958731106a1dac1408e991e660d0480f400386ae3ebc06580e101ca038c7378fa11e9e0e4c0bb8fb101a2000c0e040d18b6604ec8b2930281673ebc05980d11bc2128c24f849d1f6a3eac7d685050a164e02068c0d11da63ec40778e6f01c63d3c09d8faf0b6647e40948fa901de39bc05980b51bc200c40198f091efa143c2838bca8383015499f86a882533ec40778e6f01a23b4c0718f4f027602cc286812881a33ec40598faf01a23ea40e09435116d07060688fa9046202d405d80b3017207047a792eb1f4203bc7378fb106ae3ebc91693190e561cd412487cb0ffe3e7c87e8fb50c32475c7d640d1846202d405d80b3017207047a792eb1f4203bc7378357073e034498c441d893a3eb21cfc231016a02ec05980b903823d3c97580ef1cde3ec47d78de102723c2407a850f0a1a141c1ea8e9d061a3eaa118c0b5017602cc05c81c11e9e4bac7d080ef1cde01ec02a857106ae3ebc0658ddf08e211d423f848108fa3eb47d483d32eaa209c79982311f6a128c13e839f245a1cac3f388350c6e18d40bd9650873f03bc7378fb1016a378409981391e12014420e80f5233508c623880b31f5e11d47d6847d1f520f4c4138f332eaa1514a6480b5017602e40e08f4f25d63e840778e6f06ae378430c86151f3e1a2413b82490dde0e7c11887870f061cbc8a1922d1a2604cc90f841d816e02d402880f518490e7e6f08323064e3e9c1cf8cc4838303bc737802f1f6202cc1ab8faf0b664c0c09d872d0e621ce43b58e991e6610747d4847b08e2) (ReplayFast.packedGroup 6 0x1062288040811f11ccb8f404180220102034c0030106413c7da8193006e3eb425b80c904ea0a3c7d08cd10ffa2dc44148fa90c6a0f4422691d280834e24769403780223b4c01b8041011e3ecc0348f331f62001c78480130006027c2458faf1f5211042d584eb0a52001c78480f10026203c86791b6806f023c01b8fb2811f001c78480691e6603c40088ed31f6202442458faf1f52023c73780d90755023e04880111da6122c7d48faf08e23ec40038f090126023c7d540938122004476980071e123ec42458fa909d63ebc220940b089e2a12048c0111da6000c05080071e1202447d484b300d23ccc0088ed31f62004c001824501260074020804b08de39bc7be852f088a35747a782bd04ea08dc7cf81c5045e1e1c39797bb1f5d024e0088ed30006027a048c011016a3b4a047c0912e3d022e00c82dd24de0272034c0111da6022400180691f6612cc2a4818d019250740b680250032040c04e924b046a0d3c1478cbc80e71f443fc91d880d300447698faf006e3ec42d58571000e3c24914848b1f52502c275917b154500e600197f0806f3ec40038f091cde00c400991471f5d00467d780d3000e3c2401b80131f6201a47d4844109d6472401c873b0022083a034cfb11f5e034c0038f09006e000c03483d100e63eb423a849d011e024c39f8433088e1ffc73784c5008e46042d596b31f6501ce03483d11f623ebc0038f09006e004c05980731f6616ac250809323f211c47379039008e1134a0b40738a1a01a67d88faf01a6001c78480370116004c7d5843b093e024c23884751f5a02241e980d11e9e01a4a6488270a8a5d5479984fd0a5e03bc7378073185d03be1e986ea80d33ebc7d5849f1f62004c0018fb30b5647e40348e6e81a3127c0038f09006e10ec04984751f5a11c406980130b66365c3fd876b03423a640bc8f33104e3eca05ac0030c8d02ce21980032a520472039c0071e1203c4395872d0eb61ce40af800302fa05ec7d98fa709664dac976818680d30524a17403baf76453c5834007800e00ec03493f301ea001c7d48fb1022e39bc222807280d3001c7d48fb100761694009873110264fcc08b8e6f088a14b4003803b00d23eac9f9850d01ea51848bd82d280e7004c05a4071806a4c0a034c03b00d2001c9f9406980d203bc76940699f5e3ec40038fa9086e00ec2d2849f01a2034c88384c0800f3ebc0038fab1f62004c001843b00d21fe439780711f5a01cc769922d0fb639ba039c48b105901a60038fab00d201cc7d8843b093e014401d85a5016639bc06c84c108e21042059c0071f563ec400190ed029e365c7a740739f6210ec24f800307a654347d680710ff201cc7379529029e0fec7a7923901fa4762039c03b0b4a03640d780fd098101c67d8843b1cc101a67d58fb10876127c01d85a5000601a41e9905f1f5a48e476980d3016501a627b84e11f563ec421d849f007616940098529101a204487087f92e463eb4038858500d101c6a3f85be80d312ccb98939508e23b4c06984c0800f014400180071cde11340a28070800f3ebc0038ed3005e03d47d8803b0b4a004c034847108ea3eb481c91f9094216147d9406980263ec4223922d0e6a1ffc398876b019a00ec2d284c10942128c24e8fb31f6a3eb4a0e8089110a3ccc7d08e9900d23d3a003cfb10026000c416848b08e23ebc7d6849d00e639bc06c8447035e1fe43fb872f0fd2001c033407380a2000c2268072835f3ebc001882d1f6200ec2d280d9088e068e238848b083a13020c3cf9f07523e8208ecfaf1cde111c7d84105a072144a077c0f52fa501b6238847924523b4a01dc03b1f5e3ec40778fa900a201b42d9810480db03bc7d4803b023a01b2094c44b1f550476028904681fb11d4769406d80061f6c7d78f4f01fa3ecc0778fa91f6201b42198e6f02520474769412981ba000c416847109163eb424e84c10ff21fdc39787e92606001e0038458823b0374009802f245a1cb439887390ed6023c9688e9908e20a8a07ec0ef1f52014401d80fd020b411c7a740fd9f5e3ec42d5806d0866000c3ed8e6f110e05e406e80130ff21fec1ec872f0ed648b40359763034a3b4c1538f7d04ce3e82077cfb11f5e004c00180ef1f6616ac25087db1cde5eec39a87ff01a2409a077c3e500da000c3ed898c81a3000c238847d105a3b4a05ec0b1151d01b601d93211f62302c083803b26423ec46f180d100da215c001903f21863df41298ed280db02f47d48fb100da39bc222803b26422764009824502465f4c2418ed281a327642559639024e27aa05ec0f500765f5a05ad22d2fa63b4a036c0031c1100ee01d8fb11f5e000c0368441088e3ea473784f709f20514280406d9f623ebc0368fab00761384009850d1f6616ac4e9852902862044c128f4e80db3ec47d78003016a3ec47d7843b0076138400989d30a52051440993af1cdd00ee0368fab23b610cc7d88faf09c2004c001882d1da600ec7d484511cde4ebc4098529016b16cc2d58f4f1f66061c0a181b68077257401d847d078d01b68ed84331f5e13840098003089e112c7378fa91aa600d4bdd9039105a1cb47d68d1b0f9e01b2056d7bb08e60f2494f872c80db0f241fb40139f5e01b409991a300da004c7a780ad1e12442402488511cde02d40998003030647a482388a7036d02b60568e6e816b)))) (q (q (ReplayFast.packedGroup 6 0x4f0410e8858878f2eb42f3927a836b0fbc0da43b98da245743d289b28757443c53343a9946e1ebc51a401f804a007c2818ab8873f0bfc91a43858b9622b21c1d2211d8216721bbc5cb270607ac9a343758552079c307436b8cd230421b4cbf11aa225ca11fc1eb05d21d8411f87a286af1a4431c8b9b0da20a840ef87b9276a09aa1a1c6270abe3b0a1a0c83903d6182219fc5230a3a2a8a19eca07021627ea19cce831cea10fc7388ba71cc90c9e93a86d521690c361b58396857b55ec15e4307ac3608ccab2430591c64d0a17cd3290f810af63148b548183030419e42a789a60f8a152d13306e90a8e04b8d0e801b193c006429b83fe4f9214ac68d1fe10a0e388894885030a7462a427789964d4cb70426d8d3a0d6c3914267806641b45ea426585b632f2131c70d0462190c62a4253a5b205aa124d691190908d61bb88ae84630d3c131422fa4421c0431f85a12415083e1c1916c841b48cc854945483a74484ae480972bf1073e3269446838b0d3c15c8235113907061a782b9060906de3138368835f015427741a383d60aa475b93d883431e749c1419d939228ca0c3c471052905b636295fa82cf15b466341658ad23c9a0afc7f309a2429c049973882b715ac92a414982c202c2094c29b26f5048e34f93be823b16ec00b865c822f5b04b96410f8b76005a082c2fb186d02d635a96cc812f41ec08287070caa025c20180ab0c25025e04b8105016a1c342b38701265e1b5c233855304ca02ec892816703a60414380870d0ace1b5c05a86d308ce154c13280bb224a059c26b80b90caa1c1c01483d107f60f5c30992cf0ba656aa04bc567020a1c34380932f0dae119c04b8fcb0aa6090426e84f4820b033c05a81f4819f033c04b4103aeca2b9456681ed160903f63c58b51178a079462240138eb2004a04bc56708ce4c8c75887470ea2188c31082f902ca1a0c27a854d012e3352077d05f223d034636d867b0691033e2338567019e1b7c19c87bc819f02d42b386790d2a48ec0b380cf092e5f5ca228772819f19e491d8167016a159c349808704ca025cbb88241019e00aa05ac567069e02d4233855301a21b7c04680ef04e609ac04c8b970cb903be2338567069e034436f80b501de0984a0a40ef811a19ec1a7934b04de355404c904f0cb9034638687010cfd033e2318612816b159c4f0858c81670674b8485b8815b132c58f40a1a8a6321c82140938092545a048c2050005023e7818f15043e3912039d789020901c692b92b3166a161497b406d8ad65412034c73d1501019e1ac838880831a44106403b8b960e1201cd29d10821e94171866b10b500de2238f88802726844d881e513250046335964a80131a6c0ad400798c23d72001c0031e9e001c238803b1f523ebc01b80111f59001e00980391cde002421980071e1200c47d780d900ce1cd43ff80372e663eb201dcfb1001210cc0038f09007239bc01880371f5a004c27580ad1f5d002601c8e6f00123ea401d84451f6100ee0048fa9006e3eb401d84731f5d00ee0098007001249ec7848fa91f6213ac4e880390246049401b8fad00823ecc25383c91cde00c41fb87cd0f96115c47e852f02d63cca004cfaf006e3eb400482331f6a12a401c8e6f1f62111c0208fb30b5600ea020c50d001100fe07883428073002401c8009089e001c7848fa9006e3eb47d784731f6213ac220803f13ca33b201fc00724f500ee0018f4f006e3eb40038f09002600c406c803b00ce3ea439a87ff098211c4008c475200e3b4a004cfab006e3eb400480112e4601c47d74011806e3eb41e684a52fb61f62004cfaf08e200dc7d680031e9e11d42398ed3200e3ea2001c00300223b4c0208fa9001211c491c400980223b4c01f800900aa4eb2004c0091f5e16bc06e80371f5a129c0bc80810026436c0088ed300823ea4034806d04663ed413e82831f4250e47cf406d9f5e3eac036807188763ec2036c0371f5a0f3487a90651f5d01a60048faf0b5e037401b8fad0ff2412a020c03f00223b4c0048faf0b5e00dc7d6801300764eb201fc0091f5e16bc06e80371f5a129c0038f09086601047d4803f079211cc26087f90fa25c747d84041825210cc0088ed300123ebc2d780dd006e3eb400183cd00d23ea483290f5008101a601b8fad079a00247d785af01ba129c23984c10ff243d483240418ff201a2004c0371f5a002424e8fae80133ecc0048fb5000601047d3807300e201b41408191172d01c67d98059116d01b60208fa71f6205dc01b8fad010220d43b280131eda3eba004c00900223b4a004cfb30df600247d480411f4e0a247d88fb30a1a3eac02c8faf006e3eb4040800301ba16ccbb687ff00d3068c91c400980823e9c14481771f6200dc7d68081000e3c2400984eb00e239bc036800901223b4c0478069006e3eb41e480071e1200fc00983f70fa61d4c087409188f2473a036c0371f5a02047d880411f4e05dc14480711cde001c784806d011e3b4c0678479281e1d0a047c433271101b67d880411f4e01b4039c0dd1f5d01b601b8fad010205dc14480711cde0f240038f0909d600fc87b87d100da0fda038c055088a0354862807080d311c491440419f62001c78480131f5e16cc020887f1cdd01060088ed31f623ebc2d980dd1f6600dc7d680071e1218040348fab00823ea42398073011d) (q (ReplayFast.packedGroup 6 0x114a067c01326fa38940f3833c818f502c20096ea818736ac36f40779d4a3f1c1108fda80e3151cbbe951709f90056b9e947704d5001600280c726120c5c4b580770626030c9ee833d00e2182c0678b3915fe2cdc9a187a10f3620f400a8ad70c521bf200ad3dd26120c4c57f8b371672172c47b88f5062e25ac1c88245007a273459986c5266e0bcc1e584cd040e08243088a0307e20afc00a806d0f320cfc1588f16819f01c4984831712d601dc18980c327ba0cf4067803d139a03945828b412c8a01b45a440e587de18b2067c611261207d4385831712d60c4c3498a030a3a0fbc7808b05060a2d042b38821019e0e6c07e8b1306be3c72038c31326120c5c03b80c312d64f7419e80711e46039428e862c81cb4f7459b93fb15ae00f4036833f0c5901c6984831712d601dc18980c327ba0cf41f2860b2d7a01c434889fd140e283450782c90d46172c9fd89f9139a2824362827681871a9c3498119075e133c8ed9603080e04ac2fc975c80ef4c2418b896b01ca01dc291862c80ef182c98486a7062e0c4c03b8611025501de353861112d601dc19e840916423c8a03bc12b24f6030cba191bd00ed04ae23f83ae81cb039450586110e164c2418b896b0626059408c833d24ae2bfc5958b3708122c843138daf2c7103fe9a293e681cb4c2418b896b09c2042c08c86111406102459090de818f00144fd40c3899e136cb4340058c160012051cf9b1f2e10d47ce409f92de33344b9409d899e138435b809d1646087c019809f014604ec295930281473d4c76684791ea9027e7df8ee11f8902761d481eb1531009e774821f1c75006680b946d22e23552002c61126120c5c1898005020e075c00c873d013a009c029915703e9027600c810700960274271946e813b4c2400c83170e7a075c0838313004f49ec4dd8413004e08144d6402792e2293c0858a2e8033027415f8027020e4c2418b8313003249d493d8cbf016e136c098401983ae4c2418b802723463a0c04e83131376104c00c89710a3a293a00cc70b26120c5c8d18e83007a0c4c10280190e8a0efc09b835512de0bb43d481a126f9006601e80e3233e1d3c00c806d013d02769848317004e468c0eb81070626027474180a3018e030c3a240a3a4f64f7405140c39376030c71240c7a71600648cf40c3826e25bc4b886a31965027698483172346041c18980e512820274a1b93dd082613041164027a612009c1d083ad0d4e0c5c18996bd01860d14343868501fe5a1c94684d281874c24013831729d20c4c8bf83a1075a120c353869305be51141618d39076a1554061947107aa47d409880c50862586c63b84128187041c93d89bb1c4a4df4a14803a80ef13045844027a2fe07cc0eb870b0d4e4c2418b83130d2601dc013919f22064ee2013c69306261c2c98483170d4e075c0f98077069a5af404380250032009c07f812b20025364839934d0cb901de0838077004a006401384db048601d47128413018e3a0c2188e75087e10dc9be947121e501de37c81312206123c06180b712ee25ccbac80770a12107419c41f383ae041c3859309062e0c4cb5e84d9093a09348cf9103091e0efc4b786dd12da4b7c0f9424d820e006403a8e8309b6389412681f3027225ba26dc4db004e006448a449d820e25cc247801900ea3a0c09c824d1431123e8cf8131016e01dc24e874485bf1a1c07f82df091e5a1a26cc34d069249441a341f3ac861e8441e89bb28f24df20ebc3132e6a023e80b81d7042d001698483170626001410b8219004a030c0984005800a07cc04744c3816e04c2047c31326120c5c35383af0986136426e83ad07660e8424184ef057e0b0c15d8657251634e404780250032136c48a8513200204ac2c796c520fe18844e384610add023eb43813109ae133c4c18191011e16fc8e0973f067e3cb2277c2bf03e913761899309062e1a9c1d784c3089a1a9c385831326120c5c26e84db233e440c1df835103e9137696c9686898701dc03a80b7003204c20f9d309062e0c4c23f84c303e511fe184936f086107ce3538313261207cc26e802708fd137698483170626467c881966e83e70c5c260928d0e161a4c0f98131233e440c062843107ba40ec9dc84d38cae18720f9c025004e07cc22683ad074240049ff44c180320074247cd6b026110764c38970800b4c2418b80052eb64c2418b96eb062638fc7898f11088e25dc09d8ee928e2467a002c6a726120c5c18984c1091e3f044bb8005075f107408c40058d4e4c2418b83130d263c2c71f8f131e223c3409d94351dd200141d781b301c640da247d4e92742179c39e8f07000a123c1278ef089831304261c07700ea02ec6ca44c1a51a26b44bb84c108625acc06290d31e1638fc7898f111e1e3c542d58b3d2d7a14cc77244c1804e0c2471f8f130276467c774449d9d0604dc22642f385921a8c3d382f2892f12aca00448f9e22001478691d51e15120e7b7824a8903468c8d4827288ff152ca5e41cd84e601140e6447da5b24b3200fc01f2e8511ee80593e32025118e2aa84fb095511668888a6688af192406486f7051e1972226ce4127de088c1108ef0883b133c816441ba556606a1fbcd431cae11147b840d392da50cc50d40cd819a03640698e2c819b395c0668ed087c7281425f8a0a87b3195c849828f0e650f26164965706b6) (ReplayFast.packedGroup 6 0x144c3409291019a26bc79a8fdf1eba3f847ee8f190b5a129c01f4073818a4e4c09296bd038a060c18f8eeb1eca3da47678f31015e3d8a037c1912502081c9a085a3096e010c6439105000e49ecba1816b099e13f4a64803d00e61034029804705a61874342929100de3f9a039c3d70c39007e021801f105a02dc869801f014e48a4003804300e6579c1e88e87017901ce021801f014e48a40888207105a5a1405d80b70092020c003803d099e1a549f98d53020245ac105851310ba01cc015842d086240ec1ee81f684171a0428883451f49029e0218147063d007e0418207000e010c267934104160c7c940927b014e007c8de804d22d600ac1e88225a9f2184a105d3412452001c021820b274a49ea105d2290372082c0e290d9017b02f4545420bae86130c91c42078086060467c820a838b05940589326830300f40c0870506dd060601e8695030215b4a0c41818d2a1ab42678ad520a206042b2961721aa48920c0c23b000e010c01e84cf03021b5427e84fb1996579c34283d303ed060611d86ad007a4fe40c0945322c253ac0398b6a81f3010c01e80050dfe03e446a93f92f0a071411d818122c2514a0e2c043000a082a0d7c3e104d504de01e88d5000e3c9a07cd045060e52b489e927a81c300f400e94bb19e9029e57d927a80bb0afc4f69312800f00f434a800724be017409b840507fa476c2b280e1038a029c01540e18daa010c0d78007026e03848ed803d057e09cc80380f8838b009409b840503f1017609b8405007a01720e1d13f04e503e618e83c2800f00f431d81af01c2010c18f8137080a0ff48ed803d2696001c0dc932701f204566738d01041503e607c962f046202e40e240f996f63d32003d1db035e070c07c8137007a4d2c0708043063e10141fe81b902ca04541058006822b00f4b178d011fc5001e1c3800681f3070c09b803d26960384021831f080a0ff42b292812f0a1c0438d81b9022a0594038859901f2173c94880068387010c05841af826e038402184cf000a1a9cb2486d524ea112c816417b86b63daa09bd27b026e03844394137a4121b5407080430386592402180e1263a476c93d81af24d2440480b81c31aa60c240bd846f026e26e20bdd26905a605ea0e1c2bf035f00f48ed927b00860384139882d016e434a0bdc31b158a346c598809118e104de05d87da81c304dc6a9927b23b600f40b8934b11b633d415380e1024a45b2070c13724f6476c6a98171007a4d2c46d8cf52c7e109c0bd861904de038444e417b826e425490441718052029a09bc043026e02140448b6b049504de8ed83fd026e159405384cf22a653ba053c5d9014d04de1fe803d0d2a1b7c9a590990caa30e202ec02100b9029e11c80a6820b0afc5f440cda18243ec9509239258a09ba04ed5c503f101460289242812722a473584431ce501760fc93b08087049c01382d900ba010c08a404f81121192021c05d00a20124b97805d004e014402192090daa0bec85a404380ba013c169802700a21a140248113012600f41399215008645fc19081b902ca195c30e90d913722a3a049c03d04e6196cbc2405d804e0b6416b82d50d0a1ad401e8093013a32c485397852b8e0174a92409d813a009c0498685099e12e481c927b080a5dc46a4409d81260e7404e40a78c3e2c5c311409d899e024c25c802705a605c493d8405008e0412049c02705ae0b6401e8093276200ac05383d102e2049c34296ab0c3a02742ea934105a604dc0dc8a8f02ca03320b8c2fb064d04de01382d705b200f404993b10056029cb55809d0626327a066c65704e64e8423540a7804e0b5c01e809327624e7204ec3fd24f5024e01382d703f100b61718a3e804f049c04e809326824dcc2eb85d90b924fdc01e84cf048a49ec94091c724ea06e41f286d5025a04bca75926f25764ec4015802d080a013402382732202186c8b683a509364fe489680272aee4c9c158876103d60da409b81351cd9009e06681af014e05c401381c31c5a392c7238e511caa015c0bd828508ea1dc20e1c21f1eb23b3409c844710e905c61f18a02814f3de47ab8e571dda3b4409c8170813b024c9b985d924f64aec049927b099e1ad401e8695276202740968405237d027618993f70c25024e12686b526e617642eb812d040e0a8404981070b924fdc01e84cf048a1a5405383a527624a548df802d00a2010c024977d242a580c88086d50372407c30b861b04ee42d489e81c3013a4c9c15881eb0ec20ba49ef87a10efa184441e8229044a178c31382df12ee111414d42df80c62a0a158cbab146502760d7809d1cae087c7ab409d899e580c15889ad01390ac602b821f1c5a396c7238b231ca20a1c0bd9450835f3cbc7a08ecb1c923d1479d8f4702f60a140d741c3899e580c13b8dc1037255dc0e18f2f1e823d247248f451e763d0c7a58f4702f60a1422284a9302d070e06682eb038618b46a1844707ed070e7258e5b1caa391c72881c30952433213bc2d303720c840b280031ebe3cfc7278f631d9e087c23c8b30840f00f4267869526924a54103424d825a1ad401e84cf0d2a029c9d891bf009245fa049c03d099e1a547e4926f04764a5407b80931d3a4402103d34906123a74886811483e72e1c77541d7806622520b2d1ad130904ae1d58a3c81cb11345a28b3b162a3fbc57b40e181c2))) (q (ReplayFast.packedGroup 6 0x24142928127112d01f603f80a1004e219c35d869b11c259ec03e860d021101fe050802710ce01e435d869b11c21afc88b804312b6146c4a5407d814201e401388670d7e148428d8043154501e60138867014253fc080402782d601e4050807f03be01f40ab80810f26445c16a802712b5020603f81df02d6055c05082d303a60e441be82b280ff01e4050807f0f3a06f40b580790f3a02843c991170d765674491407f80fe1aea03ec08100fa205c920816b00f202840fd820b026e445c4b0413789c205ac1be820b026d05ae3c6816b030e07640fb8206830f077c0b580a1030e081a0ecc0790f3a0284480956f05c501fe3d9879d00fa01fc332832f05c6242a0b5c07902d6028445280af11b905ae0e983910c760d4c0b5833511c105aeab180a080f322ac03c87b3292607643ce8225120605acaad8043124905ae3d9949300f205ac0f588f2844b1ecc3c6807b00fe46540b5407980f21e3403d807f11ba46544524101814202c4494407983a621c43e4879d00f208ec080906f0bba0d3c03c858d0476077c17182c724de3dcc129410183b2074c05083910201076646581d9040e205c03e808124822314468820b80f216340ab4207840e1e340e9807b00fe22948ca936511dd081e40b87b303a601f4040807f12aa2534920895f0546025c4b4832d126907660ec88dc83f70b4c05041f780f601fc12a41d98fe2076446541d383ee22e40e980a100fa01fc10380b10292445c4e081fa840f074c0508207222e25a2103c1f7117201f403f891b248e534c49a41f78142081c0e988b90142445c112820b03ee248a112c0a103a6445c45c896903ef45640fb420b83d602840e991171172270447f42078162074c494869d0d7602820fdc923248e24da0fbd56311c1074e45c886711ba074c0ab41d9810201ec313848682af055c45541d3829202820dec0a1016224a4aad891a82d7246ca498934826f205c3d9807d010204dc0de949302d506f640b87b3125a524c09b416d91aa0b4a0b5d241125d04de03e8081026d055e3d9952a826f243c9208910814322ac05088a511ca01ec03f860b11ba2384314919503da172ca41878e8143239405080f91156028409b88e50dfe07ec349807d0102234446b88cb248205b440c881d1122420c3dc9493116a49542b78fa31162556c0ef837c826f028492981fb11a2028409b88ab119622440ec810b116205acb3f88b4826f239403e80810d8222ac46588b1113e490440c908327062372050c8e9037a235c09b881b03a6028209bc8e50e1207ec468807d010249044658569026d028645881bd11ae055c45c81fb11ca1edc44681f72a020d3c11d862f00da02820e9c1fb11a2081c40d81d2840f01f404092410086232a0e9c8e50d8222443848157117207ec468869300fa02043db87a30f8e07dc1a782d524aa22bc0368af9115615a41aa88c503be232c1cb88dd29ce42320dec1fb11ca055c03e808100fe169445c88e911a200f429c857503a6207445887c90f7207dc16a823b2496102c1aa81bd214622420fdc8ab040e07ec472869311d222d437f834f041622c492a96210a7e54ea105c2c903f623a447286ff22de35041aa862f28ce227c20a85fd11c21a8c10282f1109617d2103c1fb11ca055c19188e90dfe22ac0b582071196042c448900f1c9a2392103c8ab2ba205aa0fdc1571172081c03c858d118a23740fd88e5010217fc47084850c2222fa103c8ab03f622d40fb88e50f661f0c3da87ab21060d6485188910e0e239472688b1113e556c3508b2f225107ee4728cc311ad07de0ab807d00fe22d419688b883b301f40409241299e54220e9c35b00fa020429c91152dd907160ec96c4837b0c547e641718326336a0b6c10b0a32499a0b5d2712925055e00288e48263066c9414113816229f44e08ac682031adc00f40e18476463c5b586ed0c41033651e979115b502be05e80af2a3502f606680bd02de09140fa40bd819a445c4338839017a18a446f80cd2c32445c43380bd0c520914afb85e0819b033434c86c30c52586488b912110ca40845198a3d14623ab42d393d4819b1a6436186292c32074a05ec4ab015e18a493f94c2815f49fc05780a70c52091405e80cd24da077c15182d2819b09142aa84ab2b921a5404b8353283102f6afc816d147502be04182450a2e1484292810912de02c451c86af0d2a476c26781fb05a5029e4e080b0810749fc51e406f8d2a2764706403f88b228f200fc043007e4674021831b003e001c01f95e707ae57a427c803d0d2a1b7c32a861c803f007c01f8207000e010c26793f3038a354c23180bd00de020c6af8ac1153a4154bb88ac48107354c08982d300e705c40fc406fa0720514742401f807e081c00380431b7a007caf493f300e62a2c76b806f0162189c6354073800e01cc7b2401f803e3b3c01f800700863d8c7b2847500de01ce0398f6108763d9a039cf6500e63d7c2208f6680e70f44af3406f951602c467b403f800e49ec94084cf00864d040378207007e089464391fb07a240e4206805305a601cc8c78c6080e73dac55d403f80860c6c93d92812726001cba184cf0086007c9a0806f00e604c40b591bd1056081c01e803f1c7206f49d480e1122a0f442898e870d022af47f3403f800e49ecba1928102d6081c021803d099e055c023891507a2) (q (ReplayFast.packedGroup 6 0xac609086ad0d3602c404188710f920be4919855b28aa0d54150839514021c5452e412185f21adc1e88c690d5a1b8451e87010c7e48cc99486f506aa184c2b88a410d361aec433887110061f2451f80af01625154150839514ea2d6468385171062083c5fa82b108c2512c21983dd013604848cd43dd892650541f29425014d0f46634860d02121c7425583d10106219c41c880307ba0f841f183ef0d9613b433685e503be07ac16984e914110f8e04188710f920be4356820d14e90f8663486ad147a28e404188710f92219c3d982f90e4a19c4bcd92330ab608ac1aa8329041a2f7a1eec3d105f229ec04183d790e21f24356820c87a302c452a82f918d21834084871d0d5a1a7435c88710f9208340588a7a87970b6c79b412b83be04aa1e1c6530e910f0664993d124fe41f21dec0b1147d005e3798016876b0b4caa18a54875f0cf44b543ada98e16da1d5c2e102550ea64f393412a410e9638286f7128e5bba121c6b910ce1e74a22910f27a631420b4c243004a05a21abc359007a0d5a1b3c36715d10e765ed820515ed0e6e1608e22841f1c049c8820f0cb90e0e8878a6e844f38bc113436fac3a4a9c895401d83da00721b3d36d1799086e2558aa3147a299c085821a83a7025c0e9416d8106219c345884f21de52a2089c36707820932041c1130d76578c08980830d7e445c30691dd02da049c4ed416d8d2a133c9a0921517a2049c184411398d2020e04189c10225020e04181138226010c35f86bb0d36445c0b6852106de18345e380af1add0dbe54580af173905b66b280af1781044e35f86bb0d36445c35b8cd90c1a34fa041c6bf0d761a6c04181131546146c084860d1ac225940578383177a0b04a2a41139d82488435f86bb0d36445c28b852126ae18344ab920b0d6e351c0578bae81071afc35d8697099e010c19f80830a420dbc084408380861aec34b84cf067e020c34d8665147a044c5dd8d61216e0d5474d8b4882271c040578bbd216e0dec1a9816c81071afc35d8697222e044c2678043067e0e6c670808317190e6e290898b06df476c16941138d7e1aec34d91170d6e27cc66b860d02250da69ad856b22f6163ca60433f8d2a0ce68289667212213fa12bc6cf07320e5412b81770dc90cd622e82d524aa0d3c2aa8ec30c4e2a0c11d91a5235e576c61f4027804e479a197c02729f5071e01381c6865b009c86d4317804e439a183c0270e810c16013877885bf009c86e42a7804e4552151c027281109de013874a84ab009c87b424d804e444a114c0270e51058e51a816303d6280a0b1ce37026604241148c13180e269c64e8c0508260ef4604816308ce025c65d865e845304cc114911710ce104c9ef42298266042468189db02165842105d255143907de5ad8c5d2d2a2df2069c0d3015e4c9a0d0ca3d2396299a00ad46b002904de2b1858529e500de1f68916803b18a442d401183ee07d4305893300222d0c0fb801115b218a409b85cb040e4a7458088410f4a443c2ad8b1080230044370800503ee02fc86b96c1014e007437f86a508ae03a463b401d802207dc00296c10dc2029c01b84330dfe116c2188029003a27d4a4d8f81053639b209bc011054207dc37080a70dfe30cc5b08629253a21043c08af1202a2f4c11480631c9a25ba01bc011000a07dc37080a708661bfc352860b0cae07d405f96c121ae115c0748c6f08624a341ee861c802300140fb86e1014e182c0088bf916c207d4499860315e221041548781006e08a2008c20b0b961b84053800503ee24cc09b8629253a20fc42088090f4a068412681330022592c634867105920b3c1748c7d18b62c0493b82930686473c8a5424d834207dc499820b026e18a494e88410f4a07d400283192aba3e1462d82a9160106861269045062a1b8405384330c1607dc499820b026e18a494e88410f4a0b8c1638225221e07d40028c69034209541548c63034509564c88523167d09360fb8933041604dc314929d10821e9488781f5000a3e2c0d082a9141106862ad8c90826f04dc37081f703422b6449981f5014e10cc8228315133a018c0da8e6d078e2ea20d0c6e1014e411418a899d0a4631a45d941378dc207dc56c893303ea082c2e580a70c1629e45b981a10d4604dc10288450be610fc7c042258dfe1a94349841a8417182c619800503ee1b840538cdf176e07b40fa8b4303460aa401bc0371f15081e31481ed2acd07ee38f949683ef1a9446987b10c7e48cc0c9956483e7063c70841d9800a46ca0ded0b5000a0c62008c6c90021029e55a80a702d72a1c3088ab2814f05ac0538aae82d706f4084816b17f22f9c30681d918661abcab188710f9208320b5c1f3196a183465b869b02d6061a0f9c2cb155e282430681eb18ce2ac20ecc0b118fe18346ab8769168106f608486b70c1a156c3ee80b1063606f20e9c1f505a506f663f8d5701222d020c3c6bb10ce1e748878a6482d707ac588415790e2558a09bc205034207ac76241018216150a050c61909250206181860680ff35845a48205190101f60cd8aa280f70c8408c81b902ca07ca03cc5770c620db2013c07d0142009c43381d30d76198488b807b00f225a414988fe80f301f4050802710ce01e435d869b11c21afcb3d80af12c61494093889a80fb0284013886700f21aec34d88e10d7e445c03e89092cf6) (ReplayFast.packedGroup 6 0xc0c03784ef1b9501be03f8303011a04cc05f869302760afc0378b4f06d2108209dc60d00bd023603f81ff017e0a843498127011a26144b5877f0105023615f801280ff02fc02f8677011a0aec16197a71946183432b813b027a53dc217807f019104f605f83a100da07d402f867b0d261a54b9e912307be1814450801b0052103c0498da1169e040c07e835f01622e0c58981e517d504ee02f860d00da02340fa86930d2a372c5a780b116f2146c70640d998c202c45bd40bf817e023485e869306361a540fa8dcb169e2efc08181212d0603f41ad8e02817f42f433a867b0d2602fc147828d2d9902fe04696c1210e02fcc08812703ea1a4c19096d11b9e36fc06c8012826b03ac0dd411b8db21b4c660410993de02bc4cf405f80be03a4084808d0db21a4c34a92230cae184c0fa844f0fb609740a690ff064212642108ac5169e2e1cacb40bd969e369203fc6db0d260494097831d0af5017e03f805f0d2602340fa8dcf2da20c8400980bd01d636fc06cc13b1c1902f633b96c70589017e33b82c300be4a3c651405f8d2601fc04681f505761a5402f8985169e35e46e592fb1b7204d4ab8405f811a042434981f505761084238805f1af2371c6ea8dcb00aa195c30980d925f60e846ed84331b723734143816280bf0234084807f02361a5407e805f017a14dcabe40bd80be023403f801305d6042433a867b0a3e04f40bb830f000604bc1d380bc82ef0234009851f05d60aec08492fb025e37b405ec08d0026147c34c84210722087c0bb836d10be15c40bf828528ae170c3bb80bd0f762b2c41d836482ef087c0198287280a1dec87187e10e561b643498613266210cc83f92f92fe610a470d413d811a108423882bb0d2604f202fc08d00fe004c21084710d260aec084869516f2147c02f813d9af635fc02b92fb0742195c3098d771b0236246c7843301ba1894142802680bf023403f80130d2a2de428f8699084211c415d810900aa383497d83a1025e04f4031805f043e195c6f28dbb1be237ac144816382ee009a09ec08d084223ec57a907f0d7a117c5a0411b8d2607d434a831d1afe372c0018b4f0206004c10f80b1166e49f457a407f8d26184c046811b03ea049cbd382c319460aec08486d90d26468432b807f158a2d3c6e38dd51bb6375c12485ed0b6616ac6e88db91bb210a4975407f8cae1b648d0808d03ea5e9c16181330d2a02c4210813d02c6082c0d3807f03460b8203fcdc71b7216cc03f41a78cee069c3b3420b83ea1a546f58dd500fe068e28b8b7882c707d47108e0d1bae37b46c58e2901b2128c1d08103043e03f40198287062e0d8c709413d99161aec43287a710ce1e7409e9527033e090a09ecc4117ae2bd46228c9b17d5046e0938109011a0a84349869503ea0c6cbd580031c16372c5a781030066087c5df94a302421d749e080fc82130a3410c821500360094181869504ba049c08d41018d1e15d4158406d82c6182c5468853020201b40848a7080db01b45388101800a058a036c1631516082c0d1845d146a280c0808ec3007a189c0368a82820328d41c8816315161c1c0f5810102ce04f472692c7149504f64bb81b90232104c6b88ee68203058c54581a308ba3b0c313820b0e0e33c41268a4b008639346768977139e066c080810b0eaa04f2084ca0302c6077c2718375066a0e4417585eb28d6081400192c706b61c1c1ee8109293a222c0d9c7ab05d904260b186a705d62a2c2e58c830d3e082c08485710a2606ccb0d84c90d0e135c6038c0905da15d43d48a3d10723afc2e182631e7a32621eec54b08623a04bf7865c86eb00f4105433594962a2c2e5869f041604240d181631516077c22e94010c4e4b6464187070722280c3498a3515060cd403688d5234a297c5428a8723820d6416582b18996456a126c1eb258d0876865824c841b1a3442787a92d61082e5018a8b04162d6c0d1845d0075082e0d1845d15160e1450e41a390a6068c51a41f78d9e4bbc2c993bf1116087442391f68347068c52f8a8b0596280c367953f03d64f120d1c1a30aaa058c34987070415068e0fb8a351516280ca3c88410f4a590c52f8163151651e442087a52c460b1c0f382e90aaa55b45258a7106d6068c8a5837506aa04d40ff84f312ed07de5018a8b0aaa1b3c0b1947906ee201441b87a719362fccab68be082c72a2c54780b115162a3c345845d010621a4106816310a607dc42686270562287454183d184b6184a158ca8b0c4e042450e8a8f117a28d45418a710522297c04b88af23825352148c699038d07de5478a8b146a40945014163951e083454581090e1e058c0fb82b105222a42158c55509561a548304291951e0424545820d02c62a245458a8f0d16020c434845d109a189c0fb82bf0e1e010c15883110c260a4498997712eee06b4aa0936a856307dc15f8a8f15161c3c04188652042104ca158a030c2647ac31e85d1180a4f5c60441f7951e0424545820d0292020c433879d03ed058e0a4808310ce1e740b18977062206c498981f795a607da106c08310ce2a2c75b8a3483ab49cc212412185f20ac409086b707a2083418d8a55157e29ec5068769040a329c0488a69144e45c410b81d52495083604188710f920be415886ad041a29ea158c0b10106219c3ce8c69015e04841e882b1141e28a49e7879314d5))))) (q (q (q (ReplayFast.packedGroup 6 0x3c33a8679089e144a01ac00f0d2a054c08c403380661a5400786750cf201b438e80351c32011c8a68512806b1a5438e8e211b862a8c1f78ab680671b6436985c0805f00bc019800f0d2a00d412e80f51ad900d600784511c0a383470586d90db61b4c34a806f1b7e16cc55184eb028a030a019ce0b006a381c0198e0c806b382c0368035086a381201ac00f0db21a540238409081e0f4c9c48494805f382c00786d90da6171c6608e0d0b7a039c25d8b971be600cc703843b005e01b4001860d025100ce0078233089e3814018c44100d900be00780e700be37d470580df0b4a127c21d84c70ffa01bc3cc91a92322372a007c05f0db21b4c3498695001e00d403f8031032600bc93c858b0cba114c14e920d050606a408c8736805f017c369865d001e00c40c9802f0276017c36c867b097603f4379829d224a186406892bf1cfa0bac1c880331afe37d400190671be500ce17f8031806604ec33d8693006202d4046403180be00cc6fb813b1bca09e46c080d7017e00d4219869507220ad43cb872f304e484403580311b9a04cc23e8dac806700cc01a86db00fe017c36986950102046c32e8453241a01940fa84e32fce014c715809909e90196040813b0db203ec04291a100c9021633d802f0db60d1409d8693016a2bca032c13b01f625ac01a843300be1b6c36986930d2a0eec18e8119067a0bac0328d74810300d4017807f0cee19d409d800f00be1b6433d86db0da61a4c04096cd024e0644096808508a64cc420183fb0cba00ac25d91252f82186471581dc810b017c36d86d3077e003c0c88035005e01fc36c86770d2a5cb489285a308da021406597e708a5032e02f86db04e609ac11b923e810b04ec349869503ea10845a780fb130a2d1c6eb40818cf600bc36d834500be1b4c349813d077e0eec0a5831c8067017ca2a402f801e5c8401a814f232e1b6434a815100be1b4c01a865d0c5e021409d80fb00fe10cc0078571005e37e46f38dd104f200cc9e18245010100be02f9455001e06348cb86d30cba2e5c14b84bb010a0c9436c86770cf200bc91f80cb0b8e16044c4809702d100be09d80fb006a10cc0ab86f1005e00cc6c94157827603ec01a843300be37ec6f48dd31b3609e4019824f2785032e02f803528aa003c0c691970da619745cb813b01f6021421986d90d2a013480284110b8e0f148b5852f0196387c0eb8dd2819712941f34085801e0634042807f006a10cc33b86951b0a361c25283cd0c3a13d40658d892fc211c423a84731ae6360c0268411226a5eb20a8c4e322761254bf3414f80fe114a0a1c05f0da6197209ec69301b104ee01a800f0ae2017c36d86d30cba18348c5862f26fe4c1413580810606372a040c6930d2a2d3c090808081fb1bcc14e8170811b0c6c701408186da03f203fc50d001d00d6040803500da01fc21f84471c35020601a806d00fe017c369865d0466385a03fc03500da017c369865d1b1210ec2208d850466360a01acd8b001e143470e806d087a3882007c035001e362a01ac00f00be1b4c32e86750cf20c9403f8e21011a017c349806d2a6e112c6ff8e271c1a3864250831d010200d417f8ded1c2605fc13d8221054d02fe02f8de5044237da03fc00f1c42017c09397a7024a0c9400786750cf202fc0368513294601fc4db81ad1d5502fe02f86d30cba003c33a8679011b110c70c82330a2501fe71384a10266052c0a38dc31b66131c8a78e6280cb017c6d28da904ce369a007c05f00ca003c19280df1af90196032819f1b61019607a869500fe323c032407f828e382a032c05f0db21b6c3498695259a591c7058dd5093209cc190816f169d003e34a800f1b1a04f43fd876b029e067c6ba811900be051c0a18eaa801f04ec223806d00ca16ac09e87f90ff61cbc3ba876b001e04ccbdd8e6300fe02340a3814b1b4502360bc81a480ff1b6436d86d30d2a030c702814325d1003e223806d00be19d434a86790a26067c0078df504ba5ef407a92cd006a02fc6e5400f80be111c369865d0db61a4c190831d01020bac17f83bf011a01fc6d4800f1b4d0236223806d01f602343ae406580be111c369865d0cea1a4c34a86791c0201947078513063a067c04082eb025a36d46f792cd04ce3762032c44700da18340a88e0f0266017c70086d3028e0c446da937f006201946f741518d26383c093831a8277017c34983910276380470783210636052c17f8dc50726385209dc3910da61b642de86930d2a16ac51e8aa3027a1fe43fd872f0ed6053c223806d0c1a04ec2238695154612ac349806b2ec65eec73182e9047e1e946b181571a8d053e6bf96d10296051c6bb8d7502f2364209ec5ab09421a5426384c50866111c22084712f4504ee099851f00f50236018802f006636940468d9281f703ec09d8d790442371a09dc22321a103ee02f8d7d1b92087c6ee40bf84465c5a046c15101f501fe34a814708f901be0a7825c80bf01bc02f8677011a04f405f807f0cf601bc33a813b061e0ecc097812700be1b6436986930d2a10bc215850d00da0afc2e081f520fe27646eb933311da483414d8dec827b02fc03f867b00de19d409d830f0766049c02f86d90da61a4c34a813d08561434a7485c113b2362a09ec06f00be19dc046413b80fe02fc1d081270d2a046412e408d8cae53da037c07f017e) (ReplayFast.packedGroup 6 0x3cb4f4163801e49520b0c00f289d056e007937682af003c8594155801e4bfa0a9c00f07b5054600783b0829f003c1ea4145801e416a0a1c00f0dbd04f600786888277298c0858a30826f26acb1c81028253219c3ce83aa80931a1c5d88049284d046e71888af047608d48278f1e81fb55fc5bc40fb801e1ad417d868881eb159c00840ad815a281a073c0b100bd035e60a8eb7173d034631f941a80bf017c0198a54818f036c114405f80da0ef4063805f0162279c17c80d710ce1e749be934314a9017e06383bd016201b402f8527075226f40838ea080bf03441de92b900bd035e9329502818f02c406380e701ad031e06b80f50162031c1de806d0a424a0408390490f1103d606b806d01ea04dc38e40f581ae02c4073c0c705f2017c073809714d24a8c56140e78ae2017c06b80b1018e0be404b8fcb14d22b8c56140d780da0be405880e701ea2b0c38e80d7002215d435b90bb0c5e02d422a92310c2503d668280c681cf031c68280d1818e15b41de806d24ea02c494495f7020e02c417c93ed1912589c62840c788420ef4058806d018e034416981df01ce14844e28c8081cf02c416981df2bb1035e0588ab681a30be405880c7077a01b4068856d01ae4e1c64440d780da035c06380d101ce21ac00840e78a42499443290210bb5035e03683bd018e03442b680b1270e3202068c0b1156e1c7417c80b115864994437883310ca40841a88a5501a2344400840d1801e159c92f40c7801e1c441a880b105f201b476d86df294215ac0088ac30d322a94b198a98817f2adc05acac321162a92046c6c304190216164835b0f3d01be291806c8043003c0e893e080232abc042870d01a201bc04680210d1a02d461a86c100222f4c3058ab518661b0c1ad86a1017a305c9cd85610dd215a461140bd801e035a05ac08501a201bc0468021016a2d14360801116022ad42cb820d2566059c97a40b580422acc3058ab100222ad43618085011a1b0403780bd06ee249c761931f017e4f2a037c08d010a02f405a80c70d8201bc07386291862337463f8b0b168206541b740e7816a021404680c70d8202f45b08bb516e62e2c0088ab5049a2b62063c021177218a46ac40b5817a02d466e800f017a021431380c7199d02d60078021010a02d46ac8627018e34aa05ac00f010a02d46188627182e031e01e8712816b021405a80c7001e021404686c116822c043138b2d01af1fb438940c7811a02143608aaf049a294205ac9d51569029e1f7806c8043003c05a80d10106219c053802102422ad436180850b4a0edc4678aaf154258645868a23152a15ac5ca81c714c9029e618802127a202f45fc8121156a0214058808302da219443886290c4e40843e48b61182e1c342b580c317ce5a8ca6593d48043021455780b10106219c01082d303be029c9cd8c170c4e49b2053c79d10724f7c17181070cde0dcc6924021810a0084046935b0a050236046897c8043003c55780b10106219c0638eb7010a15a404680d700422e544ce40218042021405e80a681af035c55780b10106219c0638eb7010a108c5c040d7810a031c55780b10106219c3ce96d2819721c43e488670f665a8c8948d992d4d031e04280bd011a244c4b780bf8a06029e0078713161606a4023408d955e28ec05f808d00da029c8ed82d30b122a52053c00f017e02340539619144602142d283b71542566441d8555172a37f205fc16b011b023404285a514762acc1db85270d72219c40180c7017e2a849a7867109e20fbc55740c7810a16940468ab3076e149c35c88670f3a28ec0999341242a041c921934314a102365578085293228ec09980bd0632282471b8aa10a3a0232042ca3b0196039c55780f5141207ac55680d101ae25f40cd8085156a1b0c063911d13560ba453286290f3a03ec51140c7955a034406b897d0336032c5048aaf010a2ad436180bd0372041c05f861100da148c03183431cb2031c54a40fb8f860c32042c085019503d6065808501ae03440658707156a2ab4528897d197206f405f40d7955e032c3838e4d01ad039e2aa8cc70955035e06b879b0f4e032c0088ab501a25ac452840d794a24e0c50440d1817a29da065cab3147602d406584ab154256641fc40cb816a2abc05780431445030e007815a817b28ec05e816101862acc17c8ab50d3223340c340c3862602f205fc10b154102f60028ab3016b02c4557408d83d606d2042c011155d02060f396c280ff0de4129406f9a521e143148ba080d7003c35b82d3003e133c35a833880cb156c019805f81622952012c5d9004a090416d83cb039654ca023c5d9004a006c61c859b06a500ce17580b114f61a7401983d70d7500ce17580b100662b0a01ac7bf04ee015c176403386b60bac019826d05421c34a48403381620d6c34e86bb27ea219c432879d20422adc2ba8aaf04d20ed451f402f81b605e4114400f8286003c36d802f006607d402281f900be43fc0e14033806a067c019802f001e017c36d86931bae2d3c87f8272806b00cc017800f029a003c02f86db0d261a548d1811904e602f2019c02f001e00cc0aa80e700be1b6436d86930902468ca17832109321082019c695024218bc0198571006a0db402390a4806b00cc2b88695024200bc31786d90da600d46d9804706da171c32c4047805e053400740338066)) (q (ReplayFast.packedGroup 6 0x5ac0089261024205c4359813d0992020c432902110ce205c3ce80270bf62b0c1698591025501fe2e8816b02e21acc09e807f0bf61c0c16992e72ee21c34aa08c6480ff17440b586b3027a174421097710e1a045c63240798ba2194410894f680d7009c55b40678ae2019675d8010806f2834013c0b100d602c401b80790106219c06b81df0f3a009c0338c15221e019465440678912020c43380270d16189c20f8284806f01e404188671072035c0ef8121004e09e401b8109184100de0418867006e035c0ef883900f209e4059870d004e0424032806717c50196032834f05aa01fa084c08310ce20e40ef827900ca1e74013910f05c62984163834f00ff22bc93781d700fd02ce0138a7280f3020c433883901ae077c01b8027022609e4539802701ae077c04188671072044c13c8121153e1a6401380d703be020c4338839022609e403288710f9221bc419879d021228dc17189e927be230c54b82cf059a0fd41f484eb115e17fc059835515361c8c1c4839700f209f40cc82de821328dc04188670f3a0422089c08310ce035c0ef8489004e2a8c4da8a9281af009c1694037804e05bc387806506a2020c433879d004e077c01b80d70c4e044c0e182768227020c433879d03be00dc06b8489136a2a8a06bc027182a05248878ca8806f077c013808310ce00dc03680d707e6052451b808310ce1e740138109a21e298206bc83913d217942f485cb0c4e183460e403780ca0d44041886710061e7441c802702de077c0ee81490aaa00dc2f280d70cda536a01bc037221e4c9206bc83913d217a43138c1481a70d3c16a8097047654d2056c56d2dd23482035c04300c9009e03280b10086009a01fce310bfe08ec11a811b20de3a0423086410979009e01f80650d6e0f44255803f00da048401380b10106219c40b88030f3a019435b86132ee2174422a846700221b2c5518aab00d607ac05640cd869e08ec0128cbc807f0a1c01f406b95460b8c33882c70a764d9c0ac926f070500fe8ed8121004e02c404188652042219c3ce8065019a01ac0a482a5057e5044008862f01a64f7c01f81eb2f06284a069c1210106219481090a52f06035a035c121004e02c403280d31392429406b806b06aa0d6445780dd827625ca06bd4b71545034e01380b10106219c03293df03be034c11d871920de026c718834f004a167a069c08310ce1e748888a672e22298a066c065019715ac0d181b51192161a033c08310e21f24894956100cd009e03280271d7a0752013c0b101060194008804301a6183405880830196033400880650086034c2198121147a035c522808310e21f24432902108e21a6403597830aea0d5414488af01ba009c43b907881bb0d741b08bde804f0c1c01380dd10620e6453a40d780ae0164421891e81a7219c401806d0d9628e2066c0cb00ca15ac0d281b50b0d032e0588065119228f41a8808310ca408415f870f054a2354008942b147a0be40418867100630b44178127214902be27a833680d7020c4329021071242b4a68862f04cd019603280b105f201ac31480af084238dc939816c80d7511450a8065029202c404188670f3a443c50c406580d616940578a1500d6032c058808310ce034c36389b5019a01941a9856d039616940578a1b11460a4451640d380ca01ac2d280af1431032e03585a5015e019450c806b0b4a02bc0908a2d00d616940578a150162020c433879d00d6169405782cb221e5e7c0658a1a80d701ac069806506a60692069c0b10106219c3ce883910d20b4c0ef8489019a189c2f185e90cde0fcc17180d325e656dc5af40d38c4e1a2c14640cd81620b4c0ef84890106219c3ce883900ca03342f1929d0cde0b8c5ae8c1d2b6e1acc9cd906325e503363148b7f240d01ae03280b10252020a032c1d3050e02bc032806b0d9e0332035c4ab0abe155c00885f702be287a032c28703a602c405782970262019400886270106219c04b82d30506035c35a906280cb034c04188710f9221bc419875705d60c8c032811325060424290806d23b601aa089cb910226268a098c1d304d1044e292925d270a58d40cd813101be09ec1d6813f02fe15cc08942978162020c433868b0cce213c93683e503be1b14008907b05a5074e03280b1050e538c0e980b1050e05b41e08629144225b4acc8a1482bf11a48ed84d123c2057a146c3e5203a51f4008416d878205b2143c12701610a16979884e850702bc1348d07143e145c058808310e21f24437883310ce200c2708121143628b4059809700221b2c845942516e241e213cc6272a2109de0908011010621a4345901d02da348cad68559204a2caa0a1c03d028509b65618591156d09a60578a2481cf18340734267920e0042131c2b7148509764eb8a44849f2654552424987d601b20d0c1a12f6228f2121d3dd003d0906661801084471564ae140a38146088c7ca84371f31088e21d84411f25087e116845300d908668c285c6835f07b415e400f801e06ba10ac00f20750836007905c8417003c5ba41dd801e497a0ebc00f217d072e0079418838f003c23b41c3801e469a0dec00f26c506d60078b94835b003c26f41a9801e3a720d3c00f0b99069600787128347003c3f7419f801e5a920c8c00f2e9d06360079758830f003c8e84177801e34f20b8c00f2c7905ae007937082d3) (q (ReplayFast.packedGroup 6 0x28f4090855f2491022e13c80932706022a049c2790c4e00ac13385cb0bc620f4634811300d6157ca46408ba21e02c201fcc6902e100aea2a860d0c8a1c046a092212652182ca8a8279005631a40c890b700221b1403682a106aa07ec8b6907f0346096c82b83ed015d00ae85b802b051e07ec01f82c1007a4d2c06080c8807f42dc015828f0d56525c01f977706660634282899a807f42dc322803f128e177a01fc60d0c16072c85b802b051e01b43559497058a5b0407481f504b65dc4bbb81cf2992024c282820b06760632015c6450e2d005e050823b002e012c0c0802b003e012c0c0977704ce025c8ed820f00ba077c13c85cb02fe5002015c0a104760d3c02580b911aa476c2b6906f00ba039401f80e1004a00ac0e0838d0d0e0272015c34f004a022404d848b005602b407b808a81cb0b0495740b98142010c11d977704ce012c18d9171000609cc13c86270292035c027824d02d5028602580a104f2039403980c5002e012c11d977704ce02e41a7826b054252fc05084ab06aa02bc13c84ab052a008205cc0a1009602e4072c37b0229038e25f806c8173028411d8017018a09e403980b8818b1b0c02f40b984f25ddc13385cb03be125a057d0350291028611d834f00964d2c050839b06fa0acc1bc80af046902861a7934b0476012c050868505aa0e8c30f84b52d0a0a748ff40a1869e025c7b98253069101761a7839b06fa00fc15940178476005c02e834f036a09ac05092d9232502861a7826480bb005c38680c30476342a00bc01700ba064c2df4099869e075c38680c308de138c0c5405d80ba1c34140809880bb0d3c1bf80c5269645b200bc04b030a005c02e80a12d061c040de80b9021e16ec8c640c58d5a5bca05cc04b026902860c28017057201741bd804b026a0266025834f03ae1c340618c3f25b2062a02ec017030a012c89692cb1386012c0c28135002f005c025818500ba515471c838a80bb005c0c2804b0376038c6154017809601743868185256a1c3400b865c80bb1c3408e81628097012c309863d2979012e02e80990096060cb37404b8096017411b8099018a44cc8ff4099a2661c82039c6270275012e02e835103ba44cc15f826f04d62274025848d25b2367202ec30b0132028415f835104de025402e810504d6077489981d1197a138c03992d9218217640d385411b39028605c80b7061608ec050838f1879028615f835103ba44cc387860d260a197430b823901320284072917f25ba21cc15f835103ba44cc387860d013208e432e8617260a0284072917f22ae014c96e861901da21ac0cc8d9f027503b6003856e81cb0d440718095249e0efc18082f7027a06b426a856e814308ec15f870f0cba0d440ee82792266075c2b483710356066408c80a124520732050c0ed04c21134072804f07e6009a04cc2bf0e1e197495880990142100c8ab400d801a098a0d0c00d034109e60068ac084ef003461d4273801a0e7203dc00d00f509b6006898481cb00340724165801a0592134c00d184d099e0068ac484b700345a74213801a259a108c00d28c5083e0068d5e83ab003462c41d3801a31320e1c00d0ce5068e0068212833300345c34191801a34ba0bfc00d2bfd05c600695d682df0034473416d801a325a0b5c00d18e1057e0068ba482a3003460f4149801a334a09fc00d142104ee0068a9c8263003455d412b801a28aa094c00d180104860068bee823700345ed4117801a31e2089c00d169904260068b52820f00345e440e7801a321206bc00d1a6d02fe0068c8c816b00345c240b1801a314a055c00d188d020e0068b7680ff003453f4079801a29b2035c00d1629017e0068ac8809f00345984049801a2b8201bc00d148500ce0068a58804f003459d402195520036013804f00d6017c0038a5500660484561800d007a4d2c01b8abf00420122035c04f00d6009c041804310ce1e7403c82d303be0ba4093937c80f3013c0218027024e4df404188671006010c090803d004e07540d2801113de23ac552406b804e28fa027c027147e00dc0fa804f00d6079403c80270d6e04649be82e91dea1e9418e8871010501e601b806b03ca009c4e2812714a901ae0138a26809f07d416991db0d6e00343094049804e2954bc68a68801b039c03f800d00f20b5c16a802d84b65ddc31e870d2d8a1972006c07f001a1744947863d0092083c04188670f3a01e416a807f0c7a02ac008804900d60b6416b9771009e1154163868710ca4084013802d057e02c41728c4517fa2fac2ba93d48163009c08384b9016900b603f807905b20b5cbb8804f0092026c31e82c70106219c3ce865d0dae00b4139404980fe18f4055801100f20b6416b9771009e1154a2397770ba24a3c16a82c70d0e020c432902110ce1e74359803707560644b62965d016250ac36a80488163009c5e29623188901260138049080e02fa024c0270932012405f407f80f20b1c04188670f3a0b4c016c02703be00b203cc0790ba205ac00892610d6604f42648083024221948108867102e009c136407980fe096c03f85d124c205ac359813d099202c403580b30ba21acc09e850900f102ce2b5863d0e1a19742e38151210d02c62e880110242020c0138b1f158501fe2e8816b24c21acc09e84c900fe02c409080110106174413b8b6f163e34d2058c07f0ba2) (ReplayFast.packedGroup 6 0x1b14020c03f0256010409f4025803a00cc0018037059204ac03f805f06b63a6c09f401d806e0074348803f04f2096c17487a1210620f49e4801f812209e200ec007024e0662006c2c90d4207a2003c051003a012c028800704da009400e8043063e06e400f81650249001e028801d007a003400384cf00e2007c12193f107fe04449a592cf03510096211801d83ea00360288279000e133c001803f011a00341f2809d2c060072006c003011a02fc0288279007e003407190570bd21b0c3358841250e02aa006c051001a01c413c808d017e133c2b693f107fe4cc484c80250b0e011c258862f0c7a07fc0ab82670d2e172c8fb929b0bc90096028827900060094048812c811b01440068071003e00f49d8824327e204d4281400d801a01c60388051000e184c02597e527ee18f40e2941080e357dc046400d80a2010c18f80b900e206e40b28f3f00a20032092c00700a2084c0378f6680e3010c00193410ad2485409284230e1a4adc7e993bb281a0c248be82f500e212540bb96851faa18641a540b980a2010c18f800301b20e1c2c38137037202e209bc1a5024900360068278817305947ae408d80a2052400180e304f2001c01f808d013a0072046c03f0e1e000c13c808d0d8a074c05c815a826b4ec411c88db04e2122c311412d80a2074c01f808d04f1049600389f681c701440a481a2817f014412d40078c1a014400182670086476c00381a304f2096c01f80e3017e1b0c09a902f026d038e12d82790b96476c0d18003118e02aa046c25b20ad0146308812d00a249d405c927b2682182c0018125011a46ac072961a811b04b419380510c16000c02186a7024a001409e92750daa1974b4182a10172133c9ee927b2e865d440a58b2907ca4d04b6081510a262d9c04680e3029e2b0c52a91c314f50236001825d02c2023452a8ab702f629ea046c1eb0119058651e8a3302f628ba0a8c00307ca15c4a648151029e097404681eb14664f04517408d93fa0234500414f829e038a0a8cac314aa4f0453d40e3947a28dc5198a2f148a038c1ad8f90829f27a43be814f1402292480a8a7c829f27a43e1839516d626ba09ec051025a04940019275017249ec9a0823302a2586a028c051025b010c35381d9028e21f2028c00500860c6419340438d6a010c26780510daa15542b480b90ada1b140b080051c9a42d419f81b9025a000c30883c702ce04f40a78a3d05c22e8c42d413d97122efc09e416792de1d644cc885a829f1a34362806f03363d2472c878b00c615d456e935c827b1b1435a94010b9205a409e412d80a21b540b08e4d0d6a18441e3860b025a000c2678043067e42d400280b90ad21b740b4814f025e0c0c17f9751068a059c9ff96c101ca144a0b4c68501f5053e0a789f082cf06e4993874514190586028856d0086068c13c8037025607b405c86c50aaa26ac817813480a349d4904812700a1057e4ef879a82ab195c44e4109821606ba05fc0bf06ee04220a8c4bb01c904ee06080c919b5022e2e5808b0709028e002942100425084002813f03321c440d88151055e00cc051812b006e5874841917d027618ac34791a1203a02ba0a8d421000a04fc3888199036245f4051812b007e00dc09d807903ca32aa0a4c04b003d04d634683b881af09e40f58036811b27ec6398a050c4e023200ec15102be035c361801c82533dfc0828e8281c303d406f80e080db11240364121882e01b208fc41900d9047621a806c823710ec0364115887201b2087c43d00d9041621f806c80c3018403640f9888a01b2031c06300d903de28e806c81df10dc03640ed888e01b2074c51500d9039629785a28023153c00840e18aa2004206fc4670021034623680108193165400840c18b32004205cc565002102be2b18010815b135c00840a3800a012a049c0df0125028634690e4812f052c1cf409389460cba045c6cf2bb900fe045803f012e05bc04986b1099e4d042aa85d102d203bc0aa9776812f024c358808b007e4fcc2679215268208442fb9311243a11b42e8816902c2047a049c08b0126099c01f82790b9604ac71b8037040e00ca049c08b084600fa045c1c3007e49cc0ea403f82e205fc04b827902e212ac0bf86cf00f204fc01b81eb189e3542015cbf5183a2f3c4028b5c800718fc0459445000618440158093007e02841d182248143000c308806d011607d4051806d0e022fb463b40038fbe00ac04982f922e2000a04ec3ed00d9026e88780788127022c1c086af005618fc994855b138248cc06881db06a6064c25981cb01921554a64853d0022515407480930c22339410f40938d8a099c13c825b0b965004048c6290255022e994822e809f29545068205157d000e18d8002807f00fc35281d9007e18440368091181e1a940158701262e013c0f989bf0116092c0a6814b045a067c207804d21e21972048cce7007e1a9407c8167038d022e10a96b2809f303c1ec803f80561c0401f973522e2171201fc03f00960c6c015800384ee000a01fc6ad265218fc01f80d12466064ca2a828f25960f0c1d2403f8056099c01f8151009e05ac04580910636012c0af961d0f4220f4a3c8278811700ac3ee403f8056099c13c95150c4e022c12d804b007e04fc0f5811b024204a43639480811709e4313802b04ce583413c86270056099c2e58c690116)))) (q (q (ReplayFast.packedGroup 6 0x511484285cb06b604940798394824b310c3e240f386b60b243508691054250f44ff81252a022e6467d8889041205e43ce87b31d7e14c410080f326850496150862f019f02cc32e403b824a00ec12281190066033c50380f703ea511478040cf848a07d40198125019e00ec08c82a900c6511477994e91c790496019897b12d625bc01d81e505d21e8441e8981014e4d7a067c083014600ec03c80cf095602640f282e90f461d5c019806300ca0504a5880a701c5033e04c803b00f2079401982e90f46202405180f711d6011a01dc12b006e26ec01d83af055209149be80cf28f221043e487811ab500ee1d78003214a4df4361836b229600ec2e5897b06ba504c14985612845047600380a2808b01d4a9480308053461c022802903f10026004812480eb047403a80ed02363a3a08ece911ff204147ff407b80ce21ec03d40759d26043c7fd4029803600a403a80bb829a008200bc0f5002d00c60188ffb1ffe04747fb403180623fe40778ff4806300c408d8ff28053001c01480bb006e10c4a5a821e804f009c10d41359f3a04147cc4131800e2d2a096c0d7014e037a013c0f7154500160028026825700140ce405d800a0172093c005043104960028880822f0014ba04113800a0d9a088c0052171041e00296828203001457940fd800a08c2078c0051631039e0028c8681cb001417a40e3800a4c9a070c005135d037e0028b7a81b300145df40d7800a312a004c6c10011034e00296c081a3001496440cb800a498a062c00528810306002920e817f001448640b9862a002205bc709001102d6353800881671c1c00440b1800a2922057c00514f902ae0028b1c8147001453a409d800a24fa04dc005127902660028a00812f001453d4095800a0e1a048c00519c1023600289ca810700144ba407f800a2ba203ec00517f901ee0028c0280ef001462f4073800a2c6a037c00516b101b60028b8e80d700145684023800a33a200cc00517bd00560028c948023006400880731ffd0046002806f0032169425586e100420d5417f818f28825a14b418299012e28e400896bd029a005403689fb004616b4035406d80ee27ea00ac00900425af40a685710a1a087c1f2806d0029004600280210dc20bfcb428097070e0c8ca20829d053209d4643818f258a5a0c1aa807b002215c403e82c7210a28ba03ec0051d2e4a42008c0ad00221b747c7834880f71694370857501ca3ce47bd8f2b1f8e3f440ba80f10392057203cc005146501c6002807080e728e401980e880df5f3c037407186320082037c021028e25ba036c61101d101ae7ab8e5704423d6a00cc019147900ae07b80a700d900660048611147200240108019062a25bc07b89fb00c628fc053806d0fc6200ca128046803300243058a41000a28cc51c801900de1b0c05e802b00d6158457a406b801228e400c806f017a00ac384820500124dfc308806a8057002400287ed0e121b845768205183600ac9bf8fb7070e5a14643823b01320554310406f800a1b0c5e68bd90d3e2f5c2b08bcf22f62c2c2b88195211d0066517800900ce0d6c305800517fe0d9c0198ae900322d645fe81f5177e51d487c81051f390066002800900421c241b380331472030c00c8bf500d709242048fbc80cf001457e968e80cb03dc0378aa280bf00140dc4051821e3e6a025c56b037e12449c4928d043d012600482d50e12030c457816324de0cc41bc92d92f01011e12080088087001406992d900b90106002835514ea53144578afe807f001c07e40378c160022002c005001100ce3088008805b00b40198e8f01f23fea019c0ef022a3a4a016cff71d1a04147f9402794ea01f44bd4021a642002200ec627003900260038008803b027468f40158b6a198c94c4009806e04fc00a804b00120794095400980420054025801d095600245cd8078804304fc06b8021006e002413c801501460ba43d0883d2a7e099c306803f014e0b9a00fc2cf0609005e06f8494802b01fc00a80370256000c02f801d00650056001801703a600dc01f800900f20d5c02f4009801201cc13c40098006017c00a80370596002419182790d9e007c01382672eee5dc4115845501be068419485750f6e1ee440d888f2a3a14d200fc015003e012c1ac807e804f1a7c01b801f0096002400a832304f218a4013802d21362224447879d0f661f2404d91cd00fe0e54b5181e303d646d2016c1590ae203842ba8130804f1a7c00a80370596002419587b9111e04c412f80672135002600a83230012032c309802d047a02ca00ac2790c52005400e80b4802b005c03c40098006017c023803d034a0104001804b002e0e1c06c860d04ce002400a802701ea01940609331009203248b68643046e0a7a013c279004e05b403580b1049a00da013c267004e0b2c01b402784f2172c013804301ce040408b402782260404013404981be019492c813a808f000c02082790c1a099c00485cb0c52007405a810704d2020c024804385a21b34102915f10b21ea42b8853100c90106020804b003d010613c8629025600f40d2812700f500ce03c864b027d009605781b4802f005c1a7823b068e062482186411cf613d48b68c2b0476355416e834f068e463c05b80952ea20344b17401d804a068c01b8003003a00cc0628040804b00dc00e80250066007c1a681dd01ea) (q (ReplayFast.packedGroup 6 0x30e47478217003100460ef80b3020619740129223012a0404018400d8066002c0ef800901660004370862f001a040c32e9223004a1b8404a803101be07ac033400d8016077c00480010bd61b84317800d00ee040c61c8025042e02545b6802e801b002c0ef800900021b840f581030bd618bc61c8025042e025403d802e8017002c019800900521b8446c81f50bd651ac3178c39001e4aec04a802d1d2a001c096400b801201c401980b5017617ac73680151cd2085c09e80ef0036399c0038186801317ac31780b90012002c019803d03ea00440068013004204ec00a402183ea03b409a400d8c5e17ac0048033001600440fa80b901ee0034010813901f2041477d81311f250086004800b006603dc006862f0bd600440fa803d0166005463a865c801b003401f8068801b001c127400b8066002405c85eb0c5e002c00981f5001a3e6c008cce505aa009a006c5ed02763e02005c0090c5e00f40fa800b0022018c736800d16ae07940f38bea801b18bc01e80630bd60b54013800c802318bc01e80090bd6004416a802700420032013c0b3016a054c32e80d308610086030862f007a008409280748043015400481f5000218c431980211f3603641ae82550eea501409d8fc2804318bc087813b08f5004600580090d862b3c5738b130116042c0038b0e801700240fa862f007a17ac370832319ca002c1ac80d91f3639b408a8063023a01ac03f81090155002e2f58ce50c5e00f4059807501a21972004c0b9016617ac3178033002200f401083230016001c946865d0c3a1a0c34285d7028a5acc092812f0012030403282471ffa018c04c83591ed63ffc0548026801718bc3188021007a0044019804100c6002c006ce9f0bda04ec73c400b81ee047403182450016001c51c400b801607ac00640418c5e0004010803d002200cc122813b00a603dc02080590bda0f3c0348ccd027204947474069800e2bba02cc0b900b204e407c81051e1a04c47dd4059824a39c2020c6e1000e0102029c62f0276014c2f6803d006639e4087847a80a70084191862f0c6618c4000803d002200cc12285eb0dc23a7c02a806100b23f0c02981111ff61b8c1ac900d00fe162c06482cb000e01cc45d80f080b304ac63a8ffb1fae0d841144053807a091405983cf1f9e021c10f865d00a645b47cd8173043a501201ec033017202cca74865c804300840378a6880430164019862f249a187c00880b901661b84003803d02860084097808900d21554065850700fa2b9c5f2806301ee091a02cc62f002200cc05c80b30bd6016431093050476001c01e814300d21554092808900fa2b9c5f2806301ee39e412385ed0a1a3a7a044c0a714c501f603e80f7245e201c41e894513fd01f62e58b0f01ba1d8202ccc390c360162008c0b9002225cc037c125115d004605c8c390022187c310805980661a14341820d011202d401e8513197a04bc259916c802308ac4b7832312d600441ac9699013e5f2c003937c80230044046402f9d1e00662f68e70802b39742f68e688023172c0f5910f0f4220f400a85e4801741a4b4c95fd044e0ab40cb827e800300cc00580010c5e01f405f82eb0d3e17ac370807f022600440378c39001e085c04a80670032457c3d68fb910924af408d8fb680230bac2f5824528ea43e40f381f5022a04140038f811f2e52d410b400b80660004005835b002207f410281b30f89004600386c315ea2bbc31480a70ac2347c57680bd0955002e00086310c6618bc005869f15ea08141ad82eb0bd61b840388133123a2d9448c8c39001e085c04a8beb1f7221e440a82d121420ab442c81e90b5a0cb2005c0010c6218cc317800b0b960d6c175869f0dc2004401782f105a223c4573800f1595004602b80108017172c1ad869f040a002c008c0591125002e102835b05da081405a835b00021a7c3d687270f56212444787c5257a52741ca8397082a15c40bc80070a2602b4050825f01260042000c6310c661a7c000800b01360d6c0638057040a03ea04dc001013617b41798837002a02764a280988137172c164869f132e081404c40918d9e139c27280ff05c901b6256955a802b001c01980a70145002eac480018c5e000400580b3048a0b2406c80ab05c608143d0911b267a5ab2006c0071549002e00086330c62002c17585eb009d002e1ad82c91d361a4417586c320ee003442c87a90f5605e43ce87c52ab60e541558251109e16a403888f902660cb2000c2c90c6218cc317800100160d6cb4987ab0f8a0e5415080ce8017026c17582050bd61b8404e806d1872085c007801501be457c3d4879d0f66002a007d043249a0d3c11d802501ce1a0c342867d04b2003a005c06d05d601c416486e12ab6077c0f08025012a0054bbd80df00da421400581370176414c7a880d51ce10096a1e9043249a08ec0838685235d002e2be857902fa024443080250029000605582c90c661a7c1ad813f0002002c052973b258e1eac0f887c50ede5dd41ca413f86b618c4319869f01f75ac4017c7270f56223c3e2909b072e00bc1ca40c78b960b241ad869f001a0bbc42c81790f521eb43d5879d10921f149c185f3072a0164063405380a652aa010c0fb004104f6a36802082770c0c01041378296008205cc0b9004104ae17e8020824b0bfc01040f386b60b240f681e303be) (ReplayFast.packedGroup 5 0x1c0068a06800b001c0068a07000e0034051800f00021a7c00481eb002653b400580b3000e293c53180b912f6058c06180f5154600143ca803300c9002e003800d0146003c00989a50015003e006800e8023001c2558038801f000c008400d80120064001800f0172537c00380010d3e1b0c00780b900120064085801503d6020c00694ed0ac203744bc80330085003e00180090032042c086801503d6005c4598a5b01621b0c34f800129da15845238a4d003618a450b800f0cae033200dc007149a02c40f5953f00722104255855d0f921e4405b80c3142e0aa412b40198012005401985cb014e1d8200ac009003225ac085801d00361b3c01980a727ce20fc40480150ce213c200ec03301ed006e004801912d6000c50980170066042c000869f0b96029c07b922f100e200441e8849204217942f785f103de0484ac8801f0dcd006600b80b913f9005e0198009014e005c0008019003620e44f480f30139006e00080191112540404c4019868221148744017814e172c0018a1303d601b200ac0a709e20244ac8400993f6002451f4013800208141ad95011732222c3378eb8801300240018a448013001c019803700f2002405c896f00c6004c00b8b5f18520054a3c4017802600cc00480b912de018c03c80a7142a4d7c00ad4730101004e01b8a41001201e4009835506b222bc5184013800e00cc34f85cb000201e4977888b108e17bc08f85f10406015c44787c90fca004c00480b912de018c361801d02460e5c156819b032e0a8c0158a388027000434f807900260d640fb4013816615540b18a308013002403c8037145e5404445884721d22902008c00715550036003803b1c49002e003803b1441002601b8001157e00045078001015e00240008a4106b600049c181eb07921e6c04291c3095e1e9c0bc827d01b600d431a4009800200dc52b40018066001c000800913fa002c006805b0022254c10f40118c5e17ac004800100160034047805b0dc204a410f80130812040c00880150582037c04a804480230004004800b001a004400ac05b043e254c02e8103002704d40768050802318bca2380090016003402d86e1012a087c03a83e5081e254c03380d7009a07ac4a28017026a20fc2ac84cb01da4d52006c5eb006618bc00080090dc24a34059861d0c42197434285d70516009c06280fd2d6601c409b85bf01c23dac529400b806618bc2f580010012002c0038071149e4a3405986e10c3a188432e85d705165acc09b80bb018a091c2df80e914a5002e00581df00120004370862f001a0094081400d8c5e1b840008009001600cc0068011012a17ac31781030202))) (q (ReplayFast.packedGroup 3 0x1c0008037154e029c004856b1616012c4a980470ab2002c4dd80e5024e00ec11f80eb1d522b7a005c137161500160008037015d00060008005012d000600580b9001200142f5804f14aa0b2400080031585000600097008017001c005800d000a4df408c805f156e2a9407185191ddd002e003807100060024005800526fa2b0c000804914d20d640af9110801b00144c0400b800a28340028a27000a002c15480968017001c01d80b9000a00240058ca500ed002e0038009000a00ec05c800b00020794b2a8a548017000c0118caf19110016003800d001e002400581eb000a1b0c54986271d86004411180468017) (q (ReplayFast.packedGroup 2 0x340038003017200dc000800f0011001e003800d001600240008037154e47c44368a9b137606da006c0010019002e000800b001b00dc55f400b800a00dc00580030002002400680b9001f003c563824d14ad003e0008a0e801b001c2558001154e029c00489bb0232017c08b823f1dde03dc4b5400b8166) (ReplayFast.packedGroup 0 0x33000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36252 : (runProg 6 (evenMask 217) (s36252,get4 s36252 0) p36252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R Z7788 u104 104),(R u1 Z3 1)⟩,⟨Z922,(R (R (R Z4908 u14 14) u78 78) u84 84),Z922,Z922⟩,⟨Z1749,(R Z5350 u90 90),Z1749,Z1749⟩,⟨(R u116 Z2647 116),Z6522,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4990 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1940,(R Z5488 u114 114),Z1940,Z1940⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4191 u90 90),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1374,(R Z5094 u84 84),Z1374,Z1374⟩,⟨Z2187,Z5670,Z2187,Z2187⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7091 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1597,Z5227,Z1597,Z1597⟩,⟨(R Z2426 u43 43),Z5994,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3515,(R Z7497 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R (R Z4927 u14 14) u78 78),Z976,Z976⟩,⟨(R Z1790 u43 43),(R Z5372 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6674 u104 104) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1182,(R (R Z5013 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R Z5526 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z6869 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4308 u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5127 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2259,Z5710,Z2259,Z2259⟩,⟨Z3328,(R Z7147 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z780 u14 14),(R Z4778 u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1637,Z5260,Z1637,Z1637⟩,⟨(R u107 Z2446 107),Z6098,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3568,(R Z7578 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1829,(R (R Z5403 u90 90) u114 114),Z1829,Z1829⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6737,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4076 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5045 u14 14) u78 78) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,Z5580,Z2052,Z2052⟩,⟨(R Z3120 u108 108),(R Z6896 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z572 u28 28),Z4472,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1490,(R (R Z5166 u84 84) u114 114),Z1490,Z1490⟩,⟨Z2326,Z5769,Z2326,Z2326⟩,⟨Z3382,Z7402,Z3382,Z3382⟩⟩,⟨⟨Z811,Z4813,Z811,Z811⟩,⟨Z1657,Z5297,Z1657,Z1657⟩,⟨(R Z2503 u108 108),(R Z6330 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3614,(R Z7613 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3840,Z159,Z159⟩,⟨Z1108,(R (R Z4968 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u117 Z1900 117),Z5441,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4103 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,(R Z5071 u84 84),Z1296,Z1296⟩,⟨Z2136,(R Z5632 u114 114),Z2136,Z2136⟩,⟨Z3211,(R Z7023 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z625,Z4647,Z625,Z625⟩,⟨Z1569,(R Z5200 u90 90),Z1569,Z1569⟩,⟨(R u62 Z2365 62),(R Z5838 u114 114),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R Z7446 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z866,(R Z4853 u114 114),Z866,Z866⟩,⟨(R u65 Z1704 65),(R Z5328 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u52 52),(R Z6410 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,(R Z7738 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R (R Z7808 u104 104) u108 108),(R u1 Z9 1)⟩,⟨Z935,(R (R (R Z4913 u14 14) u78 78) u84 84),Z935,Z935⟩,⟨(R Z1759 u114 114),(R Z5355 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2665,(R Z6546 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1955,(R Z5498 u114 114),Z1955,Z1955⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6843 u28 28) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z450,Z4251,Z450,Z450⟩,⟨(R u75 Z1381 75),(R Z5102 u84 84),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5685,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4751 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1602,Z5236,Z1602,Z1602⟩,⟨Z2430,(R Z6010 u104 104),Z2430,Z2430⟩,⟨Z3522,(R Z7517 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4932 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u107 Z1796 107),(R Z5377 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2790 62),(R Z6698 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4057 u14 14) u78 78) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R (R Z5019 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u7 Z1993 7),Z5532,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z6880 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4347 u114 114),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1469 u30 30),(R Z5133 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2264 u43 43),(R Z5726 u114 114),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3341,(R (R Z7163 u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z791,(R Z4788 u90 90),Z791,Z791⟩,⟨Z1641,Z5269,Z1641,Z1641⟩,⟨Z2458,Z6126,Z2458,Z2458⟩,⟨Z3574,(R Z7589 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z4953 u14 14) u78 78),Z1079,Z1079⟩,⟨(R Z1844 u52 52),Z5420,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 Z2859 120),Z6779,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4081 u14 14) u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5056 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z5592 u114 114),Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z6926,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u75 Z577 75),Z4508,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1498 u125 125),(R (R Z5172 u84 84) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,(R Z5777 u114 114),Z2336,Z2336⟩,⟨Z3388,(R Z7407 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),Z4828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5312,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6358,Z2507,Z2507⟩,⟨Z3619,(R Z7633 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z1116,(R (R (R Z4973 u14 14) u78 78) u114 114),Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R Z5448 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2943 57),Z6799,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4119 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5075 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2149,(R Z5642 u114 114),Z2149,Z2149⟩,⟨(R Z3234 u64 64),Z7069,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4691 u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1580,(R Z5206 u90 90),Z1580,Z1580⟩,⟨(R u126 Z2386 126),Z5846,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z7450 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z878,Z4863,Z878,Z878⟩,⟨Z1720,(R Z5333 u90 90),Z1720,Z1720⟩,⟨(R Z2586 u52 52),Z6426,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3663,(R (R Z7744 u28 28) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7839 u108 108),(R u1 Z16 1)⟩,⟨Z961,(R (R (R Z4919 u14 14) u78 78) u84 84),Z961,Z961⟩,⟨(R Z1763 u114 114),(R Z5361 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6566 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z270,(R (R Z3975 u14 14) u78 78),Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z5001 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5513,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6851 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z470,(R Z4283 u90 90),Z470,Z470⟩,⟨Z1426,(R Z5107 u84 84),Z1426,Z1426⟩,⟨(R u107 (R u75 Z2235 75) 107),Z5691,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u126 Z3306 126),(R Z7102 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4760 u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1606,Z5246,Z1606,Z1606⟩,⟨Z2435,Z6030,Z2435,Z2435⟩,⟨Z3534,(R Z7534 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1047 u53 53),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1814 u67 67),(R (R Z5391 u90 90) u114 114),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2842,Z6719,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4063 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1204 u56 56),(R (R Z5031 u14 14) u78 78),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u71 Z2016 71),Z5550,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6888,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4393,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1474,(R Z5146 u84 84),Z1474,Z1474⟩,⟨Z2308,(R Z5738 u114 114),Z2308,Z2308⟩,⟨Z3355,(R Z7297 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z803,(R (R Z4793 u90 90) u114 114),Z803,Z803⟩,⟨Z1646,Z5275,Z1646,Z1646⟩,⟨Z2467,(R Z6150 u104 104),Z2467,Z2467⟩,⟨Z3589,(R (R Z7593 u28 28) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R (R Z4958 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u116 Z1860 116),(R Z5425 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u117 Z2864 117),Z6784,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4091 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5060 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5603,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6941 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z584,Z4548,Z584,Z584⟩,⟨(R u126 Z1541 126),(R (R Z5182 u84 84) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),Z5818,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,Z7414,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z847 65),Z4839,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5317 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,(R Z7679 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3864,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1127 u118 118),(R (R Z4979 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6809,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4128 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5080 u84 84) u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2160,Z5656,Z2160,Z2160⟩,⟨Z3255,Z7082,Z3255,Z3255⟩⟩,⟨⟨Z651,(R (R Z4736 u14 14) u78 78),Z651,Z651⟩,⟨Z1586,Z5211,Z1586,Z1586⟩,⟨Z2401,(R Z5862 u114 114),Z2401,Z2401⟩,⟨Z3498,(R Z7463 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z887,Z4884,Z887,Z887⟩,⟨Z1728,(R Z5339 u90 90),Z1728,Z1728⟩,⟨(R Z2635 u52 52),Z6446,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3672,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4923 u14 14) u78 78),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1771,(R Z5366 u90 90),Z1771,Z1771⟩,⟨(R u117 Z2761 117),(R Z6614 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z289,Z3997,Z289,Z289⟩,⟨(R u71 Z1172 71),(R (R (R Z5006 u14 14) u78 78) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5521,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3019 57),(R Z6858 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4289 u90 90) u114 114),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5117 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2255,(R Z5697 u114 114),Z2255,Z2255⟩,⟨Z3322,(R Z7128 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z768,Z4773,Z768,Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5252 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6074,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3550,(R Z7547 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1822,(R (R Z5397 u90 90) u114 114),Z1822,Z1822⟩,⟨(R Z2850 u56 56),(R Z6726 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4071 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R (R Z5037 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),Z5565,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6892,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z561,Z4421,Z561,Z561⟩,⟨Z1481,(R Z5152 u84 84),Z1481,Z1481⟩,⟨Z2319,(R Z5762 u114 114),Z2319,Z2319⟩,⟨Z3373,(R Z7389 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z807 u78 78),Z4799,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1653,Z5290,Z1653,Z1653⟩,⟨(R Z2480 u64 64),Z6294,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3596,(R Z7601 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z4964 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1894 u53 53),Z5433,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2913 120),(R Z6789 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4096 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5065 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5615,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),(R Z6995 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨Z1557,(R Z5195 u90 90),Z1557,Z1557⟩,⟨(R u62 Z2354 62),(R Z5826 u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3439,(R Z7419 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z854 65),Z4847,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5322 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6390,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,(R (R Z7723 u104 104) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z4984 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z5471,Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6814 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4165 u84 84) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5087 u84 84) u90 90),Z1369,Z1369⟩,⟨Z2180,Z5664,Z2180,Z2180⟩,⟨(R Z3260 u125 125),Z7087,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4740 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5221,Z1591,Z1591⟩,⟨Z2411,Z5974,Z2411,Z2411⟩,⟨Z3505,(R (R Z7479 u104 104) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1735,(R Z5344 u90 90),Z1735,Z1735⟩,⟨(R u116 Z2642 116),Z6506,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3691,(R Z7777 u104 104),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7791 u108 108),(R u1 Z4 1)⟩,⟨Z924,(R (R (R Z4909 u14 14) u78 78) u84 84),Z924,Z924⟩,⟨Z1751,(R Z5351 u90 90),Z1751,Z1751⟩,⟨(R u116 Z2648 116),(R Z6534 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4991 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1943,Z5489,Z1943,Z1943⟩,⟨(R u121 Z2961 121),(R Z6835 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4199,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u75 Z1375 75),(R Z5095 u84 84),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2188 u108 108),Z5671,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3293 126),Z7092,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z4746 u14 14) u78 78),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1598,(R Z5229 u114 114),Z1598,Z1598⟩,⟨(R Z2427 u43 43),Z5998,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3517,(R Z7502 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z4929 u14 14) u78 78),Z982,Z982⟩,⟨(R Z1791 u43 43),(R Z5374 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6678 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4053 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1183,(R (R Z5014 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u7 Z1987 7),Z5527,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R (R Z6874 u104 104) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4311 u90 90),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1447,(R Z5128 u84 84),Z1447,Z1447⟩,⟨Z2260,(R Z5711 u114 114),Z2260,Z2260⟩,⟨Z3333,(R Z7148 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z782 u14 14),Z4783,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1638,Z5261,Z1638,Z1638⟩,⟨Z2451,Z6110,Z2451,Z2451⟩,⟨Z3569,Z7581,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1070,Z1070⟩,⟨Z1831,(R (R Z5406 u90 90) u114 114),Z1831,Z1831⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6740,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4077 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5046 u14 14) u78 78) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2053 u56 56),Z5586,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u75 Z573 75),Z4485,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1495 u125 125),(R Z5167 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,Z5772,Z2330,Z2330⟩,⟨Z3384,Z7403,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4814,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,(R Z5301 u114 114),Z1658,Z1658⟩,⟨(R Z2504 u104 104),(R Z6334 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3615,(R Z7614 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1110,(R (R Z4969 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1902,Z5442,Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z6796 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4104 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5072 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2140,Z5636,Z2140,Z2140⟩,⟨Z3231,Z7054,Z3231,Z3231⟩⟩,⟨⟨Z638,(R Z4651 u114 114),Z638,Z638⟩,⟨Z1572,(R Z5201 u90 90),Z1572,Z1572⟩,⟨(R u126 Z2377 126),(R Z5841 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3449,(R Z7447 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z873,Z4857,Z873,Z873⟩,⟨Z1706,(R Z5329 u90 90),Z1706,Z1706⟩,⟨(R Z2582 u52 52),(R Z6411 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3653,(R Z7741 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3715,(R (R Z7823 u104 104) u108 108),(R u1 Z10 1)⟩,⟨Z938,(R (R (R Z4914 u14 14) u78 78) u84 84),Z938,Z938⟩,⟨Z1760,(R Z5356 u90 90),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6550 u28 28) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R (R Z4996 u14 14) u78 78) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6844 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z456,(R Z4259 u90 90),Z456,Z456⟩,⟨(R u75 Z1384 75),(R Z5103 u84 84),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 Z2232 107),Z5686,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3303 126),Z7099,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4752 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z5239,Z1603,Z1603⟩,⟨(R u107 Z2432 107),(R Z6014 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3525,(R Z7518 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3757,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1023,(R (R Z4935 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u107 Z1799 107),(R Z5380 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2792 62),Z6713,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1196,(R (R Z5020 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u7 Z1995 7),(R Z5536 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),Z4380,(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R Z1470 u30 30),(R Z5138 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2266 u43 43),Z5730,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3351,(R Z7164 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z794,(R Z4789 u90 90),Z794,Z794⟩,⟨Z1642,Z5270,Z1642,Z1642⟩,⟨Z2459,(R Z6130 u28 28),Z2459,Z2459⟩,⟨Z3575,(R Z7590 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,(R (R Z4954 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u116 Z1847 116),Z5421,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2860 120),Z6780,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,(R (R Z4083 u14 14) u78 78),Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R Z5057 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5596,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3182 62),Z6932,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u75 Z578 75),Z4511,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R Z1499 u125 125),(R Z5173 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,Z5782,Z2339,Z2339⟩,⟨Z3390,Z7410,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z4832 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),(R Z5313 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),(R Z6362 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R (R Z7648 u28 28) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z166,Z3861,Z166,Z166⟩,⟨(R Z1124 u118 118),(R (R Z4974 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1911 117),Z5452,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2944 57),(R Z6801 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4120 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R (R Z5076 u84 84) u90 90),Z1341,Z1341⟩,⟨Z2151,Z5652,Z2151,Z2151⟩,⟨(R Z3235 u64 64),(R Z7072 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1581,(R Z5207 u90 90),Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z5852,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R Z7456 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z879,Z4866,Z879,Z879⟩,⟨Z1723,(R (R Z5334 u90 90) u114 114),Z1723,Z1723⟩,⟨Z2613,(R Z6430 u104 104),Z2613,Z2613⟩,⟨Z3665,(R (R Z7749 u28 28) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R (R Z7845 u104 104) u108 108),(R u1 Z17 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4920 u14 14) u78 78) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1764 u114 114),(R Z5362 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6586 u108 108),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z3976 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1167 71),(R (R Z5002 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5514,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,(R Z4284 u90 90),Z481,Z481⟩,⟨Z1427,(R (R Z5109 u84 84) u114 114),Z1427,Z1427⟩,⟨(R (R u107 Z2236 107) u108 108),Z5692,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3318,(R Z7103 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4762 u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z5247,Z1614,Z1614⟩,⟨Z2437,Z6046,Z2437,Z2437⟩,⟨Z3545,Z7539,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1818,(R Z5392 u90 90),Z1818,Z1818⟩,⟨Z2843,Z6720,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4064 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R Z5034 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2018 71),Z5559,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,Z4395,Z546,Z546⟩,⟨Z1475,(R Z5149 u84 84),Z1475,Z1475⟩,⟨Z2310,(R Z5741 u114 114),Z2310,Z2310⟩,⟨Z3357,(R Z7322 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z804,(R Z4794 u90 90),Z804,Z804⟩,⟨Z1649,Z5285,Z1649,Z1649⟩,⟨Z2472,(R Z6154 u108 108),Z2472,Z2472⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z4959 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R Z1866 u104 104) u108 108),Z5429,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u117 Z2865 117),Z6786,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4092 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),(R Z5061 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5606,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R Z6961 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z586,Z4564,Z586,Z586⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5192 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2346 u125 125),Z5821,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,Z7415,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),Z4842,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5319 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6378,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,(R (R Z7693 u28 28) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3866,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1128 u118 118),(R (R Z4980 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1925,Z5463,Z1925,Z1925⟩,⟨(R u57 Z2948 57),Z6810,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4135 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5081 u84 84) u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2161,(R Z5657 u114 114),Z2161,Z2161⟩,⟨Z3257,Z7084,Z3257,Z3257⟩⟩,⟨⟨Z705,(R (R Z4737 u14 14) u78 78),Z705,Z705⟩,⟨Z1588,Z5214,Z1588,Z1588⟩,⟨Z2403,Z5954,Z2403,Z2403⟩,⟨Z3500,(R Z7464 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4887,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1729,(R Z5340 u90 90),Z1729,Z1729⟩,⟨(R Z2637 u52 52),(R Z6454 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3677,Z7769,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u67 67),(R (R Z4924 u14 14) u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1787 u43 43),(R (R Z5367 u90 90) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2764 117),(R Z6634 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z292,(R Z4027 u114 114),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5007 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z5522,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z6859 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4291 u90 90) u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5120 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨Z3323,(R Z7129 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z777,Z4774,Z777,Z777⟩,⟨Z1633,Z5256,Z1633,Z1633⟩,⟨Z2441,Z6078,Z2441,Z2441⟩,⟨Z3563,(R Z7548 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1823,(R Z5398 u90 90),Z1823,Z1823⟩,⟨(R Z2851 u53 53),Z6733,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4072 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),(R (R Z5040 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2023 71),Z5571,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6893,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z564,Z4441,Z564,Z564⟩,⟨Z1484,(R Z5155 u84 84),Z1484,Z1484⟩,⟨Z2320,Z5766,Z2320,Z2320⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩,⟨⟨(R Z808 u78 78),Z4800,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1654,(R Z5292 u114 114),Z1654,Z1654⟩,⟨Z2484,Z6298,Z2484,Z2484⟩,⟨Z3610,Z7605,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z1104,(R (R Z4965 u14 14) u78 78),Z1104,Z1104⟩,⟨(R Z1895 u53 53),Z5435,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6792,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4097 u14 14) u78 78) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5066 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5616,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z615,Z4587,Z615,Z615⟩,⟨Z1560,(R Z5196 u90 90),Z1560,Z1560⟩,⟨(R u62 Z2356 62),(R Z5827 u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,(R Z7439 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),Z4848,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5325 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2566,Z6398,Z2566,Z2566⟩,⟨Z3645,(R Z7724 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4985 u14 14) u78 78) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1936,Z5472,Z1936,Z1936⟩,⟨(R u121 Z2953 121),Z6818,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4168 u84 84) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u75 Z1370 75),(R Z5088 u84 84),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2183 u108 108),Z5665,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3261 u125 125),Z7088,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4741 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1592,Z5222,Z1592,Z1592⟩,⟨Z2415,Z5978,Z2415,Z2415⟩,⟨Z3506,(R Z7480 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1739,(R Z5345 u90 90),Z1739,Z1739⟩,⟨(R u116 Z2643 116),Z6510,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3692,(R Z7778 u108 108),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R Z7798 u104 104),(R u1 Z6 1)⟩,⟨Z926,(R (R (R Z4910 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨Z1753,(R Z5352 u90 90),Z1753,Z1753⟩,⟨(R u116 Z2649 116),(R Z6538 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4992 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1945,Z5492,Z1945,Z1945⟩,⟨(R u121 Z2962 121),(R Z6840 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1377 75),(R (R Z5096 u84 84) u114 114),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u107 Z2226 107),Z5680,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3294 126),Z7094,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4749 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,Z5233,Z1600,Z1600⟩,⟨(R u107 Z2428 107),Z6002,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4930 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1792,(R Z5375 u90 90),Z1792,Z1792⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6686 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4055 u14 14) u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1184,(R (R (R Z5015 u14 14) u78 78) u114 114),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z5530,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z6875 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4315,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1459,(R Z5131 u84 84),Z1459,Z1459⟩,⟨Z2261,Z5712,Z2261,Z2261⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩,⟨⟨Z783,(R Z4785 u90 90),Z783,Z783⟩,⟨Z1639,Z5266,Z1639,Z1639⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3570,(R Z7584 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1076,Z1076⟩,⟨Z1833,(R (R Z5407 u90 90) u114 114),Z1833,Z1833⟩,⟨(R u120 Z2856 120),Z6745,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4079 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R Z5049 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2054 u56 56),Z5588,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6898,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u75 Z574 75),Z4487,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1496 u125 125),(R Z5170 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z5773,Z2332,Z2332⟩,⟨Z3385,Z7405,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4816,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5302 u114 114),Z1659,Z1659⟩,⟨(R (R Z2505 u104 104) u108 108),Z6338,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3616,(R (R Z7623 u104 104) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z1113,(R (R Z4971 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u117 Z1903 117),Z5444,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2941 57),Z6797,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4115 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5073 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2141,Z5637,Z2141,Z2141⟩,⟨(R Z3232 u64 64),Z7055,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z641,Z4656,Z641,Z641⟩,⟨Z1574,(R (R Z5202 u90 90) u114 114),Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z5842 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,(R (R Z7448 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z875,Z4861,Z875,Z875⟩,⟨Z1712,(R Z5330 u90 90),Z1712,Z1712⟩,⟨(R Z2584 u52 52),Z6414,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3654,(R Z7742 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R Z7827 u108 108),(R u1 Z13 1)⟩,⟨Z940,(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114),Z940,Z940⟩,⟨(R Z1761 u114 114),(R (R Z5357 u90 90) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6554 u28 28) u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z268 u14 14),Z3885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1161 71),(R (R Z4997 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1959,Z5508,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6848,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z460,(R Z4264 u90 90),Z460,Z460⟩,⟨(R u75 Z1386 75),(R Z5104 u84 84),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5687 u114 114),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7100,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4756 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,Z5240,Z1604,Z1604⟩,⟨(R u107 Z2433 107),Z6018,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3528,(R Z7523 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1044,(R (R Z4936 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u107 Z1805 107),(R Z5381 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6716,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1199,(R (R Z5029 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u7 Z1996 7),Z5540,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6886,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4383,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1471 u30 30),(R Z5140 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2267 u43 43),(R Z5732 u114 114),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3352,(R Z7167 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z801,(R Z4791 u90 90),Z801,Z801⟩,⟨Z1643,(R Z5271 u114 114),Z1643,Z1643⟩,⟨Z2461,Z6134,Z2461,Z2461⟩,⟨Z3577,(R Z7591 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z4955 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1848,Z5423,Z1848,Z1848⟩,⟨(R u117 Z2862 117),Z6782,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4084 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5058 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),Z5597,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3188 62),Z6933,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u75 Z580 75),(R Z4531 u114 114),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u126 Z1530 126),(R Z5176 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2342 u125 125),Z5788,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,Z7412,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),Z4837,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5314 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6366,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,(R Z7649 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z3862,Z185,Z185⟩,⟨(R Z1125 u118 118),(R (R Z4977 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1914 117),Z5454,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),(R Z6802 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4124 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5077 u84 84) u90 90),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2157,Z5653,Z2157,Z2157⟩,⟨Z3246,(R Z7077 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4734 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1582,Z5208,Z1582,Z1582⟩,⟨(R u126 Z2391 126),(R Z5855 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3475,(R Z7457 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z882,Z4867,Z882,Z882⟩,⟨Z1724,(R Z5335 u90 90),Z1724,Z1724⟩,⟨Z2632,(R Z6434 u108 108),Z2632,Z2632⟩,⟨Z3668,(R (R Z7750 u28 28) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1765,(R Z5363 u90 90),Z1765,Z1765⟩,⟨(R u117 Z2757 117),Z6590,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z285,(R Z3979 u84 84),Z285,Z285⟩,⟨(R u71 Z1169 71),(R (R Z5004 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5515 u114 114),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6856,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4285 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1430,(R Z5113 u84 84),Z1430,Z1430⟩,⟨Z2253,(R Z5693 u114 114),Z2253,Z2253⟩,⟨Z3319,Z7104,Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z4768 u90 90),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5248,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6050,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,(R Z7541 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1051,Z1051⟩,⟨Z1819,(R Z5395 u90 90),Z1819,Z1819⟩,⟨(R (R Z2848 u53 53) u56 56),Z6723,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4067 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R (R Z5035 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2019 71),(R Z5560 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6890,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z557,(R Z4399 u114 114),Z557,Z557⟩,⟨Z1478,(R Z5150 u84 84),Z1478,Z1478⟩,⟨Z2316,(R Z5742 u114 114),Z2316,Z2316⟩,⟨Z3359,(R Z7353 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z805 u78 78),(R Z4797 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1650,(R Z5286 u114 114),Z1650,Z1650⟩,⟨(R Z2475 u64 64),Z6158,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3593,(R Z7596 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z4960 u14 14) u78 78) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1871,Z5430,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6787,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4093 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5062 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z6972 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z589,(R Z4567 u114 114),Z589,Z589⟩,⟨Z1553,(R Z5193 u90 90),Z1553,Z1553⟩,⟨Z2348,Z5822,Z2348,Z2348⟩,⟨Z3433,Z7417,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z851 65),(R Z4843 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5320 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6382 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z7701 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3868,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1129,(R (R Z4981 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1928,Z5466,Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z6811,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4149 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2162,Z5658,Z2162,Z2162⟩,⟨(R Z3258 u125 125),(R Z7085 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4738 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,(R Z5216 u114 114),Z1589,Z1589⟩,⟨Z2404,Z5958,Z2404,Z2404⟩,⟨Z3501,(R Z7469 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4888,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1732,(R Z5341 u90 90),Z1732,Z1732⟩,⟨(R Z2638 u52 52),(R Z6494 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3689,(R Z7771 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z4925 u14 14) u78 78),Z971,Z971⟩,⟨Z1788,(R Z5368 u90 90),Z1788,Z1788⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6638 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1175 71),(R (R Z5010 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z5524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6864 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4292 u90 90) u114 114),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5121 u84 84) u114 114),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2257,Z5701,Z2257,Z2257⟩,⟨Z3325,(R Z7141 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z778,Z4776,Z778,Z778⟩,⟨Z1634,Z5257,Z1634,Z1634⟩,⟨Z2443,(R Z6082 u104 104),Z2443,Z2443⟩,⟨Z3564,(R (R Z7557 u104 104) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1825,(R Z5401 u90 90),Z1825,Z1825⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6734,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4073 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5041 u14 14) u78 78),Z1222,Z1222⟩,⟨(R Z2024 u104 104),(R Z5575 u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6894,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4445 u114 114),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1485,(R Z5156 u84 84),Z1485,Z1485⟩,⟨Z2323,Z5767,Z2323,Z2323⟩,⟨Z3376,Z7400,Z3376,Z3376⟩⟩,⟨⟨Z809,(R Z4807 u114 114),Z809,Z809⟩,⟨Z1655,Z5293,Z1655,Z1655⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6309 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3611,(R Z7607 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z153,Z3835,Z153,Z153⟩,⟨Z1105,(R (R Z4966 u14 14) u78 78),Z1105,Z1105⟩,⟨(R Z1897 u53 53),Z5436,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6793,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4099 u14 14) u78 78) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z5067 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z5626 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7005 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4624,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1563,(R Z5197 u90 90),Z1563,Z1563⟩,⟨(R u62 Z2360 62),Z5831,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R Z7444 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z859,Z4849,Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5326 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2567,Z6406,Z2567,Z2567⟩,⟨Z3647,(R Z7735 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4986 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4172 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1372,(R Z5089 u84 84),Z1372,Z1372⟩,⟨(R Z2185 u108 108),(R Z5666 u114 114),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3263 u125 125),Z7089,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4743 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,Z5223,Z1594,Z1594⟩,⟨Z2417,Z5986,Z2417,Z2417⟩,⟨Z3509,(R Z7491 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4906 u14 14) u78 78) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1740,(R (R Z5346 u90 90) u114 114),Z1740,Z1740⟩,⟨(R u116 Z2645 116),(R Z6514 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3694,(R Z7783 u108 108),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z7799 u108 108),(R u1 Z7 1)⟩,⟨Z932,(R (R (R Z4911 u14 14) u78 78) u84 84),Z932,Z932⟩,⟨Z1756,(R Z5353 u90 90),Z1756,Z1756⟩,⟨Z2658,(R Z6542 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4994 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1949,Z5493,Z1949,Z1949⟩,⟨(R u121 Z2963 121),(R Z6841 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4232 u114 114),Z440,Z440⟩,⟨(R u75 Z1379 75),(R Z5101 u84 84),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z5681 u114 114),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7096,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4750 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1601,Z5234,Z1601,Z1601⟩,⟨Z2429,Z6006,Z2429,Z2429⟩,⟨Z3521,Z7515,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3755,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z4931 u14 14) u78 78) u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u107 Z1793 107),(R (R Z5376 u90 90) u114 114),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 Z2789 62),(R Z6690 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4056 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,(R (R Z5016 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u7 Z1992 7),Z5531,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6878 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4340,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1461,(R (R Z5132 u84 84) u114 114),Z1461,Z1461⟩,⟨Z2262,Z5715,Z2262,Z2262⟩,⟨Z3339,(R Z7158 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z790,(R Z4787 u90 90),Z790,Z790⟩,⟨Z1640,Z5267,Z1640,Z1640⟩,⟨Z2455,Z6118,Z2455,Z2455⟩,⟨Z3572,(R Z7588 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z4952 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1836,(R Z5417 u90 90),Z1836,Z1836⟩,⟨(R u120 Z2858 120),Z6764,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4080 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5050 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2055 u56 56),Z5591,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6900,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u75 Z575 75),(R Z4492 u114 114),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1497 u125 125),(R Z5171 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z5774 u114 114),Z2334,Z2334⟩,⟨Z3386,(R Z7406 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z821 1),Z4825,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1663 1),Z5306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u104 104) u108 108),Z6350,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3618,(R Z7624 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z1114,(R (R Z4972 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u117 Z1905 117),Z5447,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2942 57),Z6798,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4116 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1312 u28 28),(R (R Z5074 u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2143,(R Z5641 u114 114),Z2143,Z2143⟩,⟨(R Z3233 u64 64),Z7068,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z644,Z4668,Z644,Z644⟩,⟨Z1579,(R Z5203 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2382 126),Z5845,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,(R (R Z7449 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z877,(R Z4862 u114 114),Z877,Z877⟩,⟨Z1714,(R Z5332 u90 90),Z1714,Z1714⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3661,(R (R Z7743 u28 28) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R Z7837 u108 108),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z4916 u14 14) u78 78) u84 84),Z943,Z943⟩,⟨(R Z1762 u114 114),(R Z5358 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2700 116),(R Z6558 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z269 u14 14),Z3886,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z5000 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,Z5511,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6849,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4275 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,(R Z5105 u84 84),Z1389,Z1389⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5688,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7101,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4758 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1605,(R Z5241 u114 114),Z1605,Z1605⟩,⟨(R u107 Z2434 107),Z6026,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3530,(R (R Z7527 u28 28) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4937 u14 14) u78 78) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1808 107),(R Z5390 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,Z6717,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4061 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R (R (R Z5030 u14 14) u78 78) u114 114),Z1203,Z1203⟩,⟨(R u7 Z1997 7),Z5544,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),Z6887,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4391,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R Z1472 u30 30),(R (R Z5142 u84 84) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,Z5736,Z2295,Z2295⟩,⟨Z3353,Z7293,Z3353,Z3353⟩⟩,⟨⟨Z802,(R Z4792 u90 90),Z802,Z802⟩,⟨Z1644,Z5272,Z1644,Z1644⟩,⟨Z2463,Z6139,Z2463,Z2463⟩,⟨Z3579,(R (R Z7592 u28 28) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z4956 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u116 Z1854 116),Z5424,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u117 Z2863 117),(R Z6783 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4089 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5059 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5600,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6936 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z583,Z4545,Z583,Z583⟩,⟨(R u126 Z1535 126),(R (R Z5181 u84 84) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),(R Z5817 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),Z4838,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1678 1),(R Z5316 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2522 57),Z6370,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,(R Z7669 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3863,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1126 u118 118),(R (R Z4978 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1919,(R Z5458 u114 114),Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z6808 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R (R Z4127 u84 84) u90 90),Z387,Z387⟩,⟨(R Z1363 u28 28),(R (R Z5078 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2159,Z5655,Z2159,Z2159⟩,⟨Z3254,(R Z7078 u108 108),Z3254,Z3254⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1583,Z5209,Z1583,Z1583⟩,⟨(R Z2396 u78 78),(R Z5856 u114 114),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3491,Z7458,Z3491,Z3491⟩⟩,⟨⟨Z884,(R Z4883 u114 114),Z884,Z884⟩,⟨Z1726,(R Z5338 u90 90),Z1726,Z1726⟩,⟨(R Z2634 u52 52),Z6438,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3670,(R (R Z7754 u28 28) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4922 u14 14) u78 78),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1768,(R Z5365 u90 90),Z1768,Z1768⟩,⟨(R u117 Z2758 117),(R Z6610 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z286,Z3983,Z286,Z286⟩,⟨(R u71 Z1171 71),(R (R Z5005 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u118 118),Z5519,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R Z488 u78 78),(R Z4287 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1439,(R Z5114 u84 84),Z1439,Z1439⟩,⟨Z2254,(R Z5696 u114 114),Z2254,Z2254⟩,⟨Z3321,(R Z7124 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z764,Z4772,Z764,Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z6062 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3547,(R Z7542 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1820,(R Z5396 u90 90),Z1820,Z1820⟩,⟨(R (R Z2849 u53 53) u56 56),Z6725,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4068 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R (R Z5036 u14 14) u78 78) u114 114),Z1210,Z1210⟩,⟨(R u71 Z2021 71),Z5561,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z559,Z4419,Z559,Z559⟩,⟨Z1479,(R (R Z5151 u84 84) u114 114),Z1479,Z1479⟩,⟨Z2318,Z5752,Z2318,Z2318⟩,⟨Z3372,(R (R Z7358 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z806 u78 78),(R Z4798 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1652,Z5287,Z1652,Z1652⟩,⟨(R Z2477 u64 64),(R Z6254 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,(R Z7600 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4961 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1893,Z5432,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6788 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4095 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5063 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5611 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z6993 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4572,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1554,(R Z5194 u90 90),Z1554,Z1554⟩,⟨(R u62 Z2351 62),(R Z5823 u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3437,(R Z7418 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z853 65),Z4844,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R (R Z5321 u90 90) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6386 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,(R Z7714 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3873,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z4983 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1930,Z5468,Z1930,Z1930⟩,⟨(R u121 Z2951 121),(R Z6813 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4151 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R (R Z5086 u84 84) u90 90),Z1368,Z1368⟩,⟨Z2171,Z5661,Z2171,Z2171⟩,⟨(R Z3259 u125 125),Z7086,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4739 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z5220,Z1590,Z1590⟩,⟨Z2409,Z5970,Z2409,Z2409⟩,⟨Z3503,(R Z7470 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4892 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1734,(R Z5342 u90 90),Z1734,Z1734⟩,⟨(R u116 Z2640 116),Z6498,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3690,(R Z7772 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z4926 u14 14) u78 78),Z973,Z973⟩,⟨(R Z1789 u43 43),(R Z5371 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6654 u104 104),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1177,(R (R Z5011 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u7 Z1984 7),Z5525,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z6865 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4293 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1445 u84 84),(R Z5126 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2258,Z5707,Z2258,Z2258⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R Z779 u14 14),Z4777,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1635,Z5258,Z1635,Z1635⟩,⟨(R u107 Z2444 107),(R Z6086 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3566,(R Z7568 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1827,(R Z5402 u90 90),Z1827,Z1827⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6735,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4075 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5042 u14 14) u78 78) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2041,(R Z5576 u114 114),Z2041,Z2041⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6895,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R Z4448 u114 114),(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨Z1487,(R Z5165 u84 84),Z1487,Z1487⟩,⟨Z2325,(R Z5768 u114 114),Z2325,Z2325⟩,⟨Z3380,(R Z7401 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z810 u78 78),Z4812,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1656,Z5296,Z1656,Z1656⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6310 u28 28),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3613,(R Z7608 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,⟨Z1107,(R (R Z4967 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1899,(R Z5437 u114 114),Z1899,Z1899⟩,⟨(R u57 Z2938 57),Z6794,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4100 u14 14) u78 78) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5068 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2128 121),Z5627,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7017 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4627 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1566,(R Z5198 u90 90),Z1566,Z1566⟩,⟨(R u62 Z2362 62),Z5837,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,(R Z7445 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z864,Z4852,Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5327 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R Z6409 u28 28),Z2579,Z2579⟩,⟨Z3649,(R (R Z7737 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4989 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1939,(R Z5482 u114 114),Z1939,Z1939⟩,⟨(R u121 Z2956 121),Z6830,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4187 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u75 Z1373 75),(R Z5092 u84 84),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2186 u108 108),Z5667,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3291 126),(R Z7090 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4744 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1595,Z5224,Z1595,Z1595⟩,⟨(R Z2423 u43 43),(R Z5990 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,Z7494,Z3512,Z3512⟩⟩,⟨⟨Z917,(R (R (R Z4907 u14 14) u78 78) u84 84),Z917,Z917⟩,⟨Z1743,(R Z5347 u90 90),Z1743,Z1743⟩,⟨(R u116 Z2646 116),(R Z6518 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3696,(R (R Z7787 u104 104) u108 108),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36252 ok36252)
