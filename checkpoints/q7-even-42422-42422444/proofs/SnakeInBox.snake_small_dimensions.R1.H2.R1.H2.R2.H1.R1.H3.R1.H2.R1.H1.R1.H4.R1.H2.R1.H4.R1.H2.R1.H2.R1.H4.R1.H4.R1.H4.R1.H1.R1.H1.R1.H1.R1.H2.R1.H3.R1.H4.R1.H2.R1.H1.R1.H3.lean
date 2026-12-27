import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40964 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 7305676353091263610912) (lf 90117)) (node (lf 1008911880453079184) (lf 1116976278525526040) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 981894677043822664) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 666607514862911496) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 79791760605869319544422404) (lf 100064886702087) (lf 909820588586516522) (lf 79791760605869319544422404)) (node (lf 783720904639398026) (lf 7527136367765052981292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 891787497708060680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87970662154376) (lf 14630469643) (lf 87970662154376) (lf 87970662154376)) (node (lf 12416639127) (lf 112163608428616) (lf 12416639127) (lf 12416639127)) (node (lf 1117015867118911640) (lf 137998776008726) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249067247) (lf 882806691430170636) (lf 17249067247) (lf 17249067247))) (node (node (lf 12416393365) (lf 1035951068658057312) (lf 12416393365) (lf 12416393365)) (node (lf 12953559201) (lf 9372062982216054931510) (lf 12953559201) (lf 12953559201)) (node (lf 53332690051105) (lf 134701315129382) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227941) (lf 828752501456273430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3514795) (lf 8781650066171335786528) (lf 1204359)) (node (lf 15235113123) (lf 13690830888) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 8486457149184428113996) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 7453160220494521352200) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 1008889888475185176) (lf 1071965575314260038) (lf 1155085)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 1130494775062216712) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 909801896888844296) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 139651667968076) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 1130493676758532122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 774702701744554008) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 7527172407557188288576) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 138001997414448) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 882787995705966614) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 1071957877390688292) (lf 2483134469)) (node (lf 30239724216359) (lf 1117002666804314152) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 9371972922318135263308) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 828750301493461000) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 112159246352424) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 1130534357481406472) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315))) (node (node (lf 84022336846697872777953286) (lf 918839886160166976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224218816401005428890) (lf 15033253984) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761941) (lf 1103475377931894816) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 738671708118220820) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 116558433779736) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 954868681233039424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 134703328395332) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 828752501724708890) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3375485) (lf 999900283486847014) (lf 1105927)) (node (lf 26940786663461) (lf 102266124582956) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 9150593986731289870426) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 828753600028393480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 1035922481355735084) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 1745097) (lf 1103472078591655956) (lf 1745097) (lf 1745097)) (node (lf 2105581) (lf 6272613637970259607564) (lf 2105581) (lf 2105581))) (node (node (lf 18143619751945) (lf 1144026464867303500) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114292407) (lf 7527172402059630149686) (lf 17114292407) (lf 17114292407)) (node (lf 12913288357382577569822) (lf 1103490771363348516) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277079) (lf 882786896194338836) (lf 3277079) (lf 3277079))) (node (node (lf 4362346521) (lf 8043681219631762702360) (lf 4362346521) (lf 4362346521)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 5903588682303826657288) (lf 15503777959) (lf 15503777959)) (node (lf 3195211) (lf 891797393983979546) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 882806692772347936) (lf 155659)) (node (lf 2617548835) (lf 918828887084204072) (lf 2617548835) (lf 2617548835)) (node (lf 1477224663142137864) (lf 1008916274808094792) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076604459) (lf 7453151213295266594824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 119855827861515) (lf 891820483057057840) (lf 900799099506311300)) (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 666607519896076296) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 882806691161735176) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 12282290327) (lf 125357748158536) (lf 12282290327) (lf 12282290327)) (node (lf 50033349713947) (lf 1103490770423824406) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783967) (lf 882782498147827724) (lf 17114783967) (lf 17114783967))) (node (node (lf 12416393353) (lf 1117015861950873696) (lf 12416393353) (lf 12416393353)) (node (lf 106115557171361) (lf 8043681238323460374586) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457348640) (lf 138000118186026) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 7305658333195195957270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7305658340891777351716) (lf 1335435)) (node (lf 55528357437477) (lf 15301640232) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 8265123241897275113548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 5903651732698609958920) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787525) (lf 1116976279532273688) (lf 8191264203610218119236) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 981879283881033772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1794259) (lf 137997836484616) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 1071931485487497224) (lf 2023655) (lf 2023655))) (node (node (lf 5704425477) (lf 954863185621057590) (lf 5704425477) (lf 5704425477)) (node (lf 1414197357163462682) (lf 126458065109076) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 9224371956933029609626) (lf 137999044444186) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 6051252713483388846100) (lf 3252619) (lf 3252619))) (node (node (lf 2214813717) (lf 94568200896536) (lf 2214813717) (lf 2214813717)) (node (lf 14161600707) (lf 8486403099391829803072) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 16844980272) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 909809593470238742) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 765703199339659302) (lf 4630814725)) (node (lf 56628540203047) (lf 1117004865827602472) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181819116) (lf 720650712538939400) (lf 17181819116) (lf 17181819116))) (node (node (lf 1187979) (lf 123154362794024) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (node (lf 1827027) (lf 720652914045222924) (lf 1827027) (lf 1827027)) (node (lf 1007675) (lf 5682272791614206427148) (lf 1007675) (lf 1007675))) (node (node (lf 10256632915856606773254) (lf 918844284475113544) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565801365676) (lf 15301689444) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832853197) (lf 134702523744288) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 765693303735009300) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 126454038577176) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 8486484164185122619456) (lf 125907840311491) (lf 125907840311491)) (node (lf 65428391780423) (lf 1103492972668338246) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195205) (lf 765696602269892634) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3473789) (lf 882796791798988838) (lf 581639)) (node (lf 1333091880732508196) (lf 116559775957036) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062970472097415308) (lf 1117012562409242714) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 747672310303211528) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 12214951990) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (node (lf 2040033) (lf 134700106907668) (lf 2040033) (lf 2040033)) (node (lf 2007261) (lf 720652911562194956) (lf 2007261) (lf 2007261))) (node (node (lf 10268893333) (lf 1026937269984591883) (lf 10268893333) (lf 10268893333)) (node (lf 17114259615) (lf 8412616117599299239990) (lf 17114259615) (lf 17114259615)) (node (lf 17114603743) (lf 1130525563267301412) (lf 17114603743) (lf 17114603743)) (node (lf 3522841) (lf 909808493958610964) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293657) (lf 8412634115505134338072) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 918844282260521032) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 630578717843881992) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 738678303040503840) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 999900283084193824) (lf 548883)) (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 1646791) (lf 9150611991234194735176) (lf 1646791) (lf 1646791)) (node (lf 109412288167125515646877738) (lf 5682272789415183171592) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 106507) (lf 83565568262155) (lf 111056043720752) (lf 106507)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 1130488177992351752) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 999900281473581064) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584816600607743361050) (lf 137998776270870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105599) (lf 7305586274501646270484) (lf 2105599) (lf 2105599))) (node (node (lf 3959644179) (lf 125351439925259) (lf 3959644179) (lf 3959644179)) (node (lf 4765294659) (lf 9371846811632964010042) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 1103492970789290026) (lf 15101321377) (lf 15101321377)) (node (lf 3522857) (lf 891795194289455126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3457383) (lf 101166076002340) (lf 1597603)) (node (lf 94569074278532) (lf 17046683688) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 9371927886321861476428) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 7305604282303086018568) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918813498284261508) (lf 94567328481320) (lf 8781560015069509140550) (lf 918813498284261508)) (node (lf 1062952877763625100) (lf 9150593961442522431532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569875) (lf 1130511267736879112) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 5903624713299868942348) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954846693886673028) (lf 1008906381418037302) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107371) (lf 123159932829786) (lf 12685107371) (lf 12685107371)) (node (lf 6510321755) (lf 1130512368456482842) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 2214764557) (lf 8043555118842196099096) (lf 2214764557) (lf 2214764557)) (node (lf 8338874188302428700867) (lf 8265060184905422045248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426148) (lf 138001998348358) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 6125039693076896153626) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 765703201487142950) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1008926169741606952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 1008922871877861460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007735) (lf 6272631650169745866760) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 136348770959400) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 12214681654) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2023647) (lf 76973666074636) (lf 2023647) (lf 2023647)) (node (lf 1007725) (lf 6125012663782550487052) (lf 1007725) (lf 1007725))) (node (node (lf 12282175639) (lf 1117002668079775816) (lf 12282175639) (lf 12282175639)) (node (lf 17114341563) (lf 136354877866086) (lf 17114341563) (lf 17114341563)) (node (lf 1008927827197329612) (lf 134700912476192) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211535) (lf 891794094777827348) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 7379517368183718068248) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 9150593972437638709312) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400238163494748198) (lf 134703731048522) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 101165404913690) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3383707) (lf 999890383050244134) (lf 1630343)) (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 9371981940512506298464) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 828755799051681800) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 12885426183) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 116561118134336) (lf 65424633159703) (lf 65424633159703)) (node (lf 2039961) (lf 81371712847892) (lf 2039961) (lf 2039961)) (node (lf 1810621) (lf 828753600296828940) (lf 1810621) (lf 1810621))) (node (node (lf 101715094462601) (lf 1117009264881107028) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019870952046750) (lf 7822338321638029361206) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 14967070927) (lf 137999849750566) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 7305604289999667413014) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454623) (lf 9150566928849641881624) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040039) (lf 7453115184498247565320) (lf 2040039) (lf 2040039)) (node (lf 3178833) (lf 7453223284083444187168) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 891800692518862880) (lf 1138821)) (node (lf 11476983971) (lf 12214255656) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 9372062992111659581512) (lf 13490495625) (lf 13490495625)) (node (lf 7315742797) (lf 675614714117668872) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155211) (lf 900803497418096664) (lf 107764488208452) (lf 1155211)) (node (lf 11068532859376786243596) (lf 8412634126500250615852) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 1130491476527284232) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 8191237149027105013768) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1138794) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 125358016593996) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439179) (lf 1103469879971020826) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018049) (lf 5903651739295679725588) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 981886980462428218) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1130525563669954602) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 101165136740374) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 882806693040783396) (lf 1409359877)) (node (lf 1026915284114751620) (lf 1116998268757737512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 9150593979034708475980) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718439) (lf 8781343808202534502408) (lf 17114718439) (lf 17114718439))) (node (node (lf 139275) (lf 102263909990440) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1116987273641803820) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 1130514566271811592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2040055) (lf 666609713886167052) (lf 2040055) (lf 2040055))) (node (node (lf 116558434312324) (lf 1026922978950807610) (lf 116558434312324) (lf 116558434312324)) (node (lf 12550824107) (lf 136354072559706) (lf 12550824107) (lf 12550824107)) (node (lf 6510321749) (lf 1130534358689366042) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873453092876) (lf 102264782405656) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 55530505183301) (lf 9150503900445091135552) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 134705074077790) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 882806693175001126) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1117015860944044072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 1117009263874359380) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007715) (lf 738665111048454152) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 900814492802809900) (lf 1302663) (lf 1302663)) (node (lf 11215908654132547092496) (lf 109963645616186) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023575) (lf 1130485979774369812) (lf 2023575) (lf 2023575)) (node (lf 2056429) (lf 7305604284502109274124) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 1008918476045942860) (lf 1253401) (lf 1253401)) (node (lf 17114341551) (lf 139654620758136) (lf 17114341551) (lf 17114341551)) (node (lf 69825364451407) (lf 137999715532836) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 101165002522644) (lf 3326223) (lf 3326223))) (node (node (lf 1302679) (lf 864774698452910104) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 9371981922920320254016) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 138003608223824) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 101165405175834) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 101166478917674) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 8264961094718503436332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1144039658134257764) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 765686708812726280) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 13691347020) (lf 5436219409) (lf 5436219409)) (node (lf 12416639155) (lf 126456722931776) (lf 12416639155) (lf 12416639155)) (node (lf 14295834777) (lf 1130491477466808342) (lf 14295834777) (lf 14295834777)) (node (lf 14093884496544902529118) (lf 828755799320117260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715631349909) (lf 119856096428122) (lf 101715631349909) (lf 101715631349909)) (node (lf 21475369008) (lf 9150566945342316298294) (lf 21475369008) (lf 21475369008)) (node (lf 17114587343) (lf 138001058676774) (lf 17114587343) (lf 17114587343)) (node (lf 3244321) (lf 7305631311597431685142) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454609) (lf 9150593950447406153752) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503794375) (lf 9150539933640156676168) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 5682263782215928414216) (lf 1876169) (lf 1876169)) (node (lf 3342673) (lf 828753601639006240) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 101165807566880) (lf 155653)) (node (lf 8265006124671624741008) (lf 11543085096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084331) (lf 828743704423596040) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 79791760605869320014209030) (lf 102263909990407) (lf 107764488110128) (lf 79791760605869320014209030)) (node (lf 837765199746654346) (lf 7822284272944942678060) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 74772159791112) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 17249067231) (lf 891813890684928012) (lf 17249067231) (lf 17249067231))) (node (node (lf 101715631349897) (lf 123154362876000) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526433) (lf 7379562422871689527354) (lf 12953526433) (lf 12953526433)) (node (lf 53332689952801) (lf 137999850012710) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 7231862349700968775702) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3375461) (lf 6272640672762163413028) (lf 1335431)) (node (lf 8338730055520019054755) (lf 14227767336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 954875278302806092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941733) (lf 675614716265152520) (lf 1941733) (lf 1941733))) (node (node (lf 5167751181) (lf 1026904286984699928) (lf 111063023091786) (lf 5167751181)) (node (lf 103915460010125) (lf 8412670155297269645356) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1103475376321282056) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 8191264170624869285896) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 17046683659) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1130494776270176282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621706) (lf 10200875032) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161584323) (lf 8043681241621995257920) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 134703730999344) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7453376400973216923670) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 56628003282983) (lf 1144024264971190312) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 9371981929517390020684) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712428351662) (lf 7231844327605877866504) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 647199) (lf 112159514787880) (lf 647199) (lf 647199)) (node (lf 1433771) (lf 109963377180726) (lf 1433771) (lf 1433771)) (node (lf 14832803989) (lf 1103463281961631756) (lf 14832803989) (lf 14832803989)) (node (lf 1040507) (lf 666609716033650700) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 1035933476472012864) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 761933) (lf 1130496975696117792) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 828753600833699860) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943860034904068) (lf 9371900858127027437632) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 107760394567748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 7305649328194964455450) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3391869) (lf 1071957877524906022) (lf 73735)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 9371954915616207143002) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 94567328989228) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 125356808634426) (lf 12282388643) (lf 12282388643)) (node (lf 2040021) (lf 1130493676355878932) (lf 2040021) (lf 2040021)) (node (lf 2105565) (lf 828750301761896460) (lf 2105565) (lf 2105565))) (node (node (lf 1261025489527668744) (lf 1008922873824018516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17114292399) (lf 7822320307239519846454) (lf 17114292399) (lf 17114292399)) (node (lf 15101321435) (lf 1130512369127571492) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 7453376399873705295892) (lf 3293463) (lf 3293463))) (node (node (lf 6509830169) (lf 8265042148516679974936) (lf 6509830169) (lf 6509830169)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 909811792493494298) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 891813892027105312) (lf 286731)) (node (lf 2885984291) (lf 954857684640038952) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 9371954905720602493000) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609034) (lf 666607517010395144) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 900803497552822404) (lf 123154362793995) (lf 909834881834975280) (lf 900803497552822404)) (node (lf 26941055131685) (lf 7822320301741961707564) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1130484879457419272) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 891813890416492552) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 15301927012) (lf 3422740499) (lf 3422740499)) (node (lf 16577388711) (lf 126457259802696) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608357357961290) (lf 1130512368188047382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114718431) (lf 891789697402585100) (lf 17114718431) (lf 17114718431))) (node (node (lf 6789122479188201341064) (lf 1117015862219309152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197695649) (lf 8265042167208377647162) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401323032608) (lf 138001058709546) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 747680006884605974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3506533) (lf 747687703466000420) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 15435874344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 8486484170782192386124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 6125012661583527231496) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 1143997877296545816) (lf 999906875724660804) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8412724198492798189612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 134702523547656) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 8781650052977196253192) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 954863185889493046) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414197357163397146) (lf 14227947604) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 9224362949183415074970) (lf 138001058578458) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 2214813709) (lf 6862963498122637312024) (lf 2214813709) (lf 2214813709)) (node (lf 15235342531) (lf 9150485886046581620800) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 138003608223792) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 8191264178321450680342) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 828755801064947750) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1026937269984591912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 8486484175180238897236) (lf 59928820162573) (lf 59928820162573)) (node (lf 974965) (lf 8191075019440519381000) (lf 974965) (lf 974965))) (node (node (lf 1187975) (lf 126452897726504) (lf 1187975) (lf 1187975)) (node (lf 1958063) (lf 123157516910646) (lf 1958063) (lf 1958063)) (node (lf 1728711) (lf 1130491476795719692) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 7305586270103599759372) (lf 2089211) (lf 2089211))) (node (node (lf 100615582834835) (lf 954873081225707592) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953542839) (lf 136354743648356) (lf 12953542839) (lf 12953542839)) (node (lf 15101305045) (lf 101165808181280) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7305676346494193844244) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 10201415704) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 9371927879724791709760) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 134703462613062) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 828755800259641370) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3506557) (lf 7453376409769309945894) (lf 1122439)) (node (lf 1333088032240467976) (lf 119858310889516) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695823) (lf 1144034160576118874) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8191102041038283653128) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 12483354682) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 139650460008506) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843353) (lf 101165002874900) (lf 1843353) (lf 1843353)) (node (lf 2007229) (lf 6272631652368769122316) (lf 2007229) (lf 2007229))) (node (node (lf 88520954929289) (lf 1035944471588290644) (lf 88520954929289) (lf 88520954929289)) (node (lf 864793395251757214) (lf 8486403093894271664182) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15101321375) (lf 1103475378334548006) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 8191264177221939052564) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919787536) (lf 918817893981454360) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56629748359235) (lf 9150503904843137646664) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 828739306377019400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440973) (lf 828752502127362080) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 7305793446681575456800) (lf 548899)) (node (lf 11476967587) (lf 94565113888808) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 1035937872572366920) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176132714901618730) (lf 5903633718300100444168) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 221195) (lf 10200743943) (lf 122052099571760) (lf 221195)) (node (lf 59926403964941) (lf 7822338316140471222316) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553310987325458780586000) (lf 720650715021967368) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 1071957875511640072) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 15435874315) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 116561923440716) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825607806998102042) (lf 1130525562327777302) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067233) (lf 7453160227091591118868) (lf 17249067233) (lf 17249067233))) (node (node (lf 6107127827) (lf 1144039658134208523) (lf 6107127827) (lf 6107127827)) (node (lf 5033730115) (lf 9150503897146556252218) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 1130514568553513002) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 82468741185558) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 882795691481890852) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 981886979388424232) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 8412724216084984234060) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291503) (lf 7453178234893030866952) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046280383705464964) (lf 1105960) (lf 999907975236288582) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1026915280154820652) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1103490769484300296) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 6051198665889813790732) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 116558434312338) (lf 1026920777309929483) (lf 116558434312338) (lf 116558434312338)) (node (lf 12685107355) (lf 125358956118106) (lf 12685107355) (lf 12685107355)) (node (lf 6241869909) (lf 1130514567479771162) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 7305631310497920057364) (lf 3449251) (lf 3449251))) (node (node (lf 6241394709) (lf 8264916047727113371672) (lf 6241394709) (lf 6241394709)) (node (lf 1613893) (lf 8412634137495366893632) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 138002266783818) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391803) (lf 6272613645666841002010) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 101166210220070) (lf 10000375941)) (node (lf 127005875298467) (lf 119853881704488) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 9150593983432754987092) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 828752500516749320) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 11543863340) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 136351656640566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826967) (lf 1103490769752735756) (lf 1826967) (lf 1826967)) (node (lf 893021) (lf 6272586616372495335436) (lf 893021) (lf 893021))) (node (node (lf 12282159251) (lf 1144024265575612488) (lf 12282159251) (lf 12282159251)) (node (lf 12953510063) (lf 139653412798566) (lf 12953510063) (lf 12953510063)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 81369229557780) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 7379535382582227583000) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 9371954901322555981888) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 138002265931850) (lf 16040911075) (lf 16040911075)) (node (lf 3227975) (lf 891797393312710682) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3408255) (lf 101166478655530) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 11543593004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1144037459111002208) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7231889363602151653384) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 12885426187) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759362289702) (lf 119859653066816) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101239497) (lf 134700107169812) (lf 15101239497) (lf 15101239497)) (node (lf 9445858999802391134396) (lf 7305658327697637818380) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10268893321) (lf 1008926172627337306) (lf 10268893321) (lf 10268893321)) (node (lf 1144019870683611294) (lf 9150503894947532996662) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 17114587355) (lf 101166210785318) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 693636811356061718) (lf 3473693) (lf 3473693))) (node (node (lf 106113677861009) (lf 8412724187497681911832) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736542807803314182) (lf 8412670170690432434248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892553) (lf 630578719991365640) (lf 1892553) (lf 1892553)) (node (lf 3211601) (lf 738678305187987488) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8191246169420499304480) (lf 1204357)) (node (lf 12013854883) (lf 12482723880) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 8043735291414593568844) (lf 13490495625) (lf 13490495625)) (node (lf 7315742765) (lf 828744803935240200) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 918817895927611416) (lf 1071964475802632260) (lf 1269899)) (node (lf 103915460059301) (lf 918828889097732140) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 8781532959386884407304) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780440) (lf 126457528238156) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733373595) (lf 720660611029270554) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105569) (lf 6051225691885624573972) (lf 2105569) (lf 2105569))) (node (node (lf 120409073901723) (lf 136348770959466) (lf 120409073901723) (lf 120409073901723)) (node (lf 5570650179) (lf 1026922976736215098) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 16443179056) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 999900282413105174) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 891813892295540772) (lf 2483101701)) (node (lf 125355869642884) (lf 918844280247222312) (lf 125355869642884) (lf 125355869642884)) (node (lf 981896882577490058) (lf 9371954907919625748556) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911055) (lf 6051252706886319079432) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 109960223064104) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1144008871808679980) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509764628) (lf 134699301863432) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018041) (lf 828743704692031500) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 1237015) (lf 1237015)) (node (lf 12550824091) (lf 139652607492186) (lf 12550824091) (lf 12550824091)) (node (lf 6510321741) (lf 738678307671015456) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 738671705970737172) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873855746060) (lf 105563317338136) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 55531042054213) (lf 8043735284817523802176) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789605) (lf 138003608961118) (lf 15369789605) (lf 15369789605)) (node (lf 3375425) (lf 8191075029336124031002) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 891813892429758502) (lf 13221666949)) (node (lf 1035927981061849222) (lf 136347495776296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 9372062998708729348180) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 8191093033839028895752) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 918828891312324652) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 112162668904506) (lf 1466419) (lf 1466419)) (node (lf 14966907031) (lf 1103466581033435156) (lf 14966907031) (lf 14966907031)) (node (lf 2056413) (lf 7453178237092054122508) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768341) (lf 1026932871938015243) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114341535) (lf 7379535399074901999670) (lf 17114341535) (lf 17114341535)) (node (lf 69825364451359) (lf 134702523777060) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 999900282278887444) (lf 3162391) (lf 3162391))) (node (node (lf 1826975) (lf 9150449835259330035736) (lf 1826975) (lf 1826975)) (node (lf 125908377182341) (lf 1116998268758081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 7305793443383040573466) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 7453367404769078444074) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 8264979109117012951084) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1144040757645885542) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8191120055436793167880) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 14228185172) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 12885770304) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711852185) (lf 1130493676490096662) (lf 16711852185) (lf 16711852185)) (node (lf 1720444884832141422) (lf 7453250294686092181516) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780629) (lf 1144034161448697946) (lf 10805780629) (lf 10805780629)) (node (lf 21475368992) (lf 9150593966940080570422) (lf 21475368992) (lf 21475368992)) (node (lf 17114587295) (lf 1103490771497566246) (lf 17114587295) (lf 17114587295)) (node (lf 3277089) (lf 7453205264187376533526) (lf 3277089) (lf 3277089))) (node (node (lf 864779649745617040) (lf 9371954879332323426328) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503843527) (lf 9371900862525073948744) (lf 15503843527) (lf 15503843527)) (node (lf 16711983305) (lf 5903624711100845686792) (lf 16711983305) (lf 16711983305)) (node (lf 3375445) (lf 7305658338692754096160) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 891800691847594016) (lf 286725)) (node (lf 1008911880453030032) (lf 837764092583575592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120453641) (lf 9371927884122838220872) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173291) (lf 7231790284410349322248) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 684626317392527492) (lf 112159246352395) (lf 108863999754288) (lf 684626317392527492)) (node (lf 837764100167843978) (lf 8265006130714777223212) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 666607519493423112) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 999873890375565320) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 12282388647) (lf 119860189937736) (lf 12282388647) (lf 12282388647)) (node (lf 51133398212635) (lf 1103489670912180246) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388959) (lf 909828289194442764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805780617) (lf 123152416636939) (lf 10805780617) (lf 10805780617)) (node (lf 17248559289) (lf 7527172404258653405242) (lf 17248559289) (lf 17248559289)) (node (lf 53332555735073) (lf 1130525563401519142) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 738672807629848598) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3391845) (lf 828753601907441700) (lf 1597575)) (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 9150539935839179931724) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941709) (lf 8191029983444245594120) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 1035911486239457304) (lf 122058139484240) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 954857686116761644) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 2089207) (lf 8781559980984648679432) (lf 2089207) (lf 2089207))) (node (node (lf 5704425491) (lf 837769595577647158) (lf 5704425491) (lf 5704425491)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 765696606900404250) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 864774695634141208) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 8265042170506912530496) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 138002265882672) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 891795194960723990) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 882795692287361060) (lf 2483200005)) (node (lf 56628540153895) (lf 954875276826345512) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 1117004865827848268) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958125) (lf 7305631303900850290696) (lf 1958125) (lf 1958125))) (node (node (lf 647215) (lf 116557292929064) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 1130484879725854732) (lf 14295802005) (lf 14295802005)) (node (lf 1007723) (lf 8191020978444014092300) (lf 1007723) (lf 1007723))) (node (node (lf 10256632912558071889926) (lf 1116998269764829248) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107373) (lf 139653010145376) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 134700912214048) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 7305658332095684329492) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 8265123235300205346880) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 138001863278660) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3416479) (lf 7305793449980110340134) (lf 188423)) (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464460) (lf 9150612001129799385178) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056437) (lf 7305658325498614562824) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 126456320278586) (lf 12282388627) (lf 12282388627)) (node (lf 1745049) (lf 1130494775867523092) (lf 1745049) (lf 1745049)) (node (lf 2105533) (lf 7305631306099873546252) (lf 2105533) (lf 2105533))) (node (node (lf 88520954929301) (lf 1008922874092453972) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114292383) (lf 8043681236124437119030) (lf 17114292383) (lf 17114292383)) (node (lf 123710025195727) (lf 1130514568150859812) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 891794095449096212) (lf 3326231) (lf 3326231))) (node (node (lf 4362346513) (lf 900803495471939608) (lf 4362346513) (lf 4362346513)) (node (lf 8412670172895966150788) (lf 8412634141893413404744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 6124949611188743929864) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 6125057710773940551712) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 909828290536620064) (lf 548875)) (node (lf 3422855203) (lf 981879282806915112) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609002) (lf 8191020976244990836744) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 900803498022609030) (lf 126452897726475) (lf 107757508788272) (lf 900803498022609030)) (node (lf 26941055131661) (lf 8265042159511796252716) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 1103464381204840456) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 909828288926007304) (lf 2007253) (lf 2007253))) (node (node (lf 5570224147) (lf 15301640203) (lf 5570224147) (lf 5570224147)) (node (lf 16577388695) (lf 13422641224) (lf 16577388695) (lf 16577388695)) (node (lf 104576584825608357357961242) (lf 1130514567211335702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 675621311187435540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 1153027620096901280) (lf 8412616119798322495546) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15101321437) (lf 1103490771766001706) (lf 15101321437) (lf 15101321437)) (node (lf 3326247) (lf 7453250300183650320406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3539301) (lf 765702099828031524) (lf 1335443)) (node (lf 125905692565667) (lf 868392) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 981896876067078220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 828747002958528520) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 94560953106439) (lf 909835981749305414) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 8486511174787770613804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728659) (lf 138001058430984) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 5534689831825006821388) (lf 2023607) (lf 2023607))) (node (node (lf 117108257235077) (lf 981884783653765174) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 136353669906516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956382669815962) (lf 1130511268944838682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163))) (node (node (lf 6241394715) (lf 7084324427007554584600) (lf 6241394715) (lf 6241394715)) (node (lf 14161633475) (lf 9371846814931498893376) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 999881586957221910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7231889380094826070054) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1117009263874179112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 9150566961834990714964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 8781370829800298774536) (lf 958547) (lf 958547))) (node (node (lf 1302673) (lf 9329000488) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 125356540198966) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728663) (lf 1130494775330652172) (lf 1728663) (lf 1728663)) (node (lf 2056411) (lf 675616915288408076) (lf 2056411) (lf 2056411))) (node (node (lf 10268893331) (lf 109960223342664) (lf 10268893331) (lf 10268893331)) (node (lf 12953542831) (lf 139653278580836) (lf 12953542831) (lf 12953542831)) (node (lf 15101305037) (lf 1103490771094913056) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 8412724209487914467392) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427854647335) (lf 1130525565549002822) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342661) (lf 7305676349792728727578) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3539325) (lf 891803991053746214) (lf 1237127)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 9150612004428334268512) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 8781397851398063046664) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 12482723851) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 138001058529300) (lf 2040009) (lf 2040009)) (node (lf 1941725) (lf 828752500785184780) (lf 1941725) (lf 1941725))) (node (node (lf 101715631349911) (lf 116557293109332) (lf 101715631349911) (lf 101715631349911)) (node (lf 1144019870952112302) (lf 9150485880549023481910) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 140202833862863) (lf 1130496976098770982) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 999880487445594132) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910169) (lf 9150503878454858579992) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630151028807) (lf 9371864833728054919240) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 7231862355198526914592) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7453367399271520305184) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 9371981927318366765128) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 6051207670890045292552) (lf 1941613) (lf 1941613))) (node (node (lf 352267) (lf 10201653272) (lf 891820490707484740) (lf 352267)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 1103469878763061256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 7453367386077380771848) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1106026) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 119860458373196) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350219) (lf 1130534358420930582) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067201) (lf 675621313334919188) (lf 17249067201) (lf 17249067201))) (node (node (lf 6107389979) (lf 126452897759334) (lf 6107389979) (lf 6107389979)) (node (lf 5033746499) (lf 8265096210403906191418) (lf 5033746499) (lf 5033746499)) (node (lf 17248821409) (lf 134701583564842) (lf 17248821409) (lf 17248821409)) (node (lf 3195179) (lf 882806692101259286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3359083) (lf 891802890870849572) (lf 1089541)) (node (lf 1026915284114751620) (lf 1116994970222805032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 8486511192379956658252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 693629114774667272) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828891648401546) (lf 1138728) (lf 999910174259544138) (lf 918828891648401546)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879364) (lf 1130512367248523272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 6124985642184786214924) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954846693886673028) (lf 100064887128118) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 126458467762266) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 137999044706330) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 7453205263087864905748) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873855795220) (lf 8412490000317058220056) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 55531042021443) (lf 8486421113790339317824) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 16443179088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 828750302701420570) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 891803990382477350) (lf 11074117765)) (node (lf 127005875364007) (lf 1117012562409111592) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 9371954912317672259668) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 7231862342004387381256) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 819749699509993516) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 139650191573046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2023623) (lf 134699570298892) (lf 2023623) (lf 2023623)) (node (lf 1711434936395595868) (lf 693631311650439180) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282224791) (lf 954875280517398604) (lf 12282224791) (lf 12282224791)) (node (lf 12953510047) (lf 16643981418) (lf 12953510047) (lf 12953510047)) (node (lf 69825498701915) (lf 1130494776941264932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 882806691967041556) (lf 3260687) (lf 3260687))) (node (node (lf 1302683) (lf 7379562404179991855128) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 8486529200181396406336) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 1130525565817438282) (lf 15504007367) (lf 15504007367)) (node (lf 3260743) (lf 891813891624452122) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 891806189405732906) (lf 40133852209157)) (node (lf 90068884478223274941366282) (lf 136350985551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 9372063005305799114848) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 7305676339897124077576) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 12886040640) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362289686) (lf 123158187999296) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16711950549) (lf 81372115501076) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 1026940568519524363) (lf 12416393367) (lf 12416393367)) (node (lf 1144016572148727966) (lf 954863183674900534) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 14967070879) (lf 134702523793446) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 720658406972850198) (lf 3490077) (lf 3490077))) (node (node (lf 123705863905425) (lf 8486511163792654336024) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106405347334) (lf 8486457146985404858440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16711999689) (lf 8781280757807751200776) (lf 16711999689) (lf 16711999689)) (node (lf 3244369) (lf 8191093047033168429088) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 909815091028377632) (lf 1335429)) (node (lf 15235080355) (lf 12885426216) (lf 15235080355) (lf 15235080355)) (node (lf 1646729) (lf 8265096220299510841420) (lf 1646729) (lf 1646729)) (node (lf 7315693645) (lf 7231799291609604079624) (lf 7315693645) (lf 7315693645))) (node (node (lf 1400971) (lf 954846692946640920) (lf 108863999836230) (lf 1400971)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1130493675550572552) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 7453376393276635529224) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 13691076684) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066955) (lf 1130491477735243802) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105537) (lf 6125012668180596998164) (lf 2105537) (lf 2105537))) (node (node (lf 120409073868947) (lf 139646433312779) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644392003) (lf 1116994970223198266) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 134703328297008) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 909828290805055524) (lf 4630585349)) (node (lf 1368103) (lf 954873077803057192) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1026932872340865100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 6125039683181291503624) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 109955994943499) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 9372062976718496792620) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 137997836746760) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 7231790286609372577804) (lf 17249018041) (lf 17249018041))) (node (node (lf 30238247673875) (lf 1144016569262653498) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550758555) (lf 125359358771296) (lf 12550758555) (lf 12550758555)) (node (lf 794717) (lf 1103472079396962336) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 828752501322055700) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8265096213702441074752) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 1103490773510832196) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 6272631660065350516762) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 909828290939273254) (lf 13221798021)) (node (lf 1035927981531652230) (lf 1144050653250650152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 8486511200076538052698) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 6272640657369000624136) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 981879286095626284) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568218308758) (lf 1130488178797658132) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056381) (lf 6051252709085342334988) (lf 2056381) (lf 2056381))) (node (node (lf 13745439023113) (lf 112159515033676) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550856879) (lf 7379562420672666271798) (lf 12550856879) (lf 12550856879)) (node (lf 12913153249393756454942) (lf 101166076616740) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 7305793440084505690132) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 9371810764144247308312) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 9372062987713613070400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 5534653800828964536328) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 882790194729222170) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943604235) (lf 7453376411968333201450) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 837764095804915756) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1144050653250650218) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 101164196954120) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 14227767307) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 136352327729216) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101141145) (lf 1130494776001740822) (lf 15101141145) (lf 15101141145)) (node (lf 1720444884832141406) (lf 101164465389580) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 101715094446217) (lf 1026943869403299936) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926222913568) (lf 8486529194683838267446) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 1130512369261789222) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 720658409120333846) (lf 3178789) (lf 3178789))) (node (node (lf 1008894837821472912) (lf 9150611964845915668504) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 8265123239698251857992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040009) (lf 6051198663690790535176) (lf 2040009) (lf 2040009)) (node (lf 3391829) (lf 7453232291282698944544) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 87966299324448) (lf 548869)) (node (lf 1335331) (lf 900814488306286632) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 8486511190180933402696) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 7305577260705321746440) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7379382255801213173892) (lf 116557292929035) (lf 12348686384) (lf 7379382255801213173892)) (node (lf 837765199679471754) (lf 864785693569187884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 1103463281693196296) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 1071931485487235080) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 15033171979) (lf 1812111379) (lf 1812111379)) (node (lf 12282388631) (lf 123158724870216) (lf 12282388631) (lf 12282388631)) (node (lf 52232909840411) (lf 1130511268676403222) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783983) (lf 101164465651724) (lf 17114783983) (lf 17114783983))) (node (node (lf 12416458905) (lf 123154631311456) (lf 12416458905) (lf 12416458905)) (node (lf 17248559265) (lf 7822320309438543102010) (lf 17248559265) (lf 17248559265)) (node (lf 1585320401457348688) (lf 134701583302698) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3424613) (lf 7231871364596804927524) (lf 1204363)) (node (lf 55528088969251) (lf 15033172008) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 9371900864724097204300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 8781325793804024987656) (lf 1941677) (lf 1941677))) (node (node (lf 95117487743109) (lf 83571944275992) (lf 8191246189211708604484) (lf 95117487743109)) (node (lf 846771849111306380) (lf 8265123224305089069100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 134699301601288) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 999873890375827464) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704458261) (lf 918834388870463542) (lf 5704458261) (lf 5704458261)) (node (lf 1414197357163462698) (lf 125358553464916) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 9224371956933029675162) (lf 1130496975293464602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 693635711844433940) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 1008889885857480728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 8412616123096857378880) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 16442327088) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8191246163922941165590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 891802891542118436) (lf 4630683653)) (node (lf 56628540137507) (lf 1026932871938015272) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 1144026463994724428) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105583) (lf 7453205256490795139080) (lf 2105583) (lf 2105583))) (node (node (lf 81605370723245044590002182) (lf 119856096297000) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433767) (lf 116560447045686) (lf 1433767) (lf 1433767)) (node (lf 9003002017000365523092) (lf 1103466580496564236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 8781316788803793485836) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856673923078) (lf 1144019867529101376) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559213) (lf 126459138850916) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 101165808132128) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 747678907372978196) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 8412697187890150195264) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 1130525565414785092) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 7305658335394219212826) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3441021) (lf 7453367402570055188518) (lf 319495)) (node (lf 26940786647049) (lf 112161729380396) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 9150621008329054142554) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 7453232278088559411208) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1144008872681259052) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 12483117114) (lf 12550824099) (lf 12550824099)) (node (lf 1843401) (lf 1130496974890811412) (lf 1843401) (lf 1843401)) (node (lf 2007277) (lf 7453205258689818394636) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462613) (lf 1026937272333533268) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114259631) (lf 8265042165009354391606) (lf 17114259631) (lf 17114259631)) (node (lf 140202833862875) (lf 134701180911652) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 8191246162823429537812) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 9371846792941266337816) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172896167501956) (lf 8486421118188385828936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 6272523563778688778248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 6272631663363885400096) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 101165807829024) (lf 286739)) (node (lf 2886000675) (lf 1008900880973791272) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 1026930673317609544) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 8781316786604770230280) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 83571943735320) (lf 108857020432432) (lf 1138699)) (node (lf 59926672416811) (lf 900814490588217388) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 101164197216264) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 136352864600136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 134700241387542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067257) (lf 828744804740546580) (lf 17249067257) (lf 17249067257))) (node (node (lf 6107160603) (lf 1144037459110920203) (lf 6107160603) (lf 6107160603)) (node (lf 1597507) (lf 9150485882748046737466) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 1130512369530224682) (lf 17248821471) (lf 17248821471)) (node (lf 3457321) (lf 765694405394120726) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3408231) (lf 828755800930730020) (lf 1597587)) (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 9150566957436944203852) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7231817306008113594376) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 94560953106443) (lf 8191264204709729747014) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1008900881645305900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1103489669972656136) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 83572884127876) (lf 1008906381149601846) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107379) (lf 139652204838996) (lf 12685107379) (lf 12685107379)) (node (lf 1810525) (lf 1103490770692259866) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 720657307461222420) (lf 3326211) (lf 3326211))) (node (node (lf 1812111373) (lf 7527046284777389129752) (lf 1812111373) (lf 1812111373)) (node (lf 15235375299) (lf 8043699256020504772672) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426180) (lf 134703463465030) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 6051252716781923729434) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 7305676356389798494246) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 1144030862041055272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 8412724220483030745172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958515) (lf 6125057697579801018376) (lf 958515) (lf 958515))) (node (node (lf 1433745) (lf 136348502523944) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 126456051843126) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827015) (lf 1130496974353940492) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 6051225687487578062860) (lf 2056379) (lf 2056379))) (node (node (lf 10671562903) (lf 1117002667811340360) (lf 10671562903) (lf 10671562903)) (node (lf 12953542815) (lf 15435907174) (lf 12953542815) (lf 12953542815)) (node (lf 14832804045) (lf 1130514567882424352) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 101165002260500) (lf 3162383) (lf 3162383))) (node (node (lf 1319071) (lf 139648178307096) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 1008911876761583680) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219110) (lf 1130534361642156102) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 7453250302382673575962) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3359103) (lf 909818389563260966) (lf 1368199)) (node (lf 32438613270563) (lf 125355869110316) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 765686706665242632) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 12483387450) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 112163071557696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1646745) (lf 1103490770289606676) (lf 1646745) (lf 1646745)) (node (lf 1941693) (lf 738667310071709708) (lf 1941693) (lf 1941693))) (node (node (lf 10805780631) (lf 116557561544788) (lf 10805780631) (lf 10805780631)) (node (lf 1144019870952112286) (lf 9371846809433940754486) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 140202833862815) (lf 134701314867238) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773))) (node (node (lf 123705863954585) (lf 9371900836136794882072) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027628456416746422278) (lf 8043735289215570313288) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16711999717) (lf 7305541231908302716936) (lf 16711999717) (lf 16711999717)) (node (lf 3490125) (lf 7305649331493499338784) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 882793493264105504) (lf 1106053)) (node (lf 15235063971) (lf 1144008871808172072) (lf 15235063971) (lf 15235063971)) (node (lf 1646789) (lf 1117002666804592712) (lf 1646789) (lf 1646789)) (node (lf 7315742821) (lf 6124994647185017716744) (lf 7315742821) (lf 7315742821))) (node (node (lf 614411) (lf 864774700399067160) (lf 909834889216999492) (lf 614411)) (node (lf 11068532859376786292772) (lf 8265060173910305767468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502292496) (lf 720650715424620552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 882780299124572168) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 868363) (lf 10403111059) (lf 10403111059)) (node (lf 105565532897432) (lf 123158993305676) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610379350171) (lf 720660610626617370) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105593) (lf 8191029990041315360788) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 126453166194790) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570617411) (lf 8486484160886587736122) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564941984) (lf 138000118448170) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 891813891356016662) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3391851) (lf 90165322580004) (lf 872488965)) (node (lf 125355399856260) (lf 1008911876090232872) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 1008918473831350348) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503584176538181550126) (lf 8191047997842755108872) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828891447050372) (lf 100064618266664) (lf 1071978764487606352) (lf 918828891447050372)) (node (lf 3288719399) (lf 9371972904725949218860) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 1103492968507588616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 25233924212) (lf 6272559594774731063308) (lf 25233924212) (lf 25233924212))) (node (node (lf 116558232961156) (lf 1026922976333217803) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 14630600794) (lf 103916399583387) (lf 103916399583387)) (node (lf 761947) (lf 1130525562596212762) (lf 761947) (lf 761947)) (node (lf 3547567) (lf 720657309608706068) (lf 3547567) (lf 3547567))) (node (node (lf 1279072873855795212) (lf 100065759117336) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 46734412161093) (lf 918839884214009920) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382180388) (lf 16845832272) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522875) (lf 7305631313796454940698) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 91264834207782) (lf 13221601413)) (node (lf 819750800901554310) (lf 1144034160575987752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7305649318299359805448) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 837764098019508268) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 105565599039546) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1630359) (lf 1130525561656688652) (lf 1630359) (lf 1630359)) (node (lf 2105595) (lf 828747003226963980) (lf 2105595) (lf 2105595))) (node (node (lf 6715326495144419672198) (lf 981896878281670732) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114341559) (lf 17046683754) (lf 17114341559) (lf 17114341559)) (node (lf 69825498701855) (lf 134701180649508) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 8412580072309605793816) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 9150611986836148224064) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 1130534361910591562) (lf 15504007335) (lf 15504007335)) (node (lf 3293511) (lf 909828290133966874) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 891813892698193962) (lf 40134926016521)) (node (lf 90068884532267570048622602) (lf 139649520484396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1117018059967381604) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 7453250292487068925960) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 13422878792) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 125357211287616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101239449) (lf 1130488178931875862) (lf 15101239449) (lf 15101239449)) (node (lf 69826975227999) (lf 747674509326467084) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88520954912905) (lf 1035947770123173978) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 8486484158687564480566) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 101166210834470) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 828750302432985110) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454617) (lf 1008889886529028120) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106338197510) (lf 954873079279550536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040037) (lf 5534689829625983565832) (lf 2040037) (lf 2040037)) (node (lf 3260753) (lf 747685502295261216) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 999887084515360800) (lf 1597573)) (node (lf 12013887651) (lf 13422362664) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8412670172889455689804) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 7305586267904576503816) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 981868290710913048) (lf 999907981276201030) (lf 1663115)) (node (lf 103915460059277) (lf 9371864818334892130348) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933395) (lf 1103473177297993736) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 8191246156226359771144) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 136353133035596) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066907) (lf 1103472078994309146) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248821441) (lf 6272586620770541846548) (lf 17248821441) (lf 17248821441))) (node (node (lf 837756402512576650) (lf 139647305891946) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 134703462531120) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7453367393773962166294) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 101166076264484) (lf 1409392645)) (node (lf 30239321546787) (lf 1026930672914726952) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 720650710391455752) (lf 17114718415) (lf 17114718415))) (node (node (lf 385035) (lf 109960491499560) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 1130525561388253192) (lf 14295916693) (lf 14295916693)) (node (lf 2039993) (lf 7305577262904345001996) (lf 2039993) (lf 2039993))) (node (node (lf 30238650343447) (lf 900825487919087680) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816351084699) (lf 126458870415456) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 1130494776672829472) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 7305649324896429572116) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 112160387203096) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 8486457142587358347328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 107759991914564) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 738675004505620506) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 101166210482214) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464516) (lf 1008926170412744794) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 747672308155727880) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 1026915279751708683) (lf 1433759) (lf 1433759)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (node (lf 1843413) (lf 1130491477332590612) (lf 1843413) (lf 1843413)) (node (lf 2105589) (lf 6125039685380314759180) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 1117004867103031372) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550856863) (lf 8412580088802280210486) (lf 12550856863) (lf 12550856863)) (node (lf 12913288357932668928030) (lf 138001058660388) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227927) (lf 7453367392674450538516) (lf 3227927) (lf 3227927))) (node (node (lf 4362346527) (lf 7527172385566955733016) (lf 4362346527) (lf 4362346527)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 5682227753418909384712) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 7453376403172240179226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605864921497911300) (lf 9060024331) (lf 891806190077001770) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 7379562415175108132908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 137998776573974) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 882780298319101960) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 14630838362) (lf 10805715081) (lf 10805715081)) (node (lf 12416639143) (lf 139650862661696) (lf 12416639143) (lf 12416639143)) (node (lf 16711950489) (lf 1130496975025029142) (lf 16711950489) (lf 16711950489)) (node (lf 1720444884832075870) (lf 891789696731316236) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10268876937) (lf 1026943867054456843) (lf 10268876937) (lf 10268876937)) (node (lf 12953559225) (lf 9371981917422762115126) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453079192) (lf 9371981900930087698456) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 8412697192288196706376) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 6124985639985762959368) (lf 136354878750920) (lf 136354878750920)) (node (lf 3424597) (lf 747685504442744864) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p40964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475211ed15f0596463c3d19209056e08f4033917f0d9a1b2c0168027005e22bc06680e10c8610f42e281d5015e46fc1188cdf199e1b345068a1323ce10948ee48af805e009c016915f0596463c3d19209056e08f4033917f0d9a1b2c367837106ee08c466f8a0d142622bc8b8846b084a190c21e85c523ba364a904d15f0596463c36686cb0d9e06f41ba8301034647ba903c30102ad48160358171060245a404251efa3de33dc0df8cf8a40709d406391910f291e4e42e8792a403013c88c51ff8d9a364c88b8d8ea3fb027416186cf05060a1c1448207235147268e49172a3f721343c34cdf84c2099464e4ccb8036012c02691891996337c0d78d1ca3f3213439f51f78d9a32e488b8cb4a3db019c13291ec99cb06a4672418381ce03d40788d3f194201ac0c151f580ca050a8f9cd7f222e35f2394c0650e51060e07880eb1942060c66647b190e21ec28f8c0e106e91e8e07a80f119311d263d18748a3df07040e28d1c8f471e8c16951ed807201ea8f5c6cf0d9619e433681cf231e0c3c1ba51e990be1d228f3d16f05a5434e17691728e73198436a90d310891bf639c86fca3cb1a0c39c9148a3c70254033820f23aa09d43c291e190be1e528e4d1c90f0d477e03391d4a3bb35fc65c91d501e2444a8e0c74f10ba1d1a8dbc05701651e0e075829505a51cc604c91b68e5b1f6406387310eb11c8e3c1878b0e461cb439d87d72381476e3a980c6a383470403f51d9909a1f4a8ebc1d9034e1b3c365837106ea0ddc17682d70f421c8c3a78783018e093c0cb8d22a3ab083c12651d38dba1b5c36786cb0cf219b4187838d06d9474603386cf049645cc1038d8905860a1a0d3c09b034d473e03d8003028147363a487a390be1e8a667cccf1a4e06ac6a151cba396031a8e3d1c7018d1d7e426875ea3971d7c8e4c84d0ea5471e3aa910502811ca606387530e521d7c0a442d5818e1d5c16a87a78e5a1e9a8e2d1c31a6e072467b51c3838a071c68951c1800e0fc28dfc093012a349a8dec0f901e232f28ddc63114e146e604c8dd68eb721743ad51b7809602ba8dac6090a0e294a8c6c065231946ce032803b01de057c8d8c07b22db031c8b6873aa35f0b1c03782ff04ad1db641e876ca35b0bb41bb91a2a357444416851a9856e019c36786cb018e45c43a983770e520db43c382ed049546068c08782a34f07140a051a5858e0c3a8d1c2d12222092a8d0c85d0f05467e03580848ed7217c3b5519d8dba1b6436782ad23370ac404e82c32333084c143519790ba1f3a8cac46f00d2071c8c9c0c70ea61ca43e983eea323217c3a8516b8cf219b4036806f061e45aa8c7c6cf0d96073c1c18370a31b04248c5c0c70ea61ca43af8142a31307548aa518780ce057c132814104961d863b0883d0f1146160a0807b23071d6c8c0c85d0e7545fe3679177813a45da87bc09f21ed45f6396878a8307060c0258084a2f721cc41bc865106d45e63c580c70e5a1d5a0d3c6cf0d9a069a8bbc2c3050508ce119801d047545d636786cd0347026c0d15173841e092a0d3c117034d45c6168916f818e1e848b6c85d0e9d375e02980ae9b9f373c88b8dd6a2d71b3c36580d901b60dd28b4c6cf0d96459e06680cf06e9459603782c70422095a8b1c06b011545862628134a2bf1b6436b8648a2bb1a448a886faa2b7007c0188230a2b31a5c8abc6fb0e7321bc39c886190c21b528aac6cf0d9a431604d81a686df1a44862436d86de037c1b647af81c20dc239bc7370f5d454e10d821d0d0145464378739109e1ac289dc53d2275453e0a8830ea29b1a4c358514b832a06d28a4c691227944c689887b08e67214c39987bf06f11cd640f8735228f1f041bd5145842e00ca8a1c6990df91eae43887aaa2831ff4432881aa27f079c1bd513d8d861bf289dc1e30b1144e631286f29093212433051378ee21ffe42a87fe8ecf1cd43b351358ff6201e4388806a267201c898c871109d44be286912d8cc2202c42a8848a257449c34051298c8a1bca893c02d005e16aa892c2c10501448e2a7862907aa117a890c587223f214c42a881ca23b006c01783dea2370854109910e8537084c14d827ea23301ac20e808aa1b70e9c86d5117813e12041d3843c82cb0594087812ea22b04bc0168236a2270b4c888c78310ba1e821a0c6cf068a0d02887c6cf06814436365871522170d1c379510981a203840fe51078faa441641e8760a20701c4240910187fa43fe2ea85df0d0143f606b80dd006543ee34285b721f31b54413885510cd085e10a82170d0143de241843ca1eb1afc0c38500a1e7122c07250f18a9a1192877c46d092d43b607f81cd02d607f2875c0ff00d6060c04250e981fe01ac0c28419010d439e0bd85009023217440850e58a9a11a2102c0cb01b208020ffc205019a07fa871c0df04014386035841b0111437e3e790dd90ba1fc286dc09f090210d286cccb90a0e32fa86bc5350d8e108c30c90d58a161b5440390d390e22182868c6830d6616c4867c851104b2194412479d8daa1e744218868a19b19dc334862d2197153437945138d8e156428984790df14326363853508461442863c5310a19431635986fb2187213c860c87110dd42fe08f81a08d6f1a0c35b50bd8d061a5435a50bb894a129c01950b98d920b74193425f84320b0412f4269848a09a2358c6830d61) (q (ReplayFast.packedGroup 6 0x274162828700621b34242843c99f7024c0798405232933e63a991f900fd1d663ac80c699ef344c2838d0c99b31b346e7414380c6057c0a14a138bda08da0c1ca13030634e2216c609085931fe336867709b92f2e2c18db694a347e43fa45e78d96179a3c5c74f018d06b68af91c103b206b237bc5db1b410e762838bca847b0a2416941ad847a075467b81db1a26034c07086cd0d9e037c0d68cff050e00c421e8d0d0a0e33f41098cfb04c61b6c36b91eb19f234442cb858314a10e6e8bc824c835b08f40ed8d13235233f490381d519ee024c0de80e101be018c36582bb035a345432185c5073609343c588150eae031c0798d108737099468041ad847a33f415d81db1a2646a490381d519ee024c63f81bd01be018c36686c10d961b3c66c8d0d0a0e18246358b990dee0c948f58cf901de031c3a8885f0f2a1f8413a842b085a18841cd839d035a1ce266cd20703aa33dc04981bd01c2034c03186cd222e10e421e8d0b087e00bc00f838f0742172c683803d08060fc43e787d10fa6217442f884d0f8e1c943a983bf002a031c259810701de336467c8d0302f204c2903c0df01a61b3c103820f050e33fa127c24f240b444416b51f3830e1afc18d484790ca211c330423d83b6038406f86cb22be190c09d866d0cee08f28f7c181025d47760318263007601ea8ebd1f90f4947560af80ef04ca0adc8c251d3856e34a22f3c5e70c85473e2c18498a383038406f86cb235f1774321518580c646bc40a878b0496003c0029184a35f018c3a18763239d1e86063874f10ba1e8416b51a98d9a11dc23d8d0d222e342a8c8c015018e46443924799902a1e626acc6cf1ab236248ccc09d23311f2e42687caa313084c156516b821e444a86ec7b90fb143668e080c69baf1d440634db7818e126486e874e9b1702746664d1d842246ba673d1f90e9509ce04a8272942702140ea8a1299c71a0c6714cdd859e0df2666c6cf19cd284e8ba80848f6721943d94085999628b469480851922099468e8d2a810b362c6668cdd0dae1b64035804d010a033c50986489b17333466e81811a55357e3fc87b90e9934fe02c812e999b34a46658ccd1a5628b40c48c9104ca347269bc8530f7d33366668d2b1a431afc1904ccd999628b469589cb199a348469482611a3b0bfc6914ccd999a34aa673c21905820a1a359c6b319cb1b54428886510c51e3e421878e8d6b1a0c35a4ccb8d9e2b9c6658ad099c71a443594ccf90e6202643288089997332c6718b550d8233948a18ccf10e533963668b370aaa13a45a04ce38d321b0434186b310a2333e43287b3062933361c18d1d02b6058467b8c91009e4812665c6cb16ad28362f88b4e94171d7c3cb485390aa214a502c757018d26ae34186910d6b1ad424e853310a212dc3fec8650ff921be04d86cf10dd22c60ea837490df0a14141802d01be45520d3c1d3034d0c5616e8328862703f48dc419790e221bc8a441839a4e1824699408ba2be060c36e86790cda1b2c36b86cf05960c4c1ba8371071a0c5418781971af209841328d5f195a013c0b5808a915b43646484197a2fe0c4c33686790d960b2c367837503060c5418781a7237e08ec36b86dd06e20e341bb916b0d9a285c5028a0d116222b40cb864301ca171407381f923ae15f42ac81951a6d065e23584850916065c8b880f91bb2374c2838d34832f065c2ad8d36862b1b3c16586cb06260dd40c1916b22fe0c242ee864304b211ac245802d231246fc8e286cb0d9e0dd4184837106ee340c0328d8b1b6e0ad407c82d486270b2c0c1866d0d9619dc07081d903b6073c3218a0b23a508ee15a82b71ad9060e11d915f059626c418a918f140626ac189818305fe33f469f8d23142632840af8cce9427013404541838476457c18a8a0313560b2c8c789b123de45fc8df86cd0d961b3c1b6837506ee03840ed86430bba33f46b681831b0a019415a82d508f611dc8f94313859626c48c7866d0d961b3c33b831300de0bfc1ba825d03b6282e2f384dc93631b2c36781d906020dd24d5d15f05961b2c36781d523120dd4016801b05fe022c650823104ce3552398c0fb0e6126860889188862b08ec8af82cb231e1b2c33280e103aa07640ed8643062a26844d589b10356177469f49b18bba348a4d5c5dd1999268606680d31bad0c56336867709ba179c189cd3f19ca348a11dd15f04760c4c18a46658d961b3c8ea43158c5e29d434186c10d960dbc53b43138d961b3c18a831306d908ee11d920922be0b2c8c7917f0db6199433b808b0036013402780511996462488984c701ea26844d891bf04c226aa4d8cce302b633ea4d5d17f115e282c0938ce69343268413089aa811701ac3658085011603442f9864293571b3c4d586cd1362013c0ca8d20847748248af82cb231e45fc3d1823b003646248df91a92226284c457826519be326402a8059190606c464551a9a2be0b2c36586cf235108ee8af82cb0d961b3c11d91a9a35247561ba831106e146a6165866d0d9619dc07081d903b6190c11ec5db09b908ee11e823b222701b40ec9206847745fc11e9189237e457c165918f0f46482415b8067142622bc66f86bf04760c841bb85ed1a871b2c321846b05a9333e36686cf136206544d54a13994a350c67f826502be2682457c2cb056e019c365820f235211ac32185c52226) (ReplayFast.packedGroup 6 0x1b3c0c185e71a4d1d3e0d69175035a1e1c1b78753018a348c69482b70e9e457a3a9c1ad22ea1d4c0d687878d961b3c163837505fe0314695475399ae06b43a99175018a474c691475386de03146948d331a461d4c2368d348ea709940628d33012e06b403186cb0d9e031c8fe87530306349c42682cb0f0e434c1ba47a1891635923cad15f090a35923a7c6cd222e03140d68063090a33f46e3802f074245546968d291a62348c8df803d080603c4132807f0e7621743a780c708de34d2396c39523250dbe0d69174830703140c1424fa32e1cea11dc0c719ee1d3a0c7c063012e1cb413b40c599ae457c062823b049e11ac061818f01261b343678da91aca360c13288af146609c4529424f849e36a211dc23b22bd0b66031826505b1093e6cb82c3049d08ee11d80c5035a1b2c36782cb06ea0dbc15a879505da024c6c183091a2204240e287288f2b08ec1b782b50d8306b436586cf0bcf0b2c1ba82ed06e20ddc0318cfe86df0b2c11d80c5049f06b436586cf06ea0bb41b8837700c6365c04e8ccd22fe0a1c6c18289040e099415b91a2847703146d4419380b64582062c19308d60314237847308da336468a824e83271b5c36c8649032606b436586cf05960dd411d8d6505fe353a11dc36f0bce093c11d82b71a2635f22f3c1ad0d961b3c165837505da024c031848b091235f46e68265056e071c8fe80c72392363a1b7cda10912344c2f3824f0f4236220c9c6d70db219240c98405031e1b3436086cb0c5e0b2c32185f30bda17c46028bff18061a141b741938dae1b64324848b0326038c1f481ad0cda1b2c36786771a19064e36b86d90c92038c0d680630d961b3c24581930182071c6c28dab06e20dd4132837705da0b643ca8d9885b3038c06b86cf050e0a0c10382892345064e16c826d032608ec3d0c2bb1ae1064e16c81ad0d96038c367837505da12140498063018e1d4c42687870f42064c6bf47a18126018c6c942d98d9e038c0d686cb06e20ddc24280d7080a024c03187a1050e0a0c10982890fa61f3c15b8d550076099c03f873f109a1e9416c47cf81c6018c6b88da51ab20e5401d826300fe1cec42e87cf07dd1f4e07180d70d9e06b4365837106ee1e841418289090a018c0638753109a1f4c3c38d6d1a8645c42e2826504ee35fa6b6c1ad0d96038c367837505da035c6b88d5904c647423d0c0631b1235b415b82650f411d4606386f70ea1353e2448db08fc30e5421647d9857645ca3d4c7d10def217c3f04439813e10e21f9c063018e1d3c42e873b00fe00141cd418f99ae36cc1f986d70db219240c78db30d961ea415986430bb61bdc15b8d7c8f5336cc0c7824f835a018c36586cf05960dc41ba864306ee0bb42e285db0dee35f4132824e831f36cc0c783f39aca457a0c7d15f031e1b346d98dcf0fb211d41f984031a9e027c21e83a11b890fce6d9818f0596373c0d680630d961b3c32185c51b0636a46db837104ca0fcc1bb87a89b9f360c15b8da88fb3063c36581ad1b66018c36782cb06e2190c1bb85c51b6e360c6d483f704ca1ea63ec82d70f721ea26dbc38f072a371c6e9418f8d9a063c36581ad1b6615f42bf915f080a018c165846f0d96190c2e28db69b8f1b346ddc09f087936de1fa87cf10ba1fc424c4db3831e1b5c36c848b0c91364e0638753109a1f4c202839507dd345636584731a2a33626b4c4070925179e16485e69acb1b2c68a4d638afe43ba6a7c4051ba5345616491ae9a271b2c16285db0c85063e0c7915e9a17342c21e4d0d86ea0c2426e4d078b961d5a680c43f0929335e07880f31b512e4601b80a48eaf031c3ab8815107e18da0c9c06322e609946d2418f8d9a2e440c7809f222e121421c843d1b9a10fc1c783a11b8e100c6ec82cb08de03cc36586430b8a125486f8cfa831f0b2c5c88dd51bb211b407981ad00c61b2c3678193031e366466b80c123860dd41b882ed06120ddc6d58d8519ff09943ca4cd78d96190c2e28b911baa335c67f827788da018c1ca827699ff176c6e64cfb80c609de20283f0831f2e446ec80f30126018c367809d199a0a0c1438d850512084c6b482631b560adc0c791e683272e446ea8dd901ae03442448dcd072a10140c98d9904ee34048e14795a40a45ca13bc4051722375407981950126018c3ca846d04ed335e6ea846d01e6024c03187d3109a1d4c0638795856a36aa0c9c6cf1bb203cc0498063199a0a1c6c28207042635a4131803b00fe1cec42e87210326005213bc0c70e9e1d4442e885f0fe21e5424a843f0846110422182771b8e335c14491b697230b2c5c84cf999f2031a67bc85d0fe212525c8c195035a1b6c36686cb0dae1b6467d8d0d0c8633dc04f9117087210f40188025003e0e84072846901fa02ac2cb85ed0be608d46838b91080a100c6e24b918d961b3c5c88555171533de3658d0d0c8633ec28381c719fe33dc08481ad0d961b3c1ba82ed1b4a177415a8d7f23d6083c8c38d4e9a1b141c33686770912121467f84dc99f7141c0e380930d9a1b2c68686431a26027c67e843d1b2e47fc1c78cfb1b12177411d4d139ba6364c0798471013a33346bf8da504ca47f2686c0930d9e035c23584851ba6364c0798ccd050e35fc1098d6504c647f46d24d0b804a0392683cd631b42340e145808a9a0326c46dd4cff859626c46d94cfd8d9e))) (q (ReplayFast.packedGroup 6 0x21a8dbc40d07f946ce238878aa35f01b40ec80e4a35b1d143fc8498a18f06c476d4dd9809a431a3ccc2bb041e025403391db140a47ec3cc8dd8a35314c442251a78a9e1bca8d1c6bf0a0146561b9918785c2443a8bcc34f01c945d60ed90f2a2e70e441f7516b87460f8a8b0c30d060e1a02879c2cb21e544660ac9118a2bb10648b15155806208da8a1c217046d4496882872a854b0a9415186f2a22b1ec44304385870a0c82881c3850de535f66be873aa2030e7c1ef50e980620f8286fc78b0eb21cec86e807f21a7001c1f750c782fa467a85fcdb306d505e60bc81fa9dcf0a240594dd9849609e4176832306d5375619287389ba7085c11c4dcfa3f201fa6e6c489073e0ff26e2c04f233d36de1c181fa9b670b2c3864db184960bb418b4dab87220fc26d4c289015d36961c183169b431a943864d99821e055a155c1c5021247d2153c2ab0dde0a9a6cbc39f081a0f8a6c9c7f10925363e02a80fd054602ba6c4c70b05960dca35dc3850d7536162e083e29b07201c2854d7f86460ddc1b54d7d8eb6050a6b8c39f07c535b63af91f49ad31b546b2c7c306f50e8e1d283a30d0135660e3878a9a5701ec8c18d2a8d771aec18c470185961c041b94d558e261a942b4870c82ef03fc0bb8d4f809a467a6a1c867103e161a3c4c789220a052269ac15f1a5533ee08481489723071c8c641ad812206b21cdc06707351bf636186fc915b01c4880418f88ea063a391c0690e4521c60e091b290db0e9c881486b81e635a2434c471239d10b604b842c8fc3025c3f048658d864792431c059222905060e08140887b01ac21e42d980e20b620a1c1c10285217e0e091d490bb11bc67d485581222e42426c2bb23c50c56364831490930314456484380b208c2420c6c322b920fe361914280ff018c03f407b80c601ea040c063010101f6031807c8107018c04146138d8a184a307c6c50c1d184636286108c1b1b14306460b8d8a182a287c6c70a1d142e363850a8b671a142d945b58d0a16d2125c0670495029604880a484eb025413a4199812606621f8c06907e110a604b842887df01a41f743f780d20fda1fac06907e909460338250849b019c126414980ca05220a2c0650289051e0328146884f025c213442b812e10aa25dc687097512e634384b8896f1a1c25b4279812a09e237cc6c30df10c9e36483268a231b1c288450d8d8e143241ec6c7218d0cb6364832c86571b2419543298d920ca225ac68709691bee36186fa8dff1b0c37f45b78d0a16da2d7c6850b5d16c634285b0904f2154424482190aa209a3f4c86510c51f7e43287e88edf21943b74727909a1c9a3c0c84d0f011e2e42e878a8e43217439047c590ba1f7a3e1c7c50f851ede3e287b68f3f1f143cf47918f8a1e423bbc7c50eed1da63e28768903f208440f480d90422032401c82110051fbe41087ee8fbb20843ee477590421dd241dc843107520c642188308fdb210c3f647db90861f6a414c84310511cbe438872e906b21c441a47b98f72210240bc7b9102d1fe63dc87f88f9b1ee43e64815902a20fa409c83d10251dee41e877a8e4b217c39247c990be1f223bfc85f0efd1b5643686d490cf21ac36a486390c61b52425c8690da9211643386d48cc3212c330472f908a198200ac72f00291cae39580148e4f1c9c00a47258e4a0052390c721002934b61618351050d1f6603387d89a57042403291a69a5303ec025919e9a2b0274892429b813a0a6a21ac09f086902de04c80b681670264059425780de095a21bc09f086d10ee04f843a84b701bc12d425980de096212ec06f04b90a1e04e828684ff027413f4281813a0a02141c09d05050a1604e82848e1b1b2c38645278d9a149a294c6cd0a5114ae366852a8a4b1b3429243fd80e20ff20abc06d02ad021e0358086811b01ac04640b1813202c2057c099015d02d604c80b48b871a2c2e144c78d1a131a044c06b0111344e04d90be8343026c0d0419f8136067a0d2c09b034914b6366852c9a2303148fb416782ce45aa686c05121d1097e037825e998303146604cbf818a32fa65ec0c5197932e60628cb8996b031465a4cb1818a32c2654c0c5195132960628ca4994303146504c9d818a327264cc0c51931323e0628c8e991703146454c83818a320a648c0c5192133fe38986f299ef18a43794cd980da07340b681568e7f1cfc42687a505ad335e07891ec999b0d1c1544cad80da07340b58156980b18b41544a5394a606ac0d48ec094a73b9c0d78f349467098416948af8c5a117a3f3c7f1092d07460e8859103f91f4e26181388f9f15f4254852a8f431ee43f34141820a056c0a04795818a32b23c3c2110eab0b243a9c06f0bba09623a7c14b0241031e0638755107a204c2ae46c1858a190a284c06b009e0222282c5090a0a1ce22f3c0fd03f510f62f9808886df1d5406343098046007416cc415011106b686c80a4830701b404440c583061e54062418386de03140d686cb0d9e0b1c1ba83091b161d3c8e287a1030503161b785e7013e1d3c05d80c1018a06b436686cb0d9e348c69486c11a4e0b0c1b88375050e0ddc176803105b210f2360c0c51a52348c8af874f0176030436045e786de1d3c05d80c1018a06b403186cb0d9e348c69482650bce02748bf82c3050e0a241b88375040e46b22f3c0c50e9e02ec06081ad0d96) (q (ReplayFast.packedGroup 6 0x22d679481ab1d65210e04c809d0136331c42188b5119a0e0c68c92f5262a153c46388c3032a028c76948cd80520a2400c8231132e035401482570192006404e9023205a09944668e50932f03540148257013a265c66d8e5d04ce412266dc09d1e59265e064801921d6376468c48cd8bf2022245ac843051200a400c8235116a027404d8fbd0706336a421c271198e1afc48f80d50052095c144801907063f2476a8fbf046a210c49a88cd222a09142f689969f9309c429786c90d0624d498286950a92257431086b2998f0e0c6634f2d84c609847374cc785124c8400c802904620dfc7968fc90e3a331c31188b519b53f2613889189e5b0a2400c80291e5a3b541188fbe9e5b0a2404c809d01363b4c9898fbd052a3f2276ac09901360a441458ed49e3f4c5448148b5916a08a44874d2584e23492775c09f013211924bcc97904e23462770c09f0136159c2944d19813a3c7c68c81ab035e3cb268ccf1f0132027475b81a91dc1336e04c809d1dd606ac7f34cc7813e026c379866925e214ac4818099013606546638cdb03623462990c0d501a61b2c1ba531f8132027404d819501463efc76a828b1da54c7630d895ca637127425b5315813e026c2a39314a63347944965317884618427dfc099013a026c7678fbd051a3efa98ac4a30a554c4e00c802904614c3e01b807a91ab235401380d3261e055a988c5d30d014c3e278891ea22b026404d8fb11e3a06c47684d258d92027404d832d1a4a4452986c62705591ed641d87b49f67212c41485ae9e3f026404e809b1da63ecc0d88f1ea60720ec30652fd8b421a02919d2330c19235606980d511de4bf41ba88d526054c160ca8978a6074c14985852f02761a0c36487e90daa1eb43db8329032a4c0c496530b813e026c984c4a90ae614b2983c6c90fd14c06469861b1231235697e88ef11aa04ec98048d58de21bb404c809d25e60ab446a53038d2a0bd2970c6c925c14bf6477802701a6055c0b48175260605bc97e530585ba23a2981d2ed11de04ec496930185ba4be634a92f8a5ff1ecc3d652f7a5ee0bd297ec19525f7026404d8fb51dae06c479052f985ea1ac497bc73710b54bd60138019026d4bce30d8934a5e3009c00c868d026d4bbe2aa850ca5db027c04d92eb895214aa974c3470719492e9258844a5cf499425a52e58de20e32971c6830d62214441287e90cb216c2525ceed03563f02522c2c10432096251eca4b148a0ee451e51598d86186c3189158a5c3186c13888610f620c9a96fc21f04421a0296ec6810442443a96dc81b0b114b6610882588e43019c1048720a36f0e7c8db52d788f20e542e583f6a5ab10dc6dd92d38a9248f2968c09708ee1e2a967c1d5067a067a966c6970df54b2e0e780e4a593153422a86f2a58f3d642038f54a58b084c13f52c3809e021a0cbc197109d4b0686786b08b6b16742da52bfa54e039404d910ea57b110c2208ebca5734ae418f52bb99ca42f295cc1cf2571481e90383eea57313a410152b789121c3295ac0fd1d854ace26783ab0e1a178c1fe51f387060bb48f952b18a0e109a957c7b90f354ab63048428a557207c43352a981e611b48c552a7813a0b0c07252a5820a042475752a38e4a1cf2950c7bd06f5462e032918aa53f0a3494ec20f04e54a6e02e92998b8208da94bc05d00654a56105829104e54a4e389870ca52303fc0c28086a51f169c3558680a51b0d1c316928b81560ab23a4c2950e920292944c0e301a2096400e8088a4e312049384f179e2e133c78852878382472c0a3528583aa0cf4161836aa5070cf414252818a7220742c3527f89be139c1ef527da17a430c89e527b8b3616c293cc81f10f11c6638c86f2a4ef152c37941398222067a099c139003604ca93ac76f103549ce1618372a4e30e9c1fe526f8b5e49b64108838a4d7188c37943e78c4e1bca1eec3dd003e0f9a934c7170de5499e02b845707420f7a932c80310cd498e2aa85310b1148be30b922ea4c31ff441285af0cb612d292fc4a3098d49761ea84c68fbf1f7c40d460f90c220d4307525b82a2496635684dca4af212c41d8610a4ab0f542e152538aa6149a928c5550a1d493e401924d90b21ac2925c7ff096d49261618370a48f214435852458e3a1bca40ec81b103a1ff442984b70caa1ac2921c5a50b4600ca920c6570d6148fe2518524a47b12a4293523b868a1bca90fc533243d48e632080e4a46f34dc1bd523586661bca919c83b109548c61098280a45f025c04a9220a45b214c41c522ba4461dc2914c53d01260244913c1e7036d4896405922390a61ac2910c59d0c21487e24e8510a43b0b0c19e88b0a437019c3eb91d922fa476c005824ca433026407e80e4a42f006c11852158dde1bc422f52138a9214aa908c5cf10621982907c0570161483621c8dbb07424392905c3f1049e01fa904c03d08060fc4903c24f00f9481602580b0995b045c65651ff804206828fec57123ef12a429251ed83a6045c0cf51eb8a3e344a870c05121c1479625485450ac614928f1c1cb033d47560768043089202928e9c19f0346047c29250af883a0222856d0af08e211ec85650afa16a11bc8574f3582ba057c79a51d18b561a027d5cfa908e23eaa8e7c3ab07521a028e4d0dd07dd470e31f870ca38312742854179839e05e28c0c20923ba460412551bf8826) (ReplayFast.packedGroup 6 0x1a042a486f3065e0dc41bf8381026e062a9b6c0db01b24db2905c859103e482a9b0d36b26c14db61bf8372a6d7037406c806b0d961b342be8cbea6c30ffc9b284c1098a4d842029369113213941904e5b80de01ac7358e5b04c23a129b4c68d0de60364065806b0042005c4ae8389068e02bc0cf93679bbe37ec6ed81ab1bf1377e6ef8de1035e38a26efc1b10352377a9b0c401080a1a341ff80d9019601ac01080170f2a3a2426284c11c064d8438e936512ba1bcc1a380af033e37ac0d78e2ca6cb009400b86250b7e0f829b0c48d09224d8c037806b1cc24d749b0536381b2032c0ac8203267d4d86035806d1c36380c08280d9019613949af820303823902442c06b0122025c4428deb08ae3a329afd18b09ca21f29aec2b71cf94d669a78e8aa41714e42c451918026001490548998d7e138c44c48bb807a01f41e087c90e790a4e30f8292913346442789359117613b40388025002e226420284070bee0f8c84a519189da23dc9ac806b004a005c278889d0bee0f8c8c888a2a6b72284247862511354d6606c80cb0042005c0ac86bf09c64d5e09a81fd267d4d4e038935326ab10142038f5ca6a701c40358e059c0e1004702533f80da01ac99f53518a621bf28c8c3bb1d1104f609f813d23214d3e202840721294d3639d919707dd4d2e01280170b7e0f8a9a4c62b22194d1e31586f2a68b477439d82490f1548261c89208a05301c4037806b1cca40a41339054a0af01bc0358e692056099c82b5343a3ae0b4a465c07100da01ac70f8e151c4e38642e5826111954cfe787933f1c0601b4035934182b6386a99fc06d1e1e01ac7204f0fa67e057c0b08f0ea67f3cc40ae8f768f131e24128533d9c46056c705533b8042005c09a533982ba3e6299bc0d9019607f27cdce911f3605747ad5335903e14f42c353338f8621ea998c017004618a4997c62d04714cb6082918aa657057c0b08f1491771afc45d499b9336225245dc4ed09c622ea994c0791c814c9e038806d00d63e5c745815f201522ee038806f00d6009400b80230bee0f8c11b909d20be3a3c84c903f0806098c45d532584ca098c818532387364c8600983f6a63b0994447531980da01ac7cc8e8f02be403a989c07100d63a2c1329084a61b005c985c023046d4c162fb82368fc3107404642798dee478430487e104f2140c19190c4a6031d043ea840507de001c03e52fb856e0e6a391c72304994bd633d867f04454bce15f824c9b9f124c6e787f4a5e3012c07d8086a2bb01448ae50fda1fa0ff2970c48907f949be2f092d8a3871c448e1512f81a2033c892c70b0c85445622b910b874210d2875c2b901d6476a28fc51f21891f962148635102a1f92850c507033133ee0e28cfaa13701940e48a04a09303f4057502d89560ebc3404fcb857609427e4c549086247f27dfc0fb01113c7e0f48ef9a46e1ada770ced30d013b560fc85969da712141d784369d93212c692c83b0c15336e90690f0933f271c0938b269337049c47d498780de096401480e492f3214441285ae92df14dc36382dd032a44ba4aec6cf06861bca49dc63912731a8c3864935894224c6356868091af187446b492b8e3e442a493c04d22c524961dd88ef8b3a16ba472c1510d5a13bc46ec4a90a4a49c426e48d7877216ba46ac1cf254d234e2cd861d0b5e11343f7882a88a3212c3f68450917349bc30548838a621554285488180ae02da421d09b1d26100c85047579cc24164201905a887b412c82e860920c509be461808e82531a0c29e86b2811f210c09488d7124a235406a80c9013200640148257117209bc1208245127610f42f68939046a08a47298eed01d23e0404d8fc1013e40f449d888301aa034c0478375038a1bd431c8757208109be46b8099013a412c778828d20a504a613784e904de04a442188e5125a257c051888104e2266a440c099013a3be2137c12904de247a210c2951df10a4e11485b684df138c42180d30192009c00c826f09e207f409892fb032a034c06480270032237427184f103fa04c44bc426f81aa034c985837482834aac2c441299086235404f88d31daa0a4c49888ef263224ac2a092f311021a0c3648099011e027404d81950daa21843bb8807243e24b449380a308423b4c76481b9036e09bc0948125224a0502496c54d19b523be98a892d032a027404d8fcb04e224d2149c84311a623bc78f86830132027404d8537032a0b743648fcb1dae0a4c36a87b7065123be46988ef0d0625744b789870a86336c4aa498785ba4b824b7c2dd0a821a0c970495d9daa24244b788d3108623bc04f80990136150466d895d0c42028c76b93051dc214a47df899e91df234c47782dd0d0614bc97048ef91a63b5442189870a9a15144ae930511dd261e2978fc90a9225cc0ca898705ba186c6924fc9908625640518099013a026c77c8fc91dad3f9e40184b49faf188498e4fbf8aa6219276aced511a53ef63f48f2d90a21ada76ac53d0d061b2476a92f3126a3c863f488510d62195c9704ed58d061b2485e885126021fa26eccf311e4206ac75d4d198a8a3b82477c09f0132026c76b8fd708863f62421c84311dd336e3128eea998f1a544cbc6830d65238e30c88e291df230c46948cd8a8614dc4ab48c78132006404e8029046e0aba461c347013202749864843908623ba3abc4790ead)))) (q (q (ReplayFast.packedGroup 6 0x57c80948cb8d1649aa453c24102b2221c05f80d9019601b42d981fd091916ce0b0815f1e2d1236038806d1ef205747994241910e101c05f848d09220ffc038806f00da009400b88cb0b66139412083e3114d0906120840700e201bc03688a7a6a63e748328187020a404c0a191050e82335c8444241a6d601c4037806d0b82061c1208f891ff63d1401c8105028644143a0902900f509060c385c10b721a2c038806d0042008c1208f171ef23e9c26884c90d020be4175833b03523dc2451c87f0f15090634585ad00e2228c4538289128601c4030873b0e7a1d6c3bf91f5028e0024001800f020a1e2c79f82410455229e03888a70e76250e8ee8f3f19ae40d2453c07100c2008c3ad91f500120414084878b1e460aec9418f4a9147061c0388021004603040e281c11fde3edc80d826309a213248c0868105da226e19d82ea8b67101c05f848f07fe2264454889b0d6e214442b884f104a20c486085b311461404447c4a10a9e49722d9c5b3114a229c31786391156174634886f88b671a4c2cd85d10b66098c44748a780e201bc35485eb0b3216bc30b88a69197221c20380bf11320604454935b0d6e214442788590ffa430440f88cb128314f42c448cb824601c42c284bb113a1314853914911561c4444bc70b0c91221e05f806b00e23a7c465848d0922225c0ac8181030e381c722806b00e201b470f81c1020a01bc7328887231523860d48e30919701ac038809701263a7471885211119225e03880bf00d60364065889703fa391244bc06b017e01c40368e1f038222641ff850100de39942468491116e381c082815b26be221e15b8e808fcb0e0c101432f830e07f213cc181098a140205fc491091e123420280bf0e3a191c1ff86e10dc61c4413c8887112e1f9419748978a060364065806f00da01ac0308e611cd6385c7368e5f0a420ae47338097072a109c3d08759038238f40c382028fcb12a4281806d00d6232c29087e51c4e225c71048cb81b60364038806d09ba1ab41b947e58a06226401280170fca13941f185ed1196070447085cb03ce250a470c06b00c23a1c75282b7012e0e543a88426919701ac46585cb1d26061c72648cb933225ac90586b68fcb140c44c80d9019601ac2808203098a1f947268e47112f0e5496b87a9084d1f962c287e503ce225a3f2c06b03d2056c4a28947191232147078e090d220afc2e583950fca1804359432f88021014246848f0922226406c80cb00d63a2474c832f0a42139422f8203113625040f48e42910f0ffc248848d080a100405f86e10dc61b9438e87110c8e09e49b5889901ba0364037806d00d648f43e788871cc6387474d8e2f057e25da443c0d9019601b40358887098a139410188cb11c20afc4ca8e131bee341e0d48e10932b01ac4bb8e291bf20704082815b26bd25de06d80d9012604240e2872905da0dca470c06b1c72383c0d48e4c919701bc0358e2b1bfe06a471e488780de01b40358025002e0f8c28092670bda17040ac82b1110e232c70b8e2b1cda397c04981c505724632465c06b1196172c7438df51c720adc048872a910f26544b5899911c21b1434385390d6e186c672427981ba0364037806d00d60184012857d1cd6389475582bf04f238dc04981c50eb243746dd92d71d4509e606e80d90afa008406c90c500d601bc7358eab0b960afc06e80db004a0cf41b98e7b05da083c7e5878504f236ec75140bf88021014246848f0922226406e80d900d6008405f8e891d320cbc4bb857d110e1bd4035806d1c3a01bc7318061012607143858e9b057e341a4bbc021002e128c2a391ef098d22de0108017025d0cbe035840100da101470e83ff0a0243d40ac81811c864d4c0e0810523ea1d7437b832f0a0606a471785211d2a22261ca8426865f01ac0368e1d038201bc73180dd01b200842be832f110f0684717432f8126463415f870b1d3502fe202848d091e12441ff889900de01b403593610a02056419780bf1cc23a4470d888526ba15cc4468e2d0e5707148c640bfa6c20ffc44c8491091a101419786a50a020564012801707c617042f685b90d164dac037806d00d643d40c08e5b099215cc34082db111a1cac05f8dff1bee37e444381c1231a0afc3858e0e8e5701bc036806b1c7a384c7148887038a463415f870b1c9902fe16d8025002e0ffc1f185c10bda1014246849100de01b40358585017e385c70a8887008a08244448e11020e1cac15b8e18911b03648ff488981b201b40358021037e384419d90c48e5701846eb87590e4a43741f5888c817f0ffc037806b00c204140e091f50eca1d7c86e888d07d6222472780bf23b6024404b8de524ce399a05fc045038204148fa910501b201bc0358061004202fc395820b1cba06a4715833f2189222608282db110e22248c5488d92d626641fb86b7072a213c40391c112ed2226124824305f222da443c097012622344438889243e171c2e686870d8e12748964e5b80de01b403580611cd638947258e0d038204147428e5b23ea0adc43f91ca865f22642808025002e0f8c34583df26ca4dac035832f1d2243d40c08e4b1c1a4dc49b786f2a6e3036403580210a92116c0d08ddea6df036c06c806b06fe0dc419981a91c6d0cbe44c8501004a005c1f185b90d160f7c9b2936b01ba036c06c806d00d6008426484d10afa) (q (ReplayFast.packedGroup 6 0xffc035840507160f541cc857f0b0643d46fd439980d638241cc806d1bee072421f80610fca3cda704c091012e376c22b8e0887173214202817b072e10fc23d83ff004a005c1f1838b00d60e640368df7039203740308eab1bf603dc24b87f110224b443c5855d1c12024428191151bb53aae0c384df266d0e2e012801707fe0f8c260817b190a01ac2028c8b072e0364065857f0b0618946fd818704060e2c9b44c8582f60e5c0388c851eca3aac2bf858313323cca755c07100d6381c76c86bf00da3c440e4847101e601bc7a283ff00c2009400b8f171d56476c3ac91f923f61fe479f83e1087e125a79fc5c11e7e098c10491dd10e2092c0ac8f3305da0e0c18d4f378eb21fe424b4f178a0601c40358e071db201b478881c908e203cc0308f17018d3c9e1c481fa9e4708241254f17819601c400b8091012e3afc7b1845701613b6603780711e8a0adc7a84eab81ba01c404880971d7e44547b14c85990a05ea6fcc271217105ee038806b02f6131444dce031eae10147ac417b80d60e5c1ff806f00da01846fc847b11363d647478f9920be07244a1817b207e4c64807803b04c603bc03d873b232e1d6c0a38143001200449a283f6913737e403584051136380a6fcc07111363d5a0bdc17b1bf13a9633f8e9d8ce6137274dc0db01b21c7c38983729d0f03c413282b70f16462c39d800300f50bbe17788409d0b036c8c74e7b9b96101c6de4e6d841e0e6a735c2bb23bd396e1329028832f065c6714e398a9a0f7a71bc345033d38c6065801701610fb615b8209052a06b405283ed0e96389e8fd824c9c4b098497d4e2180de01ac15b82b51cb9379e06d806b00460a2413f8e211bc60a2c6f34e21851a0a547284e0f804a005c346868b07c5340e6818ca4990f3a842238df28b1b14cc98d43978b1a321c1cb4e0d89be4cea6ffd00f080a402a6fed013080a405a6fcc4c5267532162628c84990f137c44d4c8583024cea4c1c4c5030204c245bd01f080a406a44fc5ed07c51dee131903e8b1b22dc48243978b1a0e5c038806b1c0e22dc64388b7072e01c47b2858d09ca01c40358e0726a601bc7a283ff1286260c79f458d872e01c40358e071eca101c079935319de3d9c0368f1100de3d1464588b707fe032c01280170b2216342c78f330382057c44f84f712864d2c1f18f3f0de616b401d820904c6477439e87410efe1dec11581eb05120ddc1a480af1d7e06ac1488f23066e3d2a44fc06b00e2381c0368f111ece1644799815f1eae1afc45484df113a15a42b188ab113e338c29988510ffa12ea4becf231e6606ac75f4397872e22dc4be8c84991309944644c85880610146428f60990f228403c88c8990b32144538f40990b01bc7a3898384c623224bec3ff072e100c2028f6d09be01bc03685631e2a3d1c7b089430b223d044468f371e4e03bc99581091afa47721cbc3970e5f13a444c4397916e01ac706839709d626244458159191201bc6ff806d1bee32146438e0319160ffc06d80d900c2009400b83991c164d4c23784e521ea0f8c26484d11bf616e434081c101ee4a1c8c682ef05da37e4707870b06760dd21cbc06b00da37dc6438e0319160ffc26484d1072e15a42b184df0b2216342c78dfb1c16070407b935308de0e649a5888d0de637e404981090e520bb49b6439780d6380c1ff89891c164d4c237872f12fa0e5c2e28e0100d601bc6ff88c90bfe09842e08dfc872f222c1cb898092fb01ac3f2c0f91c011cbe036806b1bee036406581c10fca37ea1cbc06b073232240378dff00da37dc6428c871916018417783971c1e0b6c988439980d601bc6ff82b71c010e5e8ed91d907ee00441cc83970e520bc439742ef8b960afc8ed91d907ee00441cc83970e520bc4177872f8d621cbc42748c1876616642dc897d1306185c2d748b780d615fc12088c1116e382a708c7d523b244148ed800923e922de2bf88b70482230403581811d1d37d62ce86170b61171e35b88a8821b1adc20487dd10b1042e15b80611bae281497d872522fa17342e3810b021a092c397813d109e1ac4454494581b2032c0fe9016918323044a28da9830222da6c2c347248926562cd85ae918b1c744ae48c1848223040388f64918309042018f61118a23044ca930d1e8126560378f4704c622644ca88ce918301bc7a3889907aa17047a08263119e230435b853b224123161ff84031ec201bc7a3889912863d0413188c49333061c99b494584823d644a2817b266d25161ff889900da25140ac9327080614042628f9502be40224a2c2411132251445489958d6e4cd442c4977a13a25ae2019098928b139444d4943804a005c6c248c5919e4a04462489b8042005c09b424187fe4dac44c807100de01b403580250042005c0118491017e09046d78e8b20b63e5c84f934f12863d5c262850121ce0f8c0ac84d10992402c2dc85c103821a0481d91dd0e761d6c0a1814702120bb444d8fd49287090403880bf00d63a2c9a7848f0922250c39e874323d21e9c4a28f0300e201bc82d80cb002e421498982b7128f36a4169494580d601c4745802310aa06bc1448fd5250641dc1469084928701ac0388e8b00da3e5c0ae806f20b6477481d88a78b824c3213cc2791f6e06bc7724279836206a476c4241910e101c05f83ff113201c4036824102b2229c99b82791f3a) (ReplayFast.packedGroup 6 0x3a3c2008e8900de3984038806d1d22164405f889913120bc44978197131a1c2c3848e93061e172c33e85eb13010bc644c898900d63a440368e1b00de398403882f1032e1ac44c688510e161c244128e930b96260446085ea88ab08140358e8f047e11bc007806d1c360414091818b1c8221f40e080f71ada01ac0368e1b038201bc73080610042476c15d81a9115639c2102c20501e208fc20290868483009400b845b1cb5081611f840500e201bc102897720be4774453903e840b1cec3ad823f080a003c03687631c723e640828e0d040a164445190a4840b003c11f840507fe383c06c80250042005c12083df07c238c426085bf0409090606c802108aa114c22b82059e0e06bc1028fd9070e0902706c00f047e10140368f99020a01bc82f873d0e7600e41ff8061004a005c8518097072a1c84704903f20f2250c2e084c107c2383499884649c73003c036873b0eb608fc202900f1f3236de0e08c89820a47d2451c1c923e91d8e11f8403080a426211fc0710ec636dc11f934f213909064ae819e847f003c03680711b6e3e5c3b1815d00de416c00b8023213a03cc11f873b23ba4a6481d423f9b6e1d8c03680711f2e08fc84e80f30482164484f81c908e24214038806f20b6018413282b7114509063b18db700e2003c0368f9702ba4274079806f20b60184120909f039211c48428e39056e335c451873a848336dc1208071210909063b180711b6e42742a9824100de322482d4db79b6e08fa4a3c0d90196005c0fd81fd015e02c42c9845d1255123679386f2847f01c411f9005001e01c411f806f1ff6048c3b1848d01b2008466b82b70e761e4c4a38ee504f24b3c0cf900106464a7a4a3c00f0ec608fc0388123091a01bc7fd8cd70e861e9c15b826501e2032c00b89469c8b04147374e3980e201bc989905a91c315fc4704d7d820a35f211fc763001e05840658071002e06c40d4823f1e163f840578289004203640cf832300e201bc836908f1c72335c39d8793259e4a7483f423f801e06c43b1816101de01c4065806f00da018400b84071c8a08fc7c48ecb1f3a02c4057845705123e8c7c88e39012e11b466b82650e761d0c3c587a703be0b4211fc02101b2003c3b184071c8a067c0d8816100e2032c0378017020a070411f8ef320ca02c422b833d00e201bc835809720aa413c15a92a8847f003c0828763080e39140d8816100e208fc77f8e6f9afa335a72dc4c107bd25162a48464847f25143b1800f1cb638e40658017016202bc31680d9004206842a4819f0646101c038806b196a115c2908e7b2112429c379885f0b0611c4176823f1d36222a72dce390196005c05880af0c5a036401081a10a92067c191807100d632d41ff845f1c1e1bcc72d823f08e611b432390b09cb7025404b833d20f938e60388021056e0aec9679074847f032c00b80af05120704082816101de00e403880610f16375c8e3873b23c201ec66b8e39047e383413990749c8b06a40b080ef00e2032c037806d00c2005c13c8fc71ee23f6c05881c108ae3f7c04b846d1fa6335c15b916c928b1d8c0078071019601bc03680170dca1bc44a285971c8606a472d84071c8a09e47e38fdb016202bc22b829f05463f7c7e68fc3012e11b47b88e39057621c272dc0711e1638dc7f04e458ac622324a2ce45001e01c413c8e450de21bac372876300e201ac65a800f128a396c4708e391191396e03881a91fc139163b1807100de38dc7218f0b1de623846448efe9c8706c40074e3781b2032c01080171c6e02ba71cce5b00e240a413190348ec701ac038800f1d1636dc72281b10ec637ba470c58304811d8e035807100da387c0e0810502b647d43b187a70196005c057828911c238e473a48e180d601c40368e1f038204140ad91f50eba47840378e6501b2008415d820f04e60c8c0cf88e09c73032c00b80af051201bc038806b1cca383472b8e8104c20adc07a82d29c1b032c00b829d015d382604a820f0e4936de0c380d9019636da6fdc0d900420ccc0cf4da9804a005c2a58e38928b005c01182a504610e6633d84c682f7153c25084c6801f05ec007807100d62514007817b1b520e626fbc07100d6379e7218e49080239126e1c4011cd136fe6f984011bd933d673f84011d0533c60488061056e03ac6f39170990b024415b80eb0eb1260e038806b128b3a2c74484011d1d22ae9678e2c87170adc1c547e580da01ac70e84bf8802388a1ccc06b26a6382a1c5c2bb1cdd05ee1c5840702f601c484e8da91ec90e5e14a80a4871701c4007817b212a36a47ae42ef8aba205c3b2417b880a100c00780711ec205ec0c0897682f70e5c2a98405080611ec00783ff00e201bc03690991f42370c6df90690d7e07247068501097e1374352894500c203bc0af887d11520bbc455400f87fe009400b800f07be139400b83ff004a003c0bd86bf07be12f41cb855300e201b426e86ad0639003e0bd8021002e260c007424780da01ac0e181c91c2501d6037806b1cd203dc71e400f87160e5c642847b02f601bc03683990d7e3c547a38cf519e207243f28ec308ae3da41ca8f53012e0adc13280f100c23a1c8ed815900ea476408583f7001e091c39447e5887e3d4c074803700de3d1c03080170046099415b83ed035a3d0414485c104690e660358e0a87170e5c642847b02f6))) (q (ReplayFast.packedGroup 6 0x1c403681eb114214042e384bd10b2207c0d98587063a154c92c41eb8afe1234077800f017e1afc023815b038204148fa875f0ef207ac1bb8320891b123405f86bf002a0ffc023800f0b1e05742e684df0e92447c2e345cd804a005c44f458f817e229c35f8015076601bc03584091cd239643ed88570d6e3a0c13088ce891b123400a83b3001e057420487db10ae01bc05f806b1cd21afc11f89110b9a1ac448d448d87fe02fc2c78e0f0e661afc00a804701b2032c45488a50d261ac442c881f0e9236a426f859526961232399c0bf0d7e00541d98047047e003c39988a9114a1a4c35888570fb6230420447638a66127425a4749910a2282399c06b02ba39222c7c06b1d0a32621f6c99b001d0a7e4288533093a22aa085d1510df10056023800f004a005c00a815b11c2228493f8047001e042c1ea899a8217003c00a815b008e0ffc47088a1004a005c26f83e280eb08247124015847e10141ff8047001e02fc091806b00ea005499b8de10d7e140471f80f9053e10fc22b888f1c8e025c1ca810b261a38ea085c23f080a01ac0378e3d01f202fc35f8c93192e11bc023800f020a011410482610e42042c3f881c9110e125a14fc06b00de38f415b80cb004a005c1f080b30b5a17041448e3b008a0824130822b0efa1e048d087a504960b4417683770635005603a823f07fe011c05f800f1b5200542ca8e0f26ca3a1409ec0d90196123200ac025002e49fc202806b002a01146b6401580d610146f084571c8e0e5404b845d087e01bc71e83ff1c1e36a471f82b701f211bc0828061053e448c2e08e3b0412098400a8725027a1e14125429f812e01ac64c8e3f01f215fc38d84970de61fcc986829e80eb003c11f80bf008e01d4076803f080a01bc03583ed0b1e10fc1ea93371c7a4c3471f8e3b056e09843a4458f87fe0fb4012800f047e011c01f8105002e0f842d68091080a01bc03593371c7a170471d8e3f04120adc130829504561df48d0872107d609321f6c00f047e02fc02384df00eb03b401f80a1080a0ffc707806f00d60184012801707be10fc03a873312861d8c71e8e3b10fa163c7258e3f039209841f6487d88a6165c2b1887c8ec7009406e8dc701b2032c2ca8f2725911cce1ff91a280eb0ffc9a58025002e0f7c87891a2808f08fc00780bf125e1d8c4c0846f030e01bc035804700ea399c04b8e5f00d601bc0c38e3d038205640828021231638840d492cf1c55011e275823f001e02fc49780470ec62604237818702b2041427284f1002a070407b88e123ea222c4c4875f23161de415b81eb0e661ada00ac3ff08de041406e80db00d601847238097072a250c71d8e3f008a082407c82b7002a462c86e81c925ae0fdc7258e4d0b8a44926bed2ab0b1526060c3806b1c923a0c0358ea108ea025c0378e6902b226023b1c04707fe009400b876309ca0f7a3b1c04708ae0ffc49780bf030e01bc0358763012237cc6f08de51bd2238444584f71286378c130887e8ec7011c22b843f125e02fc0c3823f001e036403580210ec6392471f8de108de03e46be81c9038a392c67a8e289afb00fc035806f1c7a0adc03081ad052a35b64538e3a8ec7011c22b892f02b2003c082823f00de01ac7218df31bca37a4237876299eb14840d04cf18cd2198c26e4981820a1d8a14dc33105350a7e037806b00c21c9414f8981041e082c727498180de01ac72e82091ca10a7e06d8023053e0a023b1c1c10ec516fe0e085be92ef08c42e14047847e24bc05f81871bee05640078cf100d63a5c0238391038225dc082806119ea38244c08e7899eb1d748fa4cf1847e24bc4bb806b19ea0adc05f81871bee03d40e0800f019601840108017080211bc47081a91c5e4b3c739809503623cdc6df843f0161260e1769284930301ac01081a9259e38d24bbc06f00d6370c73149478122025c77a492f847e1014201800f007202fc0c3815900de2304077892f20d235f403d88a720ad24be07784051c8a24bc6be91dd206d24be2018405020a229c737908c9183100c2028039020a01c40378dfd1ffe24bc77488a711823fca497c92f114e3fca497c06f1ffe00e403082091c62115c80e9007012e0e549518cd691830824131809101d2477439d875b23421c848fa83eb01820932446c23f080a003c08283ff111a1304120814301de00e403791050e8206c403d8ef704c6250c777488d847e1014201800f01b200844468549034206a47ee48ab8ffa12d2446c23f0806101400780cb002e02c40d88f08910b14f42c5487d911a01ac6ef4763856e16fe07a918a85e31c44379420586fa162c40f87c0817f003c05f806b047e01b41028e1b080a4ce2102c00f017e05744c180bf001e048c99f815901b2032c0fd82f106ee01ac05f800f02ba0ffc3ca815902464cfc6558e8f040a394c11f846f00de39846d485950b223a444a381c91bd616fc4ae8e7d04c233c22dfc4df26950bc605f8159001e048c99b933e840b02fc007812307fe250c10284df26c5081600b83ff004a17041f089430982008c997806b017e003c0ae8cab02464cfc0ac8795266e005c011892b047102fe11f800f07fe01b403582051c360414747840108de3a2405f81c905e239f222ac4f703f50bc6035806d1c3601bc7308025002e0adc07c918b26be221421f83de817f1154102806b047e) (q (ReplayFast.packedGroup 6 0x72c0724e4d8c6237de2f68b3e9bcb019494343d19bee0f446f24e458d8a495a721c6910c62167c44386129c6321446714da98daa212c3db883b1b51382634890d087a30f442a484691c12383e3728e0d8b820ac24ebc1e313ad382671286e51c1d378e7ac8f310b063d6a4a5c8a105610f462a484690866027c0ce827d07a2378c4a58e3087a309f40ce854908d210cc04f83d1079e0f6401988f7801e23da1e8c54908d21b942198e0d0d0e09f40ce854908d210cc136809f083e0f44704803292970f64019800f129538e65938b2b1c6f1a146f04de3813e0f446f14e318dca383670683e29c57079c0da4e099216378448a4de59c12388c6f24d159a723452714c21905820a1a712c01d00360a1c06f819e9c47033c0668287005a067a710c111026d385e32482c51c2b17b43214de5813e10c46f24e1383960802707c2b1042608da704cdf70a46152421986cd013e0d140ce827d0de6382401984691c1b01741584e098cc6370a6fbc431013e02ac6f24df3858a19226f4c27b033603926f2c2c3259e075401080e49bbf2c9c5958d310d0a377a6f1c8fb006537863628ddf8c2e167492b4ddd8d86373e34886b29b8701b403884dc9b7f1a4434a8ad49b53184432e859d065a2b8a6c4cd6d0d6221443d98d890c2e0cac5714d8986562b9a6b6cb4b0c2e2d5269ccafb1a67185c57b48a783ce229a698c6c90d8a2b9a693cce3217a2b52307c6c50c1d348e36186c516ad345657e8afb15ee2bfc671859d245a1842683c90b0c2e245267ec0f31b9d33d626a92b299af1a6493e4c97890a4b52649c0f32601321604890ea91a70ee4469477f81f20b5a0c7c0f3031d1de630b877e872f02643bc404180820e5a51dc067190926660e390a0924b185c49249358d1a24d24c6c53124a105e607e817890d303dc434442d88f210b244fc21b113d1236236848c848f0614123424183ae09024c4c1d719e9260638e92e88b6b185c2da497983b6362242ac0e910a922a604986cd012e34cc88b8d31012a349c6c58d2319fa34e433a866d1151250e36686cf127707540d1451f83ae147a14dc2c30535238e31088e2925f1c4449d491180963efa470c1d723d522ce05880571165233e21c8437094623261d084c68e47172c39148c18a4e19fc88748b3803e014c92f843a9157122c16280e49153172c2f58912914f1b543bb81b6914b08a430f927a914300b400d8236913f0bec12d488d8422096a445c00d07dd221e91686b090fb03c439147e587064ae2391d1910e451f6e24581db0e1615f23c2c57324791e0602c81368eff0ef42da477d877a0eec51d451f823e147a3bcc06b01f643ca3a4c0fb24091cce2e0821304691c8625185268e07075c09c45cd8a6e452a2e3c681074616562d4803282171a44085458f8e3a1922246c3930882109a22ec37506e60d0c88743eb8bb64b82197c2191a290a7e96f8286848f03fc3f04241890614842be423f803e04ba115c1d906e504f602b80ae821b0e4423791d50e96041e8ec83ee817f014420d808680c307f449581fa808f18742d740238d26166c4bc86b0802b172c979400f80da01ac00a80bf047e03640658023001e011c1978e12808f101403680d901960cbc7be400f820e008c0368015047e003c0868405053e08ac1ff80610482011a030c43f07fe100c09e816101de1014036806b191e037406c806f00c2011c7c5845d08ae1bcc7d48f93012e11d41ca82b719ae1cec3e2878b084e070c2818fad0e0615f2115c3ff02c203bc202803900da032c0378025002e011c7c583e10b5a17047c282630412477439e877f036208ac7738ecc821b0054007806d00d60fac035801500da01bc70b8c8d020e008c64780bf047e0ffc0238e23048211bc47086bf1312386415b810d00d601b40378e1707fe009400b83e10b82385413088c8821b10fc22e86f3111603dc0ee80610e223cdc4c68247032d041e05f8023133201b40358015047e003c083810d1c250fae0d88ddc821b01ac00a806d001e390c0868ddc820f2664036812300de00e420280471f16229c7c282631efa4cac07791dd0e76041c7c9429f83623b32083d1a100da01bc7c58209056e09341f581b11d9a38dc7b98093020e1c8209ec06d1c1e3412086ce371a0d008e00a802300da01ac11f8047021a229c70a410d80da005403580231c3201bc70b82611165008e1ff823f002a011c03680bf001e048c06d806f004a005c0118039080a3e2c0868f7d265603bc09e84f707c6250c2d68f8504c608248ee873d0efe08ac1448f9305160a047c7413d802a08fc03684051f260054036823f080a01bc98e8f8a821b36a4707859526ca01b40c3806b191e04f2023c06d0fca100c2028fa0802b08fc0388015021a100c2028047091a37f42c890ab03920a7a246c23f021a100c202801500de41a4007815d1c8a4232023c0bf047e043420280150d7e003c0ae804702460ffc28085c709422164263881f111a1d221f6c54f098d0a7e2bf800f021a057411f8403008e041423d88a309be1d94274889d102e22a42ae829f0d6d07ae2008ea6821b005402380bf001e0ffc08691a302460364065806b0042005c25084c70a9e151c0fe81a10162377a086c04709be0fb200ac047017e003c1d980150d7e12340ad88a9021a02fc35f8047001e12340ad801507fe) (ReplayFast.packedGroup 6 0x370c899914b221e19ac17382e1202e1c441b980e31b763bdc154514b8d9e0d141e88dc32266445c0d0802f1b76038c7b38e4aa26b2ce46b681e70aaa0502899c3450d9e1c7415482ad1dca11641528dbb0cd600bc896c34103aa06826e1c3d11b861524345809f068a10cc460819d033642542fc90170e361b3c6c280db0e223bfc28083730bda239284ad09f045a0aa26e1c3d1068a1524460819b0862027c6e1908500de4252892c2a9044a447e362859d0c2e445687c85b080df0d1438d8ef5202e19ac33190f300da01bc06580db03f60dcc0c3830ea1e741fc858c2cb0c9142561e883450a9223046e19085212a1b3c77f8e5d1a4642c459e859d0c2e212c154882921d708942d850b18d9e0d142a48eff1cba370c69190b11242341c6e7891aa1630f441a2809f08621b3c2a48eff1182066c6e190851cba063483f82ad06ba028485090b1244d431630b8ddca163348c3b8877710a61b546938d6ca1432bfc69c8ddd15f9427e01980ad0559425636783450a923bfc5a08b5716aa2bec34886cf068a152477f8b55031a0ab4050922b244d42162a48431068a1b3c04f8d85251a19a415482ad0a4e02b40cd834d261603926e1c3450a9210c41e8809f06ca1c441b190170cd2198c6e1907e9d931b142ce86171d9141fe94580e4922f245c71b890ca06f16843548680a02f1b3c91d4d158d9640da4f9c1e703c227ca110c6b9222e415c7148fd30a9e037480b84e520d6128446482211a2a13842ff507d90a21dbc0dd50798d061b1472288450ca6488a827c27d013e037483590bb0a9e1a3436783450de609ec7738711209d41de3618d7ca0af09f404f86b901ba41ac85d90569193027c019812f119141d6095874ea0af1ae419e854f04f609f4773868d0d9e0d14379871120d6413e06e911709ca415c827506b8a9e0f5c0568468a09f04bc8275057a22e00bc7ae8dbb20ab03841b9504f813e131c1d0803305d204847ae822aa06f1a94340503583c239d2765c27d0a9e027c1ea84c7022200cc1d785c31cb70a742344e2589ca04ba38cc3470e3136a641c882111dd362634186851695252e2a783cd206a044426346b98946153c293833d0d7200b40888287098e0b141ea84570c921b944a546b98a9e1b343468d850946149c19e809f1c4a0634219826d1d96088410992df24aa1ae438d8717083e362235cc4a30a9e149c19e8e2508661a34366809f1d964b7c109822124aa36140c6826d083e396c35c8d898d1e34c481b8e3716961a0c6c48da8a06f2d54356895395f62d0473d8ad0801f003c4a9494f801e253a4a6c00f129940d62a783cd098e13e40974de9833a09f42a78de9006602ac1eb8468a05303840ab501b868a09ec36780dd238636ec19c8365075a0ebc1d08681257e1ba40558468a02f00b4017828701c636ea809c1d506e14016017801f026940068a68b5281bb009406e4fff83ba0dea7fdc4ab00653fce30b92209fc3063490f4f158d321bea06ec0dd1b75383e1d78dba9bbf1c543864d158d5217aa1e8cd1507a2377c7f08e0f01c636ec1d783a10b860a7478a4e0f850e00c411082131b76170c24284571c1e19227f0cfe11fdf0b0c1434fe18e2200c47eecdbb1fb712143244ddf84da107c6ef86871fc22b9c59b8fdb032a3f727edcae71fb62cda7f0cde115c62ccc0ca921f1fbb203c3db832a9fb7065490f4fd38586121414380311b75397e72f88749d0b1a5c318861310763a127e6c1a906f53f2e0e9811703413f1e1b08fc39cea2b427dfc691110d3ede42986b69f4f40b46dd4fa383ce06ea7cac4f10265210e31888429f270eb401786890d9e1a7c26e902d05c2055a79fc59f1c8934561e88d15090a3cfc7c8c6e30c91220e24e88829f1f2cac59b8b4116aa2d5c7c5c49d11063e2634892249f0b1a948e14f7d895a1a027bcc69d23853cfe242842f01c2037479f4f71893a3dc490f4f73966e2d045ab849d11063dc689a84b49edb37845844f67a3861c447794f3f868a3b9c13e827b222e027c32487111e7e11a405680331c973d741b948b7966e2bec5a08b57161a15540f388b71c953d76256815324b13d6e31888409ea749844284f518cf6054c0904f4b82a63d1e25681209e7f115c70682b100ba08da68ac3d11b760e841d783ad1a2a1a2c2e1829d08d21b8c3248f150e0e3c9e3678f269a2b09f41e88dbb003e08dc68a4f2786721a0268ac41f07a23b9c6dd8025003e1b3c1a2827d1e4e0ac422c809f04f602ac0728f3f1a293d1631890209e7f235477a4d15868a0ac405588d506ca0d7c18c8d149ddf03e411d4d159cba09b468a8f451dde37845998f3f16993d1659b8b4116aa2d5c7a0c555032d3cfe0f3855520213c9e77f8459260a0ac278bc61717993c5623486e31c2d3c2e899914c9e13201c40c4eff8d1249a235ac1270d693bde00f82369deb1c6c2cb4ef38cc61bca777cde116793b9e13e827b0d9e3b946dd8025075a0ebc1d08ee708d21ba42c783391a5a1a04774c5d90d813b9e772809f015645e2772c4850b1d1c6634487189db3447c35b43d18a920f4491e46138b3e18c43094ecd8426170a765c28701b600ca755cd6510093a6e91187be9d0b21dc37d4e7b83ce39d691b90bc9cdf0f64733c22f0b85397e4298ce29cbb1a0c3438b2c9cb7165c0e5819f005a39466f982869c9f))))) (q (q (q (ReplayFast.packedGroup 6 0x23040cd8d8500de150429e8345013e31544b18c5118a61a4484a91eb189d361636790850d1636128f5c2a90b3a08948684ee18a3214f477089530a3214bc1a28b250e36433419e85269dc3150428c49538a3214bc1a286cf12a61c441b2901706c619a4293833d1dc2477e2a0853d0a8630724a9c6cf068a14642978eff083e150429189530da614f42a18c1d184e45b43458c1f0b3a338c38d8851106e182c8d1c62f0c912dd602a80b092a7150c61245238a86308a28cc3450d9e0f4428c85231dfe146c88782e705c2254c5ba8f79086e007c98282a896eb4894911837292a703340708437003e02c498282ae8a47148c1a283d10a324894367895306c20d441b28ee116ea2cb434186c515e22c4c59286191c87079c6b449538a462cac1e88523068a1464911841f0d8a2bc472e8b13165e186436a884b1052254c592916d0d162c9c2ce8ec911ae18c458185f31651254e3e1913e8a470d141e88519244a1b3c291836106a20d947708e4312a62d52721c6cf068a0f4428c92250a460d947708e42a1e7214441b860b1ea718bc6d04ee18a8a3d9c21b8025055a486477a4e438a4614641a2871106a20d8449783d1244a390c770868b202e097428d910f0ce6470c21b83a10bf20c645778af9158228745768245076e4162770cee115fa2bdc5778af9077a3d4c8a64e4386c224bc20f8e430bf21b1434391a316862c7c58781e70c3243ca8d1c6c50d0e468c59f8b170d26186435951a38d8a079c73a8ac5159e186434981289c870d14362868723d6477c8c381e70fd239d4428914d159d148e1e885231c862d048b6868b23fd3b8630c86171765390e1a283d10a32390c8b6868b0d8a1a1c20f91eb1dc2373c8c3c6190c2e2c62770c41f1dc1390e29183d10d8a1a1c5a18b45162e18646e74523868a0f4428c92230afe390c291834524462bec5aa81e7068a1a2c8d18e75202e2b4428d91868a470d1428c83d1244615fc2915225819e038c21b82ad003e02c2911c71d1fb60aa4156843700aa00c405880cf0b1e284c321522189524962291c5191c860f442918afd15fe2bbc30c86910d8a1a1c359520b8c622be2291c6871592148c3628b59163e186436a8861240a430417085ed15a62d443188f148a47079c36286870a46186436a87e91afa214424790bd240a0b842fc8ac2a40b1ddc1a28341031a489c05082ac8a47079c59086911cea2b141708341031a148c92687751c56049c92d89be9c8714641e8841f1c862d041a291df8d8a1a1c59e8b170c2e477a721c3d11c8647fe5aa86871ed9390e28c83d1083e390c1a291eaa3df186430b8c3ea3d71b143438b4b1ada2c7c8efc86710960ef43f78829089e3c9c2da4e438a320f447218aff15ee2bbc2ce91dd877a433a721c1e70d0e0d1420f8e43031a3b8486286910d8a112c58c4ee18d8a1a1c5908ee11699390e88782e11cea390c8628acca19f011c8678ce2a397200c25d4f27844a02841574e438d8a2c8456a86192575385e9308e3098b32c6458d860f8c623b2228cc3d10c1e1a2c70b8711202e14647214b7598b231445ba8e7b1781390e388868b1fb610dc1d786a51e4d385e30783d10bee385c59585ed0bee09b420f8e5d1626392c5944e178c1e0f447218b5523463f6c70b51a396ae1a44345916d16822c7469186870dc61c7457d923d031a112e0f386b30d62214442c876f103e489c225858aa32b3f6c21b5191831a48f28b6c71b0a8a405a721c60f04da0f4420f8e4321f718643438e4b0bda41e45a84e43883e2c8458f8e431c7317b458d470189620674293460f8e020d4430748d3891e234a307c70104da0f441a2841f1a4638e4343860f1c6e2c74770c3bd0c3a219c3f7844f01420ac411290fa8c1f1a1c5a4860f0c5e163a380c26d07a20d1420f87011dc245b28c7c3bd004545b64978e390d761a1c8a58e37163a2d3c1de91518c3a008a770c7110d9e1a2434e8eff0e1a0ce428c8ee0a2972c645a48e4b168d3cfe35f8f309c97186479f487ba4ca12ea380c26d07a20d14367841f1a4638e43438e4b1dfe1514276870109e238e4343887b16822d2457d8b1d03ce1874879c48f1af921ee343887b1bc2219c58c899f10060edc25d4e4b883e0f4413686bb1c721a1c7258f6d96922d5c7b68b1c9c971a1c7254f8f8d9e0b849474f6d8c3a3772725c87b1bc2370e6ee8b4c8c1f21ec3074ac9874e120421b487b8c3238dc58c47019eda2c3235dcb4b1c6e2d521e8c34507a2370c88b916d07a20d146e1913322a21aec3718459055e08bc116868b01ba027c879842f006616ec17483411a26345438046bb87a2370c88b834522da1aea421c09f090a0b2c83f4701a22e392a35dd1510d16405c388871b0d9e0d1477f83d11b8644cc35d8b2516462bc45968b2f03ce15548a48d6510f51aee8a8868b202e1c4438d83d10d9e0d1477f8dc32266037488b809f083e452c887867f05b619cc33e82e705c20ba4737870106e600cc16383a1055a17ac2fc86bb1f1e244442184dd02762b24693885110124be4565888315a9210e5ac8b5110862c3a564cb3925f22b22725c02f1b76038c725515187a20d148a88459055946360d09194a303185c3f4516d81c236ec1d6916ca2f318bc76451519b8645440708dbb075a0d141e8911722db07540ec8e9d9d3a443a8a8c34507a2) (q (ReplayFast.packedGroup 6 0x2c6405186250c462c6429f8615083e4bcc3f6844f076e17cc5844c3d987a2016402806e987b1b1403786250c46107c70a841f00de30f436286250c4618542cf860b107220ec41092f3114a2a6c51052f38d0e2c6429f884a987b189431186c5187a18c470acb1b15362d1a61ec6c516422d3454dc53f1dc1201631286230c4e107c5378a6714ee16741de8805077a17c48678a74900b189c3118a6f0b3a189453386152376182c54d883880df38544028c3d0a9219c43178711125e01bc367841f14d22cac594861b0b3e182c41c882125fa4bcc59352fd925e2ca44528a229c2b201461e85490e221b3c70a92f38d160cce19986f29c2b201461e806f1c294b9e2cd869321a119c638886cf0e1a19c433192350a4d38562a48361125e1b3c70a8b4915a22d3c9738eff06670ccc3c252e78b361a6c539861f16aa43441148a2c9c2b15043438711125e107c70a86af0d3a1c3431792c925af3b2492252c98c2e186c5374e158a820d844978e150c361b1434387e9108a2144410928716962d444528a2ea5771b142a0868725762bf469c8af9257f1fa4428914ca577150470a86870d8a150430d884510421fa442887bd25752b3e3498acea577150435b8b4316962d4435d81e724f60a2c1be4e158d8a29d45378a7114be185c92b4805987a152421892bb0d16231470a92bb0bee20140378a691a462cac5978b25165a186c3488128a5772014037841f257e29a45958b2f164e4aec30d8df5104617c441a8c5916510d3677a871b11f60d3457852bf965e29a45958b27165a338c42888251bea4aee1148a22a53f187c29e8ddc9afb07a46be4e158e36385477a48e5968a2d6429c929e900b30f42a488e51dea1c6c402868b118a10c470ace15247a13ac0cd81fa9c2b033c70a8648a5670b84355830e99bb3774671861b10b628b43e18cdc91cb01bc472880512ce4acc9514df798b237da959d2b3257317dc5aa52b39a461504343841f0c36212c41d8c59255717dc2f68b50a54717dc53a49678bee2d62472c06f187a152440285f90a821a2c46286871a464aac94f92b311ca4a8c5a048e580de30f436785490bf24acc35781e71cea259c4728ad092cf186c4b352b38d5e15243678a6d03ce39d452f88e585c2239294fcd230d0e29dc5ab861b108a214c94f52ab8a821a1c57f8a6315f64a8e30d8ddc92cf1a443438966a53f45342f68b5291cb1a2c28084a911ca4a7635692fc941b1a1c97349678a721aca402c06f12cd0d3676a81f1069a03923b4c8050ed2058a4b3cd2312ce29cc5068b56a51742f45684a0d9692187c2a08687108a208492e8b55145a22945065287a29a42f4567527d96b218c45a849679a46259a905d20b15fd49a630b86871d922114410834b15fe18c457c85f3124a2bb24b3c41f12ce49a430b85410d0e49ae7648845104249f4935528183ce49fe0f089c4a4fb17cc343911f124a49f41148a1ea4fb29d42fe8a64a4d746ec935863116a217f44928b0aa4d72d4c4528a30a37746ec53b52698c2e15043439265908a208493285f31bba249458852658d0e150430b884510a63774800525d8a8249363438ddc92cf1504343841f169a29bc30d884b107631645a389670d5e15043438b4d169629bc348861b0d6545e634e870c987b01bc61e871124a249341b0892f083e29a45898b2b164e2ca4563861b0a861b14342925722f22cb292bc69b0d0a1aca928c8432329493661e806f125e107c92687eb8a822c74539896316922d3c1de80a30b36113c54d87eaa49b24bc20f922d12a61504343892f0e2248ec55992458d8a2d1c5a5859f10961a7441d870d0c5e182a91dcb1f163245e634e91790e1948b64a986c50a821a1c3f48851231e2acc8a68b46a31f453458d514b94de299c8c78a70987b30f44b8c54112e130f661e8b2b187a01bc20f914b0bda17dc597922b8d8a31445948e5d1b85452e61e806f083e452c5978b27165a1a14911cec90c6217c459451ff8d8a265a8acc6831b9d452e34189530d8a2c4c5978b270b3a3b24422863110422ca4842c8d70be62c0a770c3bd0c321a1c43388451bc21fbc410844f05221de261ec06f187a1a1c20f8d23163a29cc31080a31182219c3f7844f076e17e45864dc39096361641d8c5892a7185c4a94c3d8d0e01bc61e8d850bee17b453a8b5922b22d426c2cc510d8a1a1c6e188670fde37746c24dc394ee17b47ad8a70908700c400f88429b0b107c59080a3089e0edc2fc8b1098b3167c318860a98a3186c30c8a66987b30f403791870d8a107c6288c538b3a461c3628687108a20846298c55877a011a629cb21163e17c462c4c518d0e107c5a58b1914de028c43387ef089e0edc2fe8b08987b107c8c38c3d0d0e370a61ecab31533461c3628a9895670ef42ce86c50d0e211454dc821008d2a663438b2118b2211441085f3124a2c024bbc1dd1de925c62a18b1292db37848a589678be22d2a4b1c9630c3e187454d49639566188461e49538c36186454c49298e2e3f6a460c68714e62d2458e8621077a028c43387ef089d210e1d783a112ed14662e185f907bd01be367841f068a1464369852f1dfe254c037871106c20d9480b86690cc61a2c293870d067a18bc421854112ce25b44b889290b3a1a54443860a80df254c21884330a3214bc38086cf068a3bfc369809f1dc2) (ReplayFast.packedGroup 6 0x2cb4037841f0dfa1c444978b2911823a7674e8b269183167c30b90f322991bf603784b916462c94298841f165e155437e86231dc20f44534861b11813b8620f8b130c3223062f688b716511bf625c8b2500de2c8c5978555165a1a442988e5d164e185c37e48b798b245ec7f044b980de12e43888e9d097201bc88b8f8b116e12e41a888c11dc2153477a81dd16aa3f1c57d4ee180de12e44978361116e2304770922b1f2548b630f87e89f272cdc5a48a7316aa2d3c56886c70c3e495a74ec6231f123b848e548b780de22dc25c8f930c4a15347708ef51d3a25b2810c3bb203723bc7f3cfe710553e4e25c806f087212146aa88b69f13188c7c448b7916e188c25c871100de23047708f88916f12e40379117116e3e2e7bc83651f2636ea7b9c6251ecf1c443244ee18c4a1c4403780dd0d9e027c1a290b7202e3d9c1b2866306c6406c83f48b789720d4403784b9118222dc5598361125e107c95d4e9d8c4a373e3888fda956718941e848c1897201bc7c284388e7343e447744b980de445c25c86ef0c4e189421c843b01c600c414086ed0e723bd41d6802f01c223041a581f70342055c74e48c1805e463239cc4b900de1894311841f118217c4559873911a717f44694ab380de12e43128439090a23042f88623083e1ce42fe9020918301bc25c86250c46107c460873916923dcc1de8b1c9183107c03784b90c2a189c311862511822aca66ec2570bd5230636287391182337458f8ee114e933762ce86c50e72373c66e8f8b1dc22c5a460c8c116952ace39c8b2115662d327c9c4f11f25234e5a48b41163a2d3c4698b0c9d9b1694766522b8a6614e462f5223877612d285bc52f07a140868c39223216e408441188ef124a0ef45805021900e20d481050b7967a2c645998b09168e15542478631216d488e5a28b4d16422d4c4698b10a3bb1a2c38d90170a9a472e7ed8438a29720843df508580ba0f8a7f0c6310d2e1be2785c49d14193a1611490d099bb477458a48c196663e2c59e48b78a6614e459847398a6614fc29c8c28897301bc20f8739097222dc421843b0bda17dc46087eb16ae2cdc5aa8b41169e3c2c44148c1908636ec2fb8fdb0e362d5c2a0868714e62bec5aa8b4103ce337245bc73900de12e42a08687083e2cdc6918b57169229cc460861f10c2201c4418b410a9a3bd4742924d16a912e639c854100de445c1e88439087603440708485075e0e842c784b90bf2170c2848fdb0e36080445b44b9883e01bc39c854107a22d5c36185410d0e2cdc58e8b49093a18741de884510c2212c3ff88070fda12e490f81af089d3e264218fdc8fd71c7477287ea9d0b24a44b6cdbb12da48326f0c2e1221e0d7c0d04c538dca3f6a472c127139d1fae6dd801f0a9a483476a80ae8e73150403787390fd60f4462988e50d8a1a1c20f926a91cb01bc39c87eb0a820f4462986c50d0e107c42288610ffe201c41a8e850bee2392629c61b25464b224b6c01f209123962f68b5918b22d423f5c439090a163c21c843b005e038407185410d0e107c3f588e50b5a314a472c439087625b4362841f10c2239441a8c3c92db210c4948b4a91cb10ec017843901c2038c20f8345231a09b44b68e4b25551ce62a0806f083e23941bb834321f60f447c4914b0b3a1b143438de124d22114430826d1042201c49287390d22472c2f99085160a3f8488751cb8d0e1b148c7c84510a64a1a39cc68710c2201c59d8ad5093a487c34a8739031a0b6c887514b80de239487d854107a23e243628687083e211443088530ffe201c74285ed2003338c8004f89883e186c9648a770d1623142a68dcf9f12373a87dcee50871239636285410d0e239430b9264a10b1a1c16d8827093a17cc5824dcf94d6220c5364d278be62c42472c6c50a821a1c037841f1a4e0f446e7884510c21ffc40388351d0a210c6dd8fdb0bda1c6c472902198b22cd44418b3e91cb210c6dd8fdb0e361abc4724e858a822ccc5a6849d11062cf4275899f096d373e30d92c914ee298c53588431b76034407084851fb617b438d91bb14da08040f385552041349e36285410d0e107c21c843b01c6038401787eb1a4e210c430884b16662d3458c8a6f100e1fb40518883089e2cf41db84e71611349e20f843901c6038421d802f0fd606842a086af0d8a1a1c20f884510c2214c41a8c3d1b9e349c20f82e1068209b487d4dcf8d8a1a1c6e78b4c987b2c8458c8c591c711fae30c918718a22c842f6834516363a14136918c80df01bc30a86e10dce1bb431186250fd630f41b0914b165624bc3628b13164e2ca45638b2d0a86495a61ec06f0c4e18943f586230c2a107c6918b1316562cbc5938543100a2cb43118b270d0a2cac20f9222900b16743428b130a861abc9158845104242123f5c06f0c4a188c313841f100a24bc61e87eaa2971b3c34e8f790e1a10dc76983ad0a4e0cec3404c3d80de201420f8c3c9ea73d4c7644c3d8a821b14370892f0d0e189431186270c2a30f43f4885122963b848c7923aa2971504343922d248930f62a0892f0d0e188c31386e10c2a30f453a869d0e1a385631792d6987b189c3118625125e18548a5480580de107c40286250c46189c460c5411a46230254dd1cb10552a665108229223d201661e88050d8a01bc20f8e1515361894311841f0a822a6270ac6250c46))) (q (ReplayFast.packedGroup 6 0x1bc25185470a4e0634380809f083e10cc21883d5098e17b4091891b15fa2d44621859f0d7229d43598b430c3638ac3b9883b18b2182c3388b58866711a40298e24844314f45e841b9836e01bc0dc82210946151c1ea85ed098e149c21884330da6188c380809f083e0ccc35c853d167e30f42cf8851106e31643058b450ce318bc33843338c461a348b68c430a7a2412110c06f0946151c293819b0e0243ec311841f0666088492843338c46151c346841f202e08862f6871120aa1b4c2a1853d1f7e30d20dcc1b700de088419986c50d06219c3ba83d50946151c26381230a4e188c0c681b9014211a2621c623068a37a484a4c3da29a2cfa199c221066606da35dc6cf0e2248d235ccef506264392199c06f0bda151c311868d0d9e1ae4199861b14ee29c48dd86bb22991ae603784a30a8e149c4a584330c461c0404f83450d7223dc84a47ef8d221a4c621422180de128c2a387010a4e066c87d8683036e063411088b90c461b14346841f10ce21843ba87ef106a449480b871115fe3164485c5ed15f122e631185ad0d8a107c43388610eea1fbc41a88b924a2427c3889227187a17b40518a7118b229da45cc6230d1a107c1a290170e22229c6fb8b44914f188c9138e2b0142048c70684c68443188c346861918a2405c3888b210d22088435886bb8d22213c86086fa844318c471c41b780de088448584a30a8e1c04293819b036d16d687d90f2836f0634362841f1b1235b453a8b4b114e16d435981b68b6b18942ce88b8836f2d2c57e8d6d1b121b145a1884510ce1aec0f388210eea06d40db81230522131c1d985b4914f2bf40c690fb21e62c7c5a180a3114d242e110890b00de128c2a385270e02066c89986d30a7a42dc2ce84a30a8e149c312819b083e45ec45cc71b1dea13dc0fd80fd0c92439431783b3117145ee2a3868d0d9e29b48bd8333168945ee2ce8ce310a220942d88229144d44ce87d8f7886671c4419950a190ce028c3ba87ef1a0d242e11092c900de128c2a3852703361c04191841f226618944858af70d063b2431786712141252e31283cd1296131c02984689217189434185470d8a107c4228853121642dc764862f0ce245ec8eec71b0c9145ee6718b44a16f137c59e490b8d061b144338775108a208442984a30a8e149c0c687010d1a027c7158123098e0ecc1eb90bd11de1b3c4858acd229a0b8485b8b46a2674b24341818d0d8a107c87d884510ce214c41087750fde427c89292271c5624840918ec91c6e131c46782bd076611ac8a68ddd0b6a18dc9579294a24b2bbc69c8a62a1f7115421b8031004a007c27b88c888ab034422a8ef4a13f29b458b8d398146341e22781b90766048c26349219632028c537422180de1a34313916d12420884359c53d1685088649086b30866189c03785470d1a45b438086c5013e08841a286271b1235b448d8afd16861b5484f82e724092486359806f0a8e128c29389210da610c4219809f0a7a189c2a3868d202e1c448b68345120a2d1459e8de91a0d2486359862700de151c251852703361c0411086270a8e1a3480b8711068a248469c8aff15ee341e34891ea9243189c346868322da0d1449091251679248634184310866189c2a3868d202e1c44362809f03ce24846838ddd0c2e41fe73a8acc9a0f0d1431382e1240a1b541ae8d0720fd24861a286270d8a24845a6909f0c2e0b9c90286d4a1e7150c29e8c3893fb13944fe50cf8a7a433a5d8c53d0a862ec2867c543186542de35585c6a0ab14f42a18c3a8d672b24313806f0a8e1a3480b871122da0d14362841f1b12461c7bc86b30d762bf45a58b4304da1b547649225240a18bc93e86730cfa0b9c1708cdc8d6701bc346862722da151c80b871109723624348868d0c4e45b47bc91870d653de629e8543162d38562a18b1890eb151c251860f80ba016426344b9a30e362456483450c4e1b1420f8b2116b22bfc5a68b450a863b2471b86d50c5e09b491292050ce619f417382e119ba2b5492b8b5287a3155443a9148869b188c421406f89722cac1a685f7069a17c425c834d07a21c5c0378b230a6e2c9c30b86850d5e107c594860f1c2a3dca307c685083e183c59743d1869a17dc1e84ee78c6231648bd92cc87a301bc21c834d097217c47bc841f0bfa0f4237ec6890d9e0b84350868087a32cbc5938b13230e2ca45818c59077236a21a6c4b900de107c37e8351069a1a2c31188c5100a0f442a685ed1dcd3b3676682809dcf2c8c5978a69164a2ca430d8ffe900b188c87d47eb8c361fa21e8c6251dce44ca1a6c8050c4a1bf41a884b900de2c8c72e8b2d165e2c9c1a687eb164a14c4862434d80de12e459186250e3a0ddc04f90b71fb60f441a685311649201637e8351097201bc20f8439090a20127ffc555116d20167e386c5165a2cbc593918710093f1e313858e9f7f3efc62c46b38d8a1aca770c0e320a93a7630b92c111dd2ace3548cdc8dfb12e40378b2d15e21bf438d8ab31d3a12e41b08ac7125e2ca40378b23229a216c3e18ee116263e2e2a68fff1de93b8630b86c50a6a495a559c6fd0e3612e40378ab3164e188c8ee8f88956712e403786fd0e362c8c77086250a9a3bd47c5896d0a6e2aca7c5c6251fb53b862ce84b9165e01bc5968e5d1646107c58985350c1e2ca42f98b0311830ee486746fd8972) (q (ReplayFast.packedGroup 6 0x115442181b706662c7422a8b490c3a008c5a08b370a621b1c35d8b57125e0d845a7925715a11aee34186910d7315549a844558d76189c0db8333163a2d040118b3708760e841d7843901a2445c2fc85c308aa2c3428486b916ad1aee0db8b4100462cdc29883330876107c1a686bb10872d542f888d28d7706dc011833308760d34018843901c62d041d78485222e01bc3578b370a621dcc5598f928d73123c2aa85b5a15642cc2018ea688ab189c6e7444b8a7614c46164333804606dc037868d0c4a153c54c845506662cdc5aa8afb16822d246c485310b6a29cc1a2906b202e415c388844b10861ae22dac5310d8e187c3f48851229a37745a7892f16ad0cce03780230a9e1a342da871106651ae626381e71bc23f0a2dac8c91f110cce312802300de153c1ea8a9906660d14835844b0d72131c6f088a68897037404f892104fa42ea199ca990b69008e03784df116601bc2a384a30a4e06340db868d083e0ccc01188c50c2a189c3118351163a3de45398d891a464282011c33300de151c2518527031a06dc5aa8afb16822c747bc844b1692187435d892f169e4534011885107661dbc26381230e011aee3418f6c889706dc0378afb163a151c2518527031a1a3435d87111a462d5c34886830895232631390168d77188c80b9250866701bc2a384a30a4e1a3431286bb06651c0629e8e2a866706dc03784a30a8e149c4a5894d086210cc380809f11922d041998457125229cc5ab8b4916aa362494f49298c4a0d146f482ac866701bc2a387010946189419948c98946151c31283d506670ccc26347738d9e1dca459c4e300dd115606e86250a9e24a46dd8031005e007c1d684fb119106de03784e300de06dc06e84550ce3152c27b8671087600c4017801f075a2322338ca990ce111560db8c3108723e140db8c3108760ebc1d68031087212140718455222e01bc346841f16722c7c5a18b590c32155445b88b316a130c622a81b700de1a3420f86250a9e2ce45a1853118621c4480b8f891b123d4c5a54c3188aa06dc59c8b430a6201bc3128c3120ae18942a78b3916b215542988a9915fa248442181e7098e11a409180a10b1249d40dd4c3188aa2d0c0db86c500de2a6457e8b3916b214c42da8d892269230635585a90d01229e7708dbb005e3892421ca9907aa210a443c53d0a6e318235cc62500de41ac06e8ecb209d11560db8c5308723e1422a44b9962e14d45984455836e314c21d83ad003e00bc01880dd00de11546188439087600c42428fc7069620148c38343075e00bc0709117083e30ec0d08d3909721ae47738b3f166a155443244b9969a3b9c5a34455836e314c21c806f08aa06dc62988a70972167430b8345087600bc21c80e101c61a0c20f8c3b1181058e03c8162897306dc6298439090a10ec01788a7110e0d1407080d101c61a0c8c6820104da12e46318619230e2c545778b170bda079c2aa8f451635318e136841f20f112e620f84b9164217b47258b52910f107c369896d18c61a442f68e13110e3162453c1b7114e314e34181b70d8a01bc34686250a9e2a643388c530e2224bc1b090171f1230ec964918e98a701bc54c81b71b0a00b40188dbb01c60384629834504fa4632709cb3f0a622cd26c2c06f013e06dc06e862518a641ac85d854f068a2a643388c3b20ae36142d68843098e37847708dbb005e13944644d858c4a153c04f80dd20d642ec1a28a991b0a384c4218af7167a131c0f38de120fd384e312854f1876027c06e906b21762a641ea85ed08d2131c050812319c62144427876f1c262be47d18b3e9c274304706c631259937861708de10222443a6c2cc3b0a9e189457f8b4d168a0f542f681e7111e11a45a9812301421a4c83e86b09a73341c33985eb058e3372683d10f05860a02631cb330a622cf2629c06f153206dc33886c50b6a4b2461d8c438d063ef261ec1e7028130ee29e8537166130c62a58ef503ee23224b6c96d0a6214ec6184a998d1a18942a788c492db30ec29a8c628b0f123c2c349218cfe129c89646718a9e18943468670918346341368e448ce31c6c80b867091731a0c862445581c2152c22a48b39f1e2aca453c43b006210e40718281005e03848c686ef18a5210e1a286250742115c6dd82af01c60384450918c8ee70b8449a46718a9e189477a896d01c211522dac54f0c4a3e241ea88430dca11a46dd80e301a2038476680af003646320dbc6c500de1a3420f84a30a8e149c0c681b7118a185431386230c4a16d46c48b1f14ea150c85045b5836e16d403784a30a8e149c34688c506a2189431186270c2a0634362841f0ce21dcc453806f0d1a151c46286270c46189420f86c50946149c0c686150b6a19c42ce84e114ce230453248a7883e01bc36284a30a8e149c0c6868d118a185431386230c4a16d4338868310961b543f687771a722a623b9c6270d7329dc341911f045228c2338c68312422c6442586d50fda1ddc68345b58a8601bc2a3868d118a18943118e150b3a0d4431386151642299c34886b110a220942d88229144106e602d83e0836f01bc25185470a4e066c0c687010d1a107c0db8623037219c487d85b515fa2c7c5a1861911721ae41a290170bda1c444538b5116b236143b946b995fa2d0c0f38b1f0c46210c53a8437014603444598e13199119c60dc81b70c46) (ReplayFast.packedGroup 6 0x20a441d93450b614e3634185431f794e2e02e92dc90171a1440553898c4e231271ac0f101f238d243ec2b710f9311663b861d188933e60318cf8a70f454c12d5385839232229c1c09d058203921c3c475072a0fba1c0c38707021bca9c0c1c902913c360b0815f1e191c862a38720a6ff0d5c18e537d8c4e44329bdc0f100fd4de6176831ca6ef207c4a0537589c223da9b9c4a90ae613729b8c67d0cde0c3a9b7ce610b963a2a9b6c2dd05e54dae30b8825106e49ec9a2d06b044a09b41544c9388de324a3bfc2b90efd36de0ad8db6a15b154c856460b8c2e182a835c61720d50bc636582f09cdf18b473748ef8c2e23ba92ac62924a90e5e0ed8396808303ac0204179870605e26d9c70f1b653c3e2a28f0ea61b1b0c98651c780ce4d12708c065238d2e460498b9088c70194708446188c61bb42305369880e00f403e520780f60014126414382be324c2029105028600440019206a6cb024c3955361809e4512916c685245921ee343887aa6bf1c4c2b48596a6bb14d4422533b8e26151499d535ba23a04c29a9c1e1226d36ce34e8db2a6a30134043534b8ade165a91cc63f24714d0621885248adb15b48e151378a6e127409384b7226e173299fc35b06b2039299dc5670b2d25060f38940a673155441f533780a2458a99ac099013e119a999c09b013e14aa927c153061d31868c3924e8297052c18740b381f602ca25ccc61097119c629986709c3305840ad8e18a663076c1b84e139c2614e429f8be2a65f458c3ca53278c7a0a1a28cc5a50a31453e170914e9f271ab47c95325a44e192298ecb250ec62cc298cc1cf1ee10a5e13882969e1f158c91e4c839e1e39049a08e02811732a40458c82a6270f54234530d8d922baa985c3cb094a131a839c65722792ede310861b176d3df63548f7ca05f026c04e910e8a33188c28c4421a0e6108481752dd813e4b72982c1db0af94c0636693009a0732a46818c9ca60705f41905301a30e24c62548930a5fb1f3c29452f7869a10da979c271064d45fe1a68dba811745fc045828d19494bbe0e9811702ad485e0169216a5bb0e8401952d78876168c1d085c2a583423c16591f08a3300740188518a15b11dc85652bba44e163a957cfef05514aae9328a749a0745dc68152a98c1209d2951c3ad08693fee036811b1ff53b9e30c8ee6a53f453c94ec2c704b1423e165864298fb121c1fe4abd98fa2af2846c43308bd3a0e741908d0806423a6ffcdff1c814a567a2852aa4fb1a4497b8ce2a4eb1ab47b85273948229642478a48a4d71aac8c38680a40b04140e0918a9afb14ec6be4a57a40a394c9929024949f293c3b18a56a4d3033c0668370a4cb2ba41388b5498fb31f41388b9ea4af13242688216a49f1ab47be518785c6493a06dc0db230d494626c84cd0d01489e06780d10c8548169139204a49f0b94019524d85920962743c0671d0d49161908794a47707a491ac53b2457123c2c5520ba4162bea913c26704c23982912c6ad095a0b94340514f8d5a453a906d25b0a01481682993251cf947ae17583a2a31f055492c518d822604543404c6f94b20914637518781b20dc27d0c4af086d10be878920d085e43da7cec3bb0e7138767d08e1d080a3e728bdcaed0b3a235a8bccbab07722ee28b6c0cf019a0dca305c59d0c15342e2428d0aa25b0ef489651398ad224ba89acd5f092d3e267c48860a2674ccc37d4c4d989a14cc29a8c24989b313429f8c2e92ef154c4bb512d87762faa149c3b9052544961de83bb17c125367d1894ca24314d461b49298d8a14d4494511f8d521a042cac5a70b2943f61e384c68a1b197c2864e858b3a185c74250fb81ee08ea862c62508d142ee30f86171571333e29c85551bd2333c41f50b781f21252859c7c50e8d36a66d4906aa15703e415c91e6a1431c4489c509f906e107c7f95095877a0eec5f14d839b06208a685c09f1a1541fe1498a2ca0fb0ba468350798c4a3bfa835c59d0c19415e36792dd1a0d1ce63628738a09f08a44d1482b87761d8a3eec3bb0fb9202e425859d26051f7e12285ce8fbb202c785444d8fbe1132204c82b0fba10224b1c0ff0119254e4a98962a0531a1488f47798d8a1a1c87c87789f8718bc2a9806e9f7f1a0c6ee4fa3890610e27c9c4ab0d013e3e20f83b308bd3e26403850c9017202c3ff87629f0b1b1c3628c2c9afb123c6be4f71a4e6443a7b6c6c30d8a31f27a9c7e910e61bfa7a2c483086d318e9278762984744843584aa59846188430c8aa49847308c30d8a9298a331446318a729e17127441e4ecd893a4322765c01d00620f7a71cc655141938ae345929c9c272f7c29d8bf08d771b1435d4de9893a4bba54bcde90c32186c54b4de9986e18845574de18d262d4a6e7c2cf06f136162998f7096ff1a4434a869316fd34e621c8c6b890612140374c698d8e1b1459b4c638c422c72630c53b0a622c52629c4a11a2930c617382e900652ace04b92a8929b445c21c902909b9252e36386c518d124a6430880721910bc6345862305e124861d0843691a7234c30c861b153d234e55d8621188d22ce45986190c362a72459cab90c423112453c5a50b4243f2421c21704611aee36186c718d519c63638f0a88ab1fa43de837c8667078c0a040dd874210ea037c70f22f1008e037802301ba19c401181b7083e0ccc59b8b410a62)))) (q (q (ReplayFast.packedGroup 6 0x3ab26bfc2b505164f0c6bf8272995b07240e381c31d5a3abc7588cad04ee376a5e5c4711795347675d8d1d1d654a2620a85e125120ff294bc3a3252d50fe75d83031d5925f6a1e897ca8430704a10497d81ee01a423680971d724eb44be91db03860704a108ec4a75b0acc15a82b705723adc75a93ad1d8d50f62008ebd00a20ffca1dd41922c550e61308209056e11bc03480f901a2122c2428ec51d82025ca1c8eb10386476c8ec838708023af4a0c80bea873025c237806928620e1c3eb91d922fa476c12581c9038e0bb47568cad1d5d09dea188eb901f2099c01d807f0e76465c13b8eb5282e50e213bd4311d7203e4133803b00fe1d0c3d3873b232e09dc2e2943728733b1c24283871d8150de75c826701f20ae452282d305163ada13bc2771d821214a168ec686130c240688415006217841fe543580364a42a19c0f300fd50c620284011bb6343475e4a33851628caa17c3031d7550b6202847d07e950ae0c48316a853120c1d654278582509617f8eba881f0e541c98ebf1d7a103c5294e6d812a39b2a11d2851d5d50862698eaca83f0984a0eceb31d86506ea0b8ddb280f501c75d541983123aeaa0bc0f9057e09942028722909b0984145884ca50711bc761429b856e019c1cd807523ce081c1078eb305123adc14d9283050a0ce46835415887e10daa09c483281d50460ba8ebaa81f1c2c847416da81e3ac466c816d022e3abc0e38ec507061f948b6856903fd503e0df8eaf02ea4bbaa06c08d281705c475d54098b960e4423e83f6a80f062490053118bb24c42a02c40d07d5500e3889401a47219225ccc6c5173126d64da91578c4227a254fc61f0c3a2a7a4d7c61d135d3b5e25091569bb33b5c6ec53ff89aa132c34049ef91ca27ba9fec9a9024e29a25ccc6c70d922e629fdd2bd1ec13da69fd8f69088e3b0a9fdc44908823b029fcc75f1b6d33be66981b119dd4fde00f83fca7eb33540d88cf2a7e733bc0d88d4c87cb015c345868d07c94fc602d813687cb0e841f253ef80a604da9f6c15902654c7e2018dcaa5fb357c24a42058a7a0812863d18b08c628de00883ee934f07541a049a5934a078c0f08a36934b269c0f389a4a05f15f479d80e49f7304740cf4f258c3a2a22610c1890119294e028808892e715042a18c2092531864494496581a60324461820092b318a44ac4903893a049c25b48f9920623e448c842312e525562a085430a7a2554496896492e7027c04c809b14a625cc8638fb892e7027c04c809b14a63c924acc54f07aa4cd24abc97312b214c44ab49738a6a14ec4b944558d06115279dc6cd01ae034c04f809b25f93ca604c809d0dc21b941574f1b85220a3479d4ec98d0a3b22721c53d1c8522d645a8f1a9dbb3b747d781af1e513b7e3a5897da3b20e1a4bdc2e1205d258604e809b05c20d0249ec1af1dbd09e613c897c91cf24f44bd8961263e239a9f5c4c507c54fa6254852ca7cf00c401782ea9dff189c77f43998a9e0f541cc9254a2431b1430c85430fd12e5629e85411729386601784af242638642924cff8a7a2ef262fc6cb19fd2f1629e85371789112e225912118bd399e31583db1ccd4f962d2822d24a936862b98da0a26744cc1bd4d9d8a7a1fa26cbc68b0d1a36746cb8d9ea7c7339c42a53e1965a0ef458f53df81e603c46d34145820a05129eec457241d4f6e5a58a2f045229d28aaca27167a08a4536483380ba45541f147378e6e20ca127c24f070d4f6605582b0a7af2b640ca8b048f8f465c3e343e588ae0f929eac59b1f654da60799368a7a7084c9c553d18046149239cc6170e714f3e91c8d54a79b15e48e14a8b90762a2a8b7c0f922dd455e26e84e125c11f7e36191568a3b1a6c3ef43ad875a14746dd47038e0614929e5d2df050149869309246a7931a042f59153279143a600e90e8a7930b1c1828256a78f014c05b53c581fe07f2630cc610065385e1db853f0c3a385a951c4a925453dfe0e281bf038e3dfa724c0f11c911af636e86d90552340a1c2c6bd0709392607a80f91c91401e07980ef200d4f0e9d4826723ad41d625182e1033a41d29e0c68d0d9a151c37953bf8aaa1742059c6ed0de20ab2025c04b0165360e299849d0b3a0ef402384231b054ede34389c09daf4efc9db8ed6822b044408a8526a77f06c476b4ed1836206a4768472388fa1c8a9dec0e900fd4eee1628286a7731a6c9b6c24526d93cae34385410fd13c7675a8f1d03563caa76bcee303523b5a9dbc1af1f694ed60278842a75300ec9d453b3a42e04ba9d8d18d025d4ebe96f827ea75b08643a951d7a3ae0b429d5c5d70d014ea6133807aa74f250c64853a5806e01f29d1c41f0a494e860cf8f0d80364e8270cc1d7033d38067868e191c0108e602e8033079608e28b7c2b922de1dfa9d0c02f07c147ae018802f23d545c604a82b5051645c23e6c7cd0e990b0610c82c104ad2f4e9c3825d0236037c0ab420381fe080a4fdc00d00260e6a4eec9fb17a6078c4ee49fb83ce07844fd539f87423d1217bc06500ce0bda666c62719994e762a285670a4d4e6e164825ca73315044cb53978a8e1e129a1c0f1268601fa11cc05d04714e5629e8140a72715049c8c12709754b8e34292e30ca6194488a46f98d2618c437c47698ed212ea21ac48308694e3e3178fc6a68b14dc3f44ddd8d06150c6ee483b8b3a) (q (ReplayFast.packedGroup 6 0x331466183311d7e104445643318bd23ad40c1840f1d8d060e0b6811b02323314661931103063adc321811902364c44017802d0e0e1a0414382810b560cc431385bb0561060e01781170232046c0b68027004201dc0728cc5198617a475a931109b6039c0338eaf012628cc136842d0e163b140e3836f1026060c8578ec0885b01dc22e83011d75060e0e38507211e1bd42b0416d8bd23ad403381171d5e024c519846b1cd6060c0b68ebf081e3b1c24584850e5a3b0a207d41f1d7105b60c185e91d6a39ac0b68eb708d6034403381171d5e024c5198487090212247628ec11d8e071c28387590f4210b420782498492376a0c1ce6b02da3adc08b8eaf0236060c75f848709021224762852d1d8246d476341839d8617a475a8e6b02da3adc2358067022e3abc0498a3303063b1c24584850e5b3b1476081c71a561cb20c1c20f08d6045c7578a33003600542e5878d1cda43740e381831d8a0e542418ec082db1db40b68eba8edb1db4241802d00460a1a0c1c46b01a20fc442e83ff0306376a3b6c1171d5e024c519846b0bd23ad4033836f0eda040c0168ec1050e0c8c4cc90e189a63b12857cdbb086e152429344db89b63b1423b8c971d81136e761846f09b63afa735c2431d8517a6a178e6a8bcb17942f48680a157330c66286a9275539ae0168256946728cc159802d04ae50945194d2b880a50f46ed4a3394663ad20b6c30102d92f2e0e18bca98433ad42ee8a448ecb09949bd4463a1b6140c2ae423b8486019c1238eb1083a457475e823b08023b1445e8bca857f3ad41048ebf002a1e348fd917d21ba11f415f85cb00ce091c758940907ee3af4006805108c63b14761824328422812231c2471d62070c8ed80e7011102063c691a121ba1cec1f8800701010eb615e92a884773ae42e2823b280e3acc1308ebb1d6a06240469163019e39aa11dc2471d62508411d93ad0b8a091c758897d1d8211bc121806900d6331466182250eca118c75b83ad1d8e172c5228eb4875b033c2418645244e0eb438292df05020a1c1a282b08ecb120c04f846f00d201dc07287651d6a172c8ba8ec68ecb01dc9c182c91d6e3b1c04a828b2155118e04a828b23cd0ea623183ee8477501c75940778eca42bc6ed823b07fe3b0c1218c211d7e01dc75a81bd01c2033423890e102b24b0c0438eb3003e0ff42e283a91a5543868578ddb04760ffc06690e1281a3ab2870c1d500ee3ad45198eaf1d8611c41219364a15f08ec1ff8ec30486308475f80771d6a03842038ebd236e133c2ed84d71d8a3b1c75690e1289a0afc9b2938084773b0c11d84710ecb3b146108309899e3afa11dcec3048606f411d81cf1d620c246ed81d903aa076c75692a51d8a42bc8fa8765233f1fe443450af87523b0c1218c211d7e01dc75a81bd019a056420992c31d6634ae03a8eb886130c241d4c09327010c2603b8eb514663b0c121823b00ee3ad40de83f30493099475c424381e603dc695423b8b8a308475f823b1bb610546108ebf1d8603841fe9271073e0ea47608461257a07540ed8eaf0a5a3b142838be0847717146108ebf1d8601dc75a8067037a0384121919f07fa49c41cf8ec1012e4af411d424380ee3ad41248243289a42bc1845209a36e3af28cfcc2108223afa610cc212895460e200917298433b0c0e78eb108de03dc0a18ddb019a10746108ebaa1c311ec75f847f08ee3b1c76083a707d542be8c180829a6b03d40788d2b9d62091c6ed475381e24ea2184c1cf03b207547588d351d5901de0ec8077215e1d4c7638ead019a037c1848ebf21c21714a13430981be0c242f082588ea71d4c066801d00ee50648cf4077a89e3ab46ed807701de057c6958ec70ea60844759803b00f61cec3ad81bd28a134ae6ed815f1a5600ec9048eb29a57513403b80ef253634ac9c0c1d51d5d42be06f8257019a42ba03bc0cd01be4e04756944300ee514c12b801d2816467aa29d381287d510e9c08ead019a037c0ac944d1bb6467c00e942f04ad4e06a2193811bb6513403b5443819a037c12b801d288605648cf944d1bb5510e06f825d0bc2037c12e85dd288551468fa81d52549510e75f80df04ae0074066807701120b0475b8095037a3b1c23e82bd07fe091ca218eb0a70351442e285dd0bc23b1c75f90e1819a438475e82ed1d8611f41c8840107e21f540ea81db220a4a949c08ec4a8a3033406f942784b242be00e90ae80ef037c03b942504b901dea2585dd1d8e178475f847d1bb601dc06f825704223acc6ed814784ce3ae203bcebf1d8e17140de82ed028e1d9486e83f507ee01dc00680111c220af4a13475381be1d4aa26d44d289f073c758544d82be512e0ec8eaca893135c75f529b85da0b0475b82bd012a037c12b82111d66007412e81bd019a4a6c044830907fe3afc23e9443a18e03dc761529b9bb621c423e9442a4df101476152099bb603bc06f821124de4b6475f85c50bba3b1c23e920925363af269acd351d5d511e1768256a88b03cc67c54438bc23afaa13d4271d6d44462368393085139ae00e825894670adc75c478985960fac244802b01c90026004800b0f111d8607c82b3058e0b0c75a8eb72836507c7598e6b222228ca128c2510ec233eaa20c4cf1d89281e1338a0685a70ad414582d2843b082c15d82630499086e10d821d198a330c9ff53c382ae) (ReplayFast.packedGroup 6 0x86e8a9825882e3086c76381711d7e10541f5801f287505c610d8ec71d724eb47618243048e3ac40b88ead03820194237841d04ee056499b92011d7a3acc20082bf23b647641b783f11d6a098411d42bf812a22f475b8261184109de1238eb102e23ab476182431d724eb420e846f03820afc13b90c6857f3ae49d681711d5a3b0c23782471d620704121841d001a0ea413bc4011d7a506499b421b9d72086c75f8ec3057e3ad4a0f8276843718bc75c93ad048e3ac40b88ead0382105475d821b1d6a0fe404a809701263adc7608eaf24e2171400484cf05da0fd21fcd4411d86090c23981711d5a019475c93ad048e3ac40e08759102e3aec20a85831e6e10fc1fc84631d810fe676192bd03124cda10dccc519861784944889f04360eac7c9825a82e33aec00a817122250afea0c82be87e311bc2008daa857f10741238eb112fa3b04237808d22ba458c1b78eb901a23af400f91d908021fd4a0a90b684ef3afc20e82771d6a506c15f8eb284ef107413b87a523b250641b7c46f011a45748b180cf1d7a0074200839104b217141f842778efe0ddc75d82ff285501fe75f8eb500fe3acc13b8ec7282e376c20e82be80ff0adc034824308d6506c763848509163b047628097072a34ac8c9801500ee070c0e48eb11d5a091c6ed83870fae43748be8745010601fc0ac836e84ef0adc2428ec109163b146958097048611aca1c8ddb007609dc67c81c31d61086676384851d82122c7628d2b072a025c034824308d6084410c8eb31d6e0ad48c98cad039250fa1b7c2ed02ad0cc69678eae85b30e7ca02416d8bc2086c12c411b83864b4200ac02f02da3afc08d8eaf002a11ac23d84751d8a3b0414dc5211b750056761801508ba3ac200ac47d07f20a6c763836f1cd60cc475a816d1d7e005475680651466091ca188ddb1d72437c16c87d721ba45f43a28303027e020a16cc16d1d7e0cc475a943105363b1c16c8ec51d7211f41238ddb10fa17141c394131d8111f61988eb508ba3ac4123824888bb0fe414d8ec706de39ac0b68ebf002a3ab45198103003607040a1918b2232376a14dceb902da3afc1988eb50b9639ac00a8ead1466507c14d81c11d62091c6ed94171d850fe61988eb502da3afc1658ec70b963ae43b08ec287e715fc24942d9805a0b6475a82c7288e0fca1fad285243a1c5449c43f385b23ad400a8ead0392046c7578a33020639ac39480951d6e0cf4714439b8b8a096216cc2d91d710dbe08d8eaf005e00b404a80971d6e0dbc76042d9802a3ab40e48a330206006c69a82d91bb60fcc763839b2232462a1cdc02d012a3adc1cd93ba87e734d400a8ead039205b475f8a330b96507c14d439b82360cf475742d99a6a005475681c902da3afc08d8eaf146600bc01682650536172c76382d9012a025c75b8ec1058a0dbe2428287033a36ea16cc0151d5a28cc0e48ebb0206462c394815902be0bb46d28eb08537486c4fd83f6823705b475f80151d5a01945198093038a0cc475a8eb9023634d42e2829b1d8a11ec395875902b243741fa83f707fe004c1c8839b1d7a099499b8dda853705b475f928306de3b1c385802705b2008403b8015031a00bc00d829b05da0dd46188f468537024c00a8ead038a3ae469a829a82370dbc76380151d5a0714049816d1d7e01945198eb91a6a0fcc3ac90dd023612147608ec3072a34ac1f7411b802a3ab403b836f1d8e3ae416c940f1d8a009c01080e51a6a0714519809300ca0fcc3ac8817005e489c37a85610a06141c08d43f385b20dbc763816d1d7e0084013807708d611ec072912f1d890b6616c836f86623ad400a8ead038a024c0b68ebf08fa0dbc75c4331805a0b1ca1282568537040c519872882db0fe46ed83310b8a05b417680151d5a28cc0178cc51986136c75a8ebb053602ec0e481c1038a04fc7628eb11d5e121c1c1811d023e4a1475b8eb9041e099412691a10e760fcc041429b89b63ad475c8a331a6a117419885c507f2376c1328e6d1d6e05b4176829b0bd2024c1bb94228bd334d414d82d70016389c3d244db8bc20cc21fcc33107f2006ca1d445d899e10b676184711d890cc6017833108220ff2207c33d1d6d0cc60b682ed002a3ab4519810300360344235848709023b147608ec30392025c1218ebb2316056420880870fca376c0af8eb082db00547568a33020605b4235848709023b147608ec30392025c121872882db3b0ca208243005e10441fe85c5095a00547568a330206331466181c908e21ca404980091d5e3ad408e85e480ff05b403f430384ca1d940b6c005049500560b6801505b30b2c7634015802a3ae208dcdbb1d81005600a8eb51d76046408d802d060642ac12d401582da033c00d801504ca507c6ed82d91d7d005669a833102da038c08b8eaf012628cc01784d31d8a11fc00a8ddb06de3afc20785c5082a0ff2207cd351cda0b0c75b436f9a6a172c03a941c802b0cc403381171d5e024c51991db23b228148be836f1d7e172c990801486df0cc408b8eaf012628cc0b680e3023604640178cc519860dbc1f9c3ff11590dbe1f98cf90b8a00f49044331822e060e75781c721c105b6a2481831d8e0cc4013802100ee05b407280e70bd23ad408b8eaf012628cc2e5847d06de3ac40df921b26450dbe0738247256a50c43918dda866305b408d8119005e))) (q (ReplayFast.packedGroup 6 0x16be42286590b5d15869b687370a39157e30687b5064d147e1a386272781145e38192ea89b704440e581a0890f03f423ec0530161118e23184e316b1118e5ab854f1642151c35d86190d0614bc7de445d8caa265a226c5eb0c5e042a216c53b091e113491544159cfa421c2039082881f103c20a8e3f04c63fda20ac26704c238f2207cfe91c7609947f2440b867a147a1fcc04f22c50fd6364899687e30ebc21d439b8a9e41e21c9c6250e36432a1b8c71b24ed0dbe30b880a86630f5c1f6430b8cb24342181cb31046b0c0c11a8d548613078477c43058caa19442a0924a846b08d4181c691167508d631c8234857f18b415382b10de20d147e98464849711a42328249874236ea11fc651188508662a08218846b1a4c62e86930d2a2ddc1ab8bc906c22e5c26f8c4b0cae19542a086b710a2216c3d987fd0f860ca47e684b68433049c9254183805e08fa0b8c127164505b67cc8f5902ba3a3a0a3c1cb278904fe04882b5051a479a05ec4a30d22131c1d98e9c80ff1b8c370845e80f70154824407785964b2a01ac1590266320a00ac45701b9002e08881a0801301348df400781ee46ca002c3932559000e00193ad1d71000e01a800325063afc00380052569001e0b881010069001623894408007001475a8003284a05c46ed9165028e3aca001c0051d6a001c75681711bb6000c0ac815f1d763ac417f8da48007001c7568003046a000c15f87430f4e1cec8cb80071d5a071475780051d6a3ae400a8009060a0c2c10c8ebf00163acc181803501ce0b4a005c035256a033c06580c9002a3314661821100fe3af41cd83f0801300d400182bf0e761e4c0038ead038a3abc0028eb51d72039c06781711bb6005403b92cf1d6e34741058d7e8007001475a8009000e3ab401a80e702e2376c03191b1000600ec7088eb305da05b2004c015012a024c1844005800e3ab401a80e7019e05c46ed801500ee060c0028eb30412002439d87932342092c1768ebb00163ae46bf8eb700f60e0c758887101260cc203dc1711bb601dc0028eb3041200d407380cf0306002439d91a104960bb400587931d7235fc75b824d000e3ab405e9285238e0714757400b800e3ab40028eb30412060c004873b2342092c75d803501ce05c46ed806302be04fc758878b0706002a004c0051d6608240b88ddb0076060c0038ead006a039c068807b02be3aec75892b5047a090c75c8ebd1d7e08648db85c525f647cc00440058306001c7568035019605c46ed80150492057c75892b506de1cec11e8ebd000a1e348be90dd06e2025404b8eb727a63b021b8c1711bb600d40038ead02be3ac495a80e721363b142678ebf080a434c1214005830600d40038ead02e2376c124815f1d624ad41b7873b047a3af402e80051d760e0c0ac8db0800b05c46ed823d1d7a00d406580c9002a081c002803304860e7c75f436f82e2376c0038ead04923aec0af8eb10706060c01a80e700c600548d0800b0f1604fc0e287d906133abc181d2cf1d6d002e04a809300163adc7578983049509260c1803501ce3ae418183770e7e060c01a80e702e2376c03d82bf00020922181ceb90306001c7568035019e05c46ed8077017a09240e281c903823abc7628eb1256a0afc39d91a104323afca0b8ec712f21c2c17683710fb2103a15fc035000e3ab40e08eb1256a072476280e702e2376c04194310611092675c80071d5a05c47438dda817b001c756803501ce05c46ed8095012602f475b8eaf130646120c1c171049105b61088035019e095a03fc211252d004e2c1855e800f5124003873b232e01fc75c816d1d6a0adc0b88ddb006a09948d080151d86040423783ef0026092c1768cd91d7501fe0b8926f1bb5001e00a8077000e50440ab40079d7205b475a82ed21c20adc0b88ddb04ca00d423d807f03863ac495a943104860c0c00391c90f1901fe01a80e702e2376c0318ec3080a01fa0b6c01500ee5044a17815680ff437c0008242806b00d403f8ebf030601fca244035857e3adc03f8ebf00e201dc9538eb9006a3ad415b8d3502e2376c031816d00fe3afc2408ec1012e09948f3828901c60afc75b8cc51986132c26a93ca857f3b0c0b6807f1d7e3ae401a8eb5056e05c46ed82651a6a018c03b80951cda476c2e291f9047a3af41cf82bf24e24b841fe8ec11d8e038c304916f06ee1e6215fc1711bb63ae401a8eb504ca3b0c8fc823d1d7a01fc2058ebe847b00f42039432846b0704758421989ae060e2678ead03923b120b6c42d00fe0c2209fc2ed002a01dc0ac813f278501fe76183e91d7200d475a82b702e2376c1328d3500ee505c03f840508de3b1c0c18eb7013a0b14072806d1d5a08d443f816c830700d475a81711bb63ae413294171d8e0fa403f82cb043208d475691af0136060a11ac2cb002a01dc6628cc3038a07247578ec50136039432386451bf61bcc28b81a0843300d475a809508de05c46ed84051d720adc1328d3502db018c86f4035858e3b0c75c81711bb605b475f82190b8a177476382b9057e00d41338d1c806b34d40b88ddb048600d4003803d0076217475e8eb30fae170410887a7047a08d215fc1711bb61cec8cb942c843305b475f8eb902e2376c03b92d91d6600ec13382430e861e9ca1b82590432261a13bc4c107b9090e2029432847701c4072802b07f9) (q (ReplayFast.packedGroup 6 0x444228fc71d0a3d38ee2379182846b15fc11a400982fe002271cc54f21f9022e8ce808a9c4f03c48034e1781d24e926fdc037277937a63138c4a96ab15345aa4ddb8a8e48fa6e9c6a5279936a63618d6880d701ac9b04da58c4e4aba086c4010219359624193049a6f189c1584d318a7240823bcc61d0ef134ae30b901a9a071b3c6814d1d8a924232498c6cd1261312e1a382b09793185c6d448a78b46229a5abc5331bd1230617188c096ab1c7c76a4b4f8c4a3b92177c2ef19112d261198237042602ca5a0c0fd241d2cde3418b38965701648a24b1d88ae1d22586c1d5254d2bee29090f695cf0b149184ad1a6b24272163c2c704b927660f181e713b129ce29d83bd24c111163418444940b3b6489d4445893a219c338880d088a142a0fbc37b1a6e338a042c91916aa07dc0428a04945b14e471c899683ef021457d81f703ce2d02102c1e7040924665e484f1145a272c0fb8b410a7a3472204d279128102160428b4925722464317840910822d5a48cc08516922456311858e881302145a492b9145a02145a485ed169e453442787ab0d2602145a485ed169e0d441ab8ae726da2b42042c40916aa34ac0428b0d122a29cc916885106ae4a2a48ac085122a1c2c7e34915810a2c3435293cd08122d54695891512320d5c4978351267e2b445a78ae70d2a45346e982dd132e2144539861d0f662c74193826d25192c361a88d30810b07dc5a0840916aa1a14042871d1a56348c5ab8da50d221ac44288853132e48b4625861d14e62c741a38d350aaa2cdc25485490a4e149437980230866198c8f684dd1f8e1c6620883ea881313c451685f1169e166c38c8d2b03ee2d044e581e30bfa2c3403c8409163a2a646b28b2a8e3317c438c4d1d83ee2d040f185fd09c62c3459580791ac91c665a78d311a5617f45868719147e2c7238ccae71a62376c59587191a39376e5168685010a34ac1cd834714e6187c87c88a48e3307dc5a081e30c4a17f45868a2d010a34ac89b83bb024e2cdc25d854910021c6441488a514e5102624784089ba7187c4cb4db18aee470a6d5c6270f1a0ac2204c8d7077210226d2c5531a6935fe0c6852a9acb0eec09387689a874e3c28e4d35832e2d5a695c1f70a7a2d0268ec4f11395094e129822299b309f48874cc58a9a317a661c537032a3e22656c5a124a9318e0f0837a84331a1c10c4c558c5a405a610c68b268d281677c8afa93f701dc6aa4805890a35520fbc9fb03ee13a45aa41f783ee2c7429f84e7161a0edc27589cb140a20144978b4f0d261ac442887fd27212016610880516a930860fb8b1d0a86348c2738b0d0bee17c45a48a3f169d2f262fb8b48947f1a142cd861d21f2235a0fbca3f03ed2e5e5bb86250e3607bc0fa940083ef13a45aa81f7140a2d3c57d914d10b61f0c7c54a3f940a24bc40285f116a920165ab8691179207dc57d8a3f140a1c6c4028b1d16ee077426f84eb1cea2cac4e581fb15a21ad407e8b370c9243c478784a9244e176c01191ed24b120164fd88050a86139c58683b7172d20165ab87fd1c6107de2738b0d18aa348c5ab81f70de214bc2a5854d0a8a2cac58e8b37076e385c24e8b49141a20146108c5083ef31540fb8b5698ab315448c8915140a139c6568b1d161a24bc5a786930a9615145958b37076e318a62ac919122a31545028ef498ab07e462a4cad8e3615345bb8ed518ab07c49e741f7947e1a0c50286c319c62144429876f0ffa021462a8b1d16ee07740fb84df13962cac0938541263606d459b818d1e1d315621f8543108a314430e892b0d162d2251fc4e7161a188c312862716922c7453983b918aa28fc428882520fd31563118b490c4a2c742738b0d140a24bc5a7859b11ae20a442b914c989718543128b1d0a8621121b8c68d06e130863138b57140a1c6c67188510ffa308458e854d08be43341d985250ec62cda610cc210ec6479459b40858d9e1b344a1808515ce065459b4bc993f62d5c3488a051792308458e8b7703ba07c457d8e9b06f530861db83bd161a17e45a44bc98a822d5c34886b110a21ff45cbc4bb024e13ac4e54b778e3615342cb4a3f99c62d5a502c71b140a192431784e916aa154c2b4810b16ad28f66288996946702ac2174a058ad22d5c3118b490c4a2c742738b0d09d22d5426f8e17165527ee26f8b2a933321d46e9498787ba0f8c02b90f088cf152431484330792119a3cec2e1023a478a14cc0a30a861e7414c49838d0a1a1c5f9497d8d121a7c95186809273046417548bd85620a9c1a293ba8ec313143b0489f812a480a43fc05b27d521c69f391ce9017016c262935a8fcb11cc77747d9898a04ca10dc30f058e086a3ebcff91f0e057c730437383aa0dca3dac59b18a91e662aa913a8f271b2416e8846892b11bc24a45819f7e338c0cb885b0b0235923c6c233046e189c8c4477f88320f722c3c53b0b0d050e23781428efb185c7ce476d8d1639bc98047658bba4e6a286d14910e61ecc404850d06510926241824888f3067c0d281d70a49001623c80048e6f3a5c2218e948e571cac39b8a468ec3016c80283e28eb3028414684208e7f2c041de8b028e6f28f439583b7147d1cb602d916a8e571df451e47239652049c4e4470381fa02d232cc05722d5191623485491b761182222c441088a350a306c477256117a6121846f2699) (ReplayFast.packedGroup 6 0x3c25486f10b02149c2a984090c9639741d78b4515fe2bac29e81e70f69192e20486f10952160429385e3068e0d14007864b09ca0ebc4ee86830aa62d14575853d0f6b1b240a047358d9235a2325c3af16b110262c085e3068e1cd457e86f10952149c2a985e3001e10243da85e30d651026325913d08122d0a3dac6c3187a2d0a39ac735001e1ed239ac735068e2bd239ac6f1095216042938553068e0d141d789e90de212a42c085270aa6003c34186c30a7a30f22c0c00f0b02154c39a894f1f7e14f41a38345075e27a672f8eb2929f0d141a383af129e14f45a2494f868a0d1c1d78aeb068a0d1c1d78aff001e1cd43418347068a0ebc36487e9103616042a9894116891cd62c085530bc60d1c39a48b78f62195c194473595fa2d0c4a081e70e6921ee83983288b030d142f18347001e21ec27084ef0b020ebc5ac86c3116e2cb22c0c4a9068a47b426e887b09de104c270834703fe178c1d7800f0b0227741908133006a27bc79845818d86338c7df885101b616047958b2490f712a43788525068a47b426e86eb0dba21ea2f2c6eb0dba179243dc3a709023adc45647b58a7a3efa2fdc53d18850ebe37886e50ae61e1435283ae8bc70d141a386f10dca1a7c27485e30ae61e141d7c3af1d8d178e1a285e309c6003c1a385fb172a2b6c5758add15c21b0c2c585fd15b117ee37884e31ef21b242fd87b51e561ef41bd81e103ce1eee27889c48f6b1b245978b2503ce0dec6b487bd0f76192c32787b3218244f474b83288bf72bbc57a8af10d0e212c414858b15da17ec2fa8af70f6a2be22c5cf2b10361a1c1db848f10f6162c0d88450916f1a1c79587bd1036150436a8777116e2bd463189c4916f22dc89f89ba916f150437881e3024e44ec74b81b48bc70d1c1a2800f0bc5226633e821a8bc713a427881ff09c604cc35f86f11d6217f434f84a90dd61b742fb85f1129e237464185530aea119c975841f010a273c45b89c888cf3ee4895819e81b7150467f400f801e17f406d444d8c0609d206dc00f01b60d142f1855313ee0ebc22686171a6911362fc85530dca1bbc8d1810b1699095634b846681b7003c2fc8d6c804b473c456400f81b6003c01284f11ad900963788345089a178c75885750ac627dc1d786ad04aa12a42808899068e1bc41a28e1926661bac36e86ef0d7e17c410d8025230d253e37886ef0edb4bc499b8468889b036c00785e30de20d14758856313ee0ebc12a8ead163e13c4099834703fe0d1435f9269011a320c4f5861713d10a9e35785fe81b7003c1a285e30aa627dc1d781971dde2d32012d249015a0a9c02e8468801f178c26786f1068a158c2a989f7075e1ab475684a926660d1c36e85f701b60094761894f178238ac2d082fb0eda11340074bc19d822bfc905810a977f2efc3188bc09d83065c5a28ed91281253e3788347068a3ab44fb83af0bc60094761856309524ccc4a7876d0b423a6e0428afd16b22d0c5a886970c62119e0f39132804b27dc25483450de21bac0188025005e007c2d1847925ba119c49840db8bc617dc37883451d6215d42a989f7075e1ab475684a926660d1c37586dd01b63a6c33e8fb925d6119c1d0876d1d81119e33e85e30aa60d144fb83af1d5a12a437893330dd61b7437286ef0b860a94117918708ce3b0274dce2b043521b659e81e715ed178e4fb84a9068a1bc491e91ed24b2149437586dd03aa3ee4208886c875f12a437886eb0dca15cc6d087851d720da4292848523da0ebc0cf9259005a33d42f185f90b5527de1a283470de21b944fb85731daa1e125e7cf17179d3a5e2a9919084ab138c74d8fc90de20d1427084a90dd61b9477282550ae64e5c75c91ed19ea496212ac3471dca0d1479b80db0dba1bac3788e9b1c323b1435684a926663d1c74b83311d6200cc8c3830f024209548094e978de20d142728e9710c63e2c7c445e58bca0c3a7c5c4cf247a075409c4f899d360d1c772834501b61b943788fc909521bbc26f8eb124b215d492482a7015642c48174f4789c23a5c2ff4f3789ca0d1c1904ee5868a0d1c3728ee506d93bbe30b80849dcb15cc9cb8ed58d4a3b1e0ea90be9d8b1ab425482e322a63ac41874ebd9e1a131a74dce9b099e2b246ed4e9b8de20d1c1a28ead09be138c58f8aef1d36139475884a924b23af4263851703063d1275ec6f1068a3a5c27084a91d7a3c3423c4ebd8de20d1c1a28ead1d62137c2718b1f15de3a6c254939f24b13a6e5628e7b162d3a5e7568ebd07aa0d142718e9b1d2e3b0e2a98ec19642065c58f4e978de2376c1a28eb11d7a0f542548e97068e3af41a283d51d361ab41b64ebd89521bc426384e51d8219bc2688ebc9d831bc4270834509c612a426384e51d623b0c2d088dd0ae63b02761c6eb0dba399c9d84ec1868e1bac36e867d0b4227dc190821a93ef0d141a3836c93b327645e781e113ed3afe8b18c829d7b399c08a812e9d77104426e4eb989521e1468a8eb783aa3ee275aceb111b93ace8a48b449d63134c8f6923c8d531aa434f85fe9d5f06349294ead8c32021274dc4a90ae64e5c3528ddb23da3a5e56484dc9d2b19cc33586790cfe0a7a2bcc579256d11e623c852a9cdf04740d249038a66240a64bc3af192d39b629c92229c3310cc70c42978c360a5a35ec6cf0d7939ae23990b6911311d44444e3d8882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc08d8d92975f075419d8fb890fb101443e4adb8de20e340f98076941b1a348d349efa17a430c78a48f98046376a46bca31119f08a453b47dd8d8628fa3ddcf1b00051ea61b68c311ee115962a285650a511dd60ec81568e9f025415a91da8d0f22243d48386827b119409e845e8813102461f86211569102630f861d15390c6e85d8ab50c3631da182c183119d0c0e2cd88d684330b943a741718d2e155489e406f83c644da007c31b09c60d140078219187601bc56e85fd15b21a1c2fb8ae30efa0212037c31b09c6003c0378195164613c4007831b00de065410c8b3113860d1c0ff834502e2079c259812702663cfa0b8caf3032a2b5a037c31b13de08640078345068e10243dd84e300de2b5c278830480df13c42a984e30d3e17f408f87bb00de02140ff81e71a2e17f44de8c3b0266270478c877d0bee267a037c69f0bfa154c08f87bb03d207fc27181331e321c8c0b8855503d207fc0998f1902e217f461d8303024e1dd4597806f010a1f742fb8b268fbb18bc68d8d17147e3b2439c8b13083e0ecc90a47bb95ea2b8459884f1138a078427191371649102618d8219001e0d1c20487dd15ea07843dd47dd8bfa17dc27188f903ce2bcc57687dd15e123e659e8b3309c62bdc47c8b26823f06940d18fcb023e00bc07083fd09b9102618d8345001e0864204464d89e226f2204c5fd187602142048b070c9a20f62fb8b3c8c9b1a143be84e3164910260428b99081217dc59986850c2e0502204c40925b51446342873888131ecc4048f0b107a143c326865f0fd2181c19684e315b9092e37886ef04950c6e1a382190636003c59c8b4315fa079c61d92a1068a2ba40ca87b310120ca4195864f0cbe4c1c204851093df0c6c10c800f0be22d0c59c89ef0aa615544978b5893df0c6c2f8834515d2003c59c8195068e2bf410c8b4303ce4a844f5c7b310120ca432f883c8f07075c0d14775960e2c0c4de81e7226d0c164dd81e306091dc6352839f0af20ff22f2c041239a1e0a2e6c2bf0c910c6e18d8219001e0d141a389eb0b9a2b8456b8adf0bca139456e45e583ce3aac2c645cd801e086418d85cd0eea2cc42f28b248b9b003c1a385cd13d22bca2e6c9eb068e0c6c3b885cc8eeb13944f5477183ce17944f745cd8b9a1dc43ba87ff0f8216341bd89ef89ca2bc24f5c219001e0d1c18d834513d626e44e189c5137606540f38a0d0e0127ae1a289eb068e27bc56b49eb8432003c1a3831b13d62bd459881e10b9a28363ba914693d7003c1a3831b03c627ac77c8af293ef1a4c59a49eb83c617347db877091f33c2c78489408bc703fc284431b84320c6c007834711f2178c59289e915e123e657989e91661178e4f581950432003c61d89eb0d92310c35b88510f6620242f1921e8c0b2b2c4f48ac086371b743788347068a003c10c86af0246181418d84a10de2131c1d98c3b010a23e457b886d1df123e63418738863713940ff84e111ee1284263930b111e0f6c18d88f913ed0c6e27281ff09c22b2c5618ac506362b040f3848f201d27de2509187126a38ac9218803034603840eb83fd231d06b607681ac93df0d1410c8ae11e3e26e24f5c345068e2b5c10c8ae113d3079c77c4605868e0d143028ad7043239ec57047fb8b3e1472302c219001e0d1c4f489eb178a2bcc0ca849d0c091e4e2aa87fa8c0b0b7436486950d06265c35888510f661e4c1968605010927ae1a3821913d2003c04281230d2a1ac442887b3178a1b244cb86170c320c540ca8bbb175e223c5e349e99cea27a43d981a9062927a642890bc90f7073c85f48798bee2cca407c80f101a1edc43c887a9397065459c48e591ca2cba4a7c4df026522e645c8084912700bc00f8136900719f47a847fb832a14dc286421989d608623cec0d5230e1e723dad11d27e11e7635691a48ab303a4987453382e2270a182caf3137644dc5784303860626e20d6c44303590c0e0938adc835b11b40d642df8baa46da10cc303043213a426f800f068a0a2418289c3138226e44e68533032a14342ad85590d22224c37a81f70f6a1ac442081e510a21ecc194832b05be0af4301889e860b07843ce87fb15d20c1456f47fb83c244dc0fb8b388f3b07dc59643038432137c27384e9001e0d141a386f10dca1bbc1818b2d0bcf0c244e043038a820c0c32588e5024e15a44e189b9137a06543ce85e706d226dc18a913121791e7624e86c7141a12d46c287fb0f620cac30389ca8bcf0ecc1db89bf0b2e179c2344303860626e456f81e11d56240a181c57f06062ce49a989cc8607179418189c30d62078491b45e58b1a06543fd88030f62216492083288433003c1a2834709be2bcc5788ad713761b1c299849d032a240c10c87fb100e1ec428885e3865610263038084860b049c4d5400f868a0d1c00785e308120c1426f83af15fe17942a08af08bcb3efc57e4305881213ac1a284df068e0ebc00785e5060a1ed4093879d165d0c162f2840909d6178c1a284df1cba0d1c1d7800f09be0c143dac9cf24ba2702182c4df0f3a2bac59786c9060a4e623cec1e103ed17962f186f1068a102426f84eb09ce3c3c8f68563068e0ebc254836d0d5a496446e83210bc9192e4e681271659179609991ed0bca3ee43ce80cd011a320c4e64409868e0d1420486ad075e0db22c0c4e5063510262f18347068a) (q (ReplayFast.packedGroup 6 0x1982603c1e11803142c5ffc683113a35a25fbc823106a41aa5fac4a117112f8629b854317c1265629e8b068243048419880329307150c29e8be28c9b15cc3264919819e438a455c8ab11ff23fc22184411e0123fe84b84491e09036606c8c87088211246f848ab9e0e428c2239098901b076426e44b189be01be258835100dd1a3e6e98a3289632c0c2588aec84d308a445282cf105a1e4413444b189621a3c037880d0ae620862a484a927a120364c18b09101a185c48c480d8a82227442287ff160a1634278836e896312c4709868f00de260c44e8b0917ea2034422882111fe15cc497899511552fd670986890d9622741a286271dfe1544330857309522114011852d10422ebc19e8d150552166487548ff96022c1447f8084932b227472148aba12a26546034017802e22aa5f3c0171c552ea600b8d6c895f005c2574b97802e318256dc01715b52cae00b8b2a8f3b005c3ce47a9802e1ea24fdc01713f52c3600b8b0c971b005c5cb4595802e16525c4c017223d1e2600b8788970f005c9c54077802e01da5c2c01728052dae00b926a9517005c9214a73802e40ba11cc017047128ce00b933e93ab005c91c49d1802e4b724bec017260125be00b91869253005c61845c7802e171a46ac01711a9246e00b92a6920b005c90c48fb802e45d2072c01701c900ce00b80328d1f2c3c03784b113062c242a08eef113a21143f48853103642f48a684bb0aa625041b08b66897724bc1b08b6a896313a403784b1174e12ec00b86251ba615a41b18b7706ca486401190f0897712ec27589d489772e841de86610a82049c25d8801105244e44ca8ba8896313ac4de806f161e07841b08e7515850dbe09389bc80df01bc1b7869d1b621a2438886cb0d1e152425485731b4224bc258852d192e2b2421b897d09ba00bc27883070ee91a3e347806e91ef089481444b183aa067c2588466900f159c9ce8fa10a510dbe037836f0e731524347c5730d1d0dbe3888ad900de260c44e873917e62f7c30e854310962fdc2b98da1125e18bc326836f0dda1bc41388a8a8e7301bc2a08807161215cc497873890f72b242964739913a260c330884510a621ec4c188eb0e72305a43dd14d17ce011c603480d8c3e3c92403c06f0ace1514347c92f0c99198630e861717d119363528eb488bb474c29443258c5a4432023c53f077a29cc32986551fce011a037cb0315b21174192835713062c242f88b0509d201bc50f849d113a1984585406f96ce01bc27889d0864b2c0c22e832515b22c14583806f0c9919862cd82dd0d3609144b78fc324210c9600b845d0d3a1a2419286250a9a317c2b683490ade36cc5bb866106d24864125456f802e24b431287110ade192451992388cc31a74388887b16ed117622e8b028a17187c30b8a8e88bb2b644c18b09010a185c582849d113a2c3c7958cc310a2154c8a6892f16150a5e14b8df4864b0c945804445914a08a41678297852e20b2192cb03064a260c584844511f63002222c3bd0c3a14fc47f88f70be2304a192c983064a2f7c5f0849d17ca2e1444e85ff125e154c5f4861719850c964c1832517fe2fbc892853f0e723002192c9051306227429a891b0c3a0c945fb8bf90846219c406892917ea24bc2a9845d0a150c96192892f0aa618746c1892f0aa614d444e8c17088a44e4604432593061c4424e83bd0c3a14d444e8b87084616746c188ef1336154c41188290c5e1c3440388350d1e3b3430883250cc12e1e44e93d51825266e21188b49253227495f491b8a6a24144c1889d17e6304424e8c0f0c32108c49490d70aa624bc60686930b3e37547254905971a2e245c383bd0c3a19c247fc3bd0846360c7e188b491f70ef429f873891ef22749ea414d85d205345e248eb97f244b4608489d8d8a021244ac56725251cde31290e48e5f1b1c86a4135867a068a06cc7371bd9005e39780168197100c834407187220efa036c625141900862a288ca802f23dc2778895002e139c4828159063a1384010806d11d623ec03788fe80db1384273807100d900861a58134802f139c06c80cb0042005c760815909c24d5a40ec261193d14e67208e910b063a3a038c553120a246c4cd881d0a7201c240eca05113901c640e913b112901b6038806d24413b0e346854b18bd34862019018826b04d47618d209dcb151c92f4edd88de0fba76dc56311b93b5674e80849d9f1b1c9ae4ec78c5a0ac2762c0bb00f929ce30e8a72826b04d444a8ec389de23da760c4ef112904d60ac88f70042005c9ba813509ce4d8a2e5c5cb20753ade81d90250b97172c8204eb38a6e4c1a19fc681067e4eba755c2c31d293a5e99385fe9cbf0b745654e4f8886215245ac8ef24da182a3cfc79f116938ae04d8e4e8f3f3b740d881a91d9d0a5e3cf82969bb70a2c7764d85801e0ac2509c36b1bbe0dd2108c04f1b0a022406792d90422284a1d4d0c7001a0ea26c9c091012e3b6a08dc583023518de23982b90c6d001621f80049abf11b422184931abe0292630cf9318c1361602782110bf208da6b6c6cd0d0212be25884af0065356609d81c11efe07247dd4d3588e6126268dc04f046d345e3c093f10b8533fe22d920e98c7015411b4b9f8d861b245cf4c3d83021f6213ac20f057609d25e3c485086d2f160ce84b1024122ae04e88aa9783024c6ac411b88da) (ReplayFast.packedGroup 6 0x216440f88f115ea26ec5768aef03c648d2478c5ed07324f94493825b14ad179e2fc8226896f4e6c324449f898a4024807803d2006101c1328c2287eb152c1b883f51a690ed631380cf1d2a0aa2113c227076a40d44e343f5a2ba1e521dac2270d2a1ac442886c50c2e318c79585e6844f1a543588851106e1ff441286af063e2bdc9178df511de01241fa8133143a26ec4788af1044e049c4928541076a12dc576849f08221c947ac8f570fa23b721fac6950d6221444128d7f15ee23bc1d986170c4e137c4dd8af5140a14f42a983f509c22b5c6c180230629360e8bd8aee9aff2bdc6fa8d6d943a08a45314d3586e219dc3ca84c709e6249a692cd25100134c620f8bac99eb1c444644c638d8a185c66384df18c63be266bc61b1b3927ce57c90351391275e4f989d7179915e62bc8cf49997189432440f58d5e03d22b7c5670add0c2e07c8d3483ab1944185401388e2004a0a1c0ef028504d60ea81348af31a942bc4cc58a923862661c0931b25321e19c8eaa894b129471c45af8d8a48ca2b0c6850b5d04fe34d856081d703ac09f47e585721f92368c3471b4917a620285e886171b4418540078386001a009c1c3002531e630b8d308ef314fc3bc4bcf93b2185c4f989d7179d318e29e927e98c31c6c4644c5d8a6e2c5262cc62706e12d7656c843701c204e45ae4b898d9a4bb45c44c37a61a310a53cc53d14f130c629e8543186d309e37086e50551306e29b8c1a8a4715042914c23856e4d0a5bec6950d262df20cdc19b03b614a25c1c3470c4e2e0c6664c1386ca068249ecf1d1da224f47d84acf8d2a2b3a608c19d20f92f161748bc4981f076c26e4c0d8a82150c6134c0b80b200ca604c61b18f12dc62a0854316e1301e29a853b18b92fa6519908e951f03f41564a8997d22a2430c8a8e97d3186c3108be8980318b45064bff903e48d25fac68d17e92ff6272831c97e7108c13880a31df51bee34886fa97e31a2c3148cc496ab04cc00145698ad22d545194b8989522e225f7cb8305512f9652282a8826346340984be38a8214f45924bdf8ae6151c46e4bad8ae647da5d3c62b12552e9662c855327452e8e4cb8fbf1bc12e861bf910293eb07840f389f49737079c91a4b8b9e8a008a5c1cb7505592dbe4b7893496d30344070820096cf18642118dc296c71514379444d8d9211325b0c4a109b92d76390848315b12d6e77293a10e412b6625185470a2d2a368f693e894ff0d1c6d54a0b8d1a1b342518680913f0d9c072435d86ba0d7c0724661913e198460749ef9f32057c74749eb8a92251429280a9095d274e1548c630559196622f865908c926669648084913f198430c8be4902f054c09747978d2214c42aa8c228f27128c3c942998c420a620a5c2e502951e4e34686cd1331142e36186c518f111363628b9a86f3043c18743158a9e117a17bc35501c90bd64b786808577468c78a428f8a82150c5ef4275a67215540ca89eb10e5064658780f58d06227407a8ac303ca064413a8ad916120a3c28f8b910a162654430428f960a1c74341889d032a1e4c53f861d0c2e187c5f18ccb151a0d1c036427589be06460f28ac30d2a338c428884f0f661eac56c82dd19ae210497c82f3062a42e40c8828f057609d42a0853d17e109d60e48695113a0fd4916861704ea1e5c3af91f502b2140215dc7b3217222745f98f2b0c06303a147cce310a21ecc85c8315032a063416e884f0f561a541798cd7108211fc97c81c90aa615fc584828f0a8a48f2147c695113a2e841fa922d0c2e09d42ae88170f3503d607a81e509be2bb40fb81e7160d07960378b1081eb01bc4f78695051e1ac4428884f0f661eac17a815906f2210444f82dd062a42e493e82f705e6071410782bb03ca03d434a86b110a2227406d83f5245a113450582aa913f2e0c73d8b8a86f32eb473d8c0a85eb1404147c9ef00de13ac17a41e599c6216c3e18197108211fc428889d17e62e9c7958e7506f2180c14781e5113d0bd634a8b5b19c6065c4208851109e216c23f87b30f561f0c4e982dd062a42e417a82f30126042415d8b5d1cea0de481a85be96bb06340ca8f0f1745274e5c1903513a52d6e5d6903513cd27be0378b6f16d22d6c5ae8b630d22065c2a081f70aa60fd40ee81e70c3a27bc5b3483b8c2e20ea4f7cb7716c103d616e90bd19ae27bc0fb92f910a2216c23f87b30f8642e41948379056a03d25c8d0c10f6220fc2a98315031a1c8207ac0f5172129fe0ca853714fd2e862a0853717dd0c161828f4496cb0ab410b8c6289631a147d9406f80de138c58783af06a22c24258861f14ca0ebc58484b10d9601bc388834700da1982258c3af06ae2e842588b090d060ebc037889d16ca2b64583853d10c21ec456182dd14ca2c142518547010a16741388e45065a107c6bf4b6580de1a3444e851f26fa2d942978cc697430ebc1ab8ad90d0622740ca8537158629fe43087b1062912ee97f8326875f0ebc272806e875f26f458784b1132a0ebc258871100de1b2c5fe8ba7174a078c25d861f1742003c53f4bfd875e1c44037868d03c22c246008bff1192185c30e854f17d12e8630a861d141a2e8225dc683113a4e544cb85530d261a5425d43af961e12c4388806f0d96301c29e853713062ff431283af1419301e0378b0915da1c4436581e1180e189c0078bff141a))) (q (ReplayFast.packedGroup 6 0x4cf255cc6c90d8a2e7255acab90a222ad26f8c0cd033d31c67008f2f1c7e05747ba497388d2014c057845f01a2383a302c5230d2625ca291c683132e1ac4121c5230a821814428403b8076090a620c7bb1e712f666e180ae93ff1a0c7df89970d261fbc4ff8bd9182a35f46384a9f953e31026f3c09f019204f26f0c59b0b9d37562a384e10c9906d60f081b49b87489c8ee4c419882188455b4da98c3a187c5404d938d0a4f52690cf9108bd315e5d58da9183130966f38dfd080e348260fcc1717d6108c6014bfba5de134c3904a939c82364c80443b18cfe0ec221cc01f0062027c5d4843891c7238c30e861f15252fe65fc884117f52a8e6128dc318ad238e5518621183d236e7eb88e311b5370e1db83bb187d30961dc83bb184921ee267887a9b57187c8ab4da583c607845e849db93f2079c4ed4b638d9a2d8a6c9c403201530a629b853d1851360e3429114941f283c7204d7f998a152479d8032989f188c2e14949813e026445589489867313c1db8c32983b0ee41dd8c1c9a6b03f42304d338b8217fa5b7c403208d069e0df81c11922069c647494d929a00bc21d479f8f3e4d9a52dcb6f14b517562ea93fe9a3b4d547b084031ec933e620384052111335e7028e0a98c73da49fd8f5e98bb00bc1f14c2b88723e8c8e1493d8c4616942e1479f8f3e098c49e4ad19856398225fce1d15a212fc70f4c35a88a33e40748f069857416c202905e83d73a640f58e9e9847016c1f14c1b83f227525dfd03b080a40fa507ca0f201d032e0658bbe980f033c06f81fc85a303c415b82d10f4a47e48fd92069787395c72c84011ca92efe7348e6308023992065c0cb080e101483240cb819641b25dec039006e000a5ddce7f08023a02568c40708063e92560ccbd1962100465a496b95a22b044b58e8e972b18a450643b18cfa0ec25b7ca490846295254dc541024e2a6a403c545100d2a6e1dd8a9b12492dae316806095834d3c2008e88955b038c8f84a0f880e40223bec6850ef9256694e830e92172a2c5b748958ade3bd2305cc07185614c461a4605a242306a2f3c54318b917461b486a70a8a0d842b3889508ba121421b8807005e067a2cac5410a6e2c8a2b0c825106e23bc7c7860a8a3b128c4f983a10a550aee947859516d504b676c92348043335c010412b92b20e6492a812b025a2a2a010c605004202120dbc6b110a2214c412856081b71b24663402181b600842e884e50a3a06dc27582bb0d2a1ac442787ab0bda39ec53d8aad2772283a15dc6950d6221443d986c50c3637e45ca8cc6836f008461180db0d2a1ac442885d10a3a179c4858625109e1eac86087b30d8a39ec79581b70e360aec56041b795c206dc5a2490b801e2fc42f686950d62213c3d58e7b15c22cfc9dc8a268bcf139434a86b110b61f0c1bd81e709d62c9228ec0db0042147427585e70c3639ec536451d98461744367868b0d2a1ac442790c1001e0e4c485851d168a393478a451d8d161b3c00783930c4a1a543588857106217b43888a27167e167c8d1851c921739ec06d4883801e189444182af813a02641574883801e18946e9836506c64f64072486d922239820dbc1b72171174601084eb0042036c34a86b110b61f0c2f386170ba1179e2728be30bcd1746436837a836f180c78a40db804206dc27284eb01b61b14531861b188506de01084eb18c6008427286c50d2a036c0db85d115fe1ac44cb8851109e20248608bbb110617b448548838c022bd44418af297772eec5de8bbf277d174627286950bda1744358890b90ae20c457c87fb1439174638886a501b618bc386855315e21b1434a86b1132e2144300880923822bca0dbcc63001e308c2a482f100421a5427280db0d8a1ac44cb8851109e1ecc8608aff036e210430190b915ad06de2a484a9121606dc2e8490b8c62242a5dfcbc30bda2efa0dbc553036e1492631c02109d6318c06d86c50d2a34cc4cb4ced8b3e18c428e4c23804213ac61148c78c4e231a66bc4eb0041308e34a8c230d8a318c8ef89970c3227a458b4c6389ca0082611cbb10d8a1a544cb861915dd255e98a8956958324b42a6868b18c22b045188aeb0bda4ee45a94b8d8c324e32576c91105611c064a08eaf0e012b062b78b8c85cf0d141734a858d8a335a502c6c50d064602173c2e704fa443c4d3800a93e7128c94a872092070ecc28845e78d2a47fa1fac5f9138d0086010808486fb18a41e48d1c804300844db830900422b02113c1e31509008611386950d62216c3e185e700420df41fa90351b9e26a224fd0f700450df6010837d0d2a1ac442886c514c6186c26f8f2b15e100861be871b0c461a2c34a86b1109e1eac42886af063e1a0c01083f5061244844df854d202e26e42f693b913e50fd681a89a280431c6c34a86b110a21ff44dd83f502662bc40938903001e33b40108af287eb188c00783f486fb1a54358885b0f860df424f88f1a5020dea24fc6c515ea298c30d85fa86fb07fc34a86b110b61f0c42c881f0d5e0c7c14488f107f228149408e410bda14044468ff9093e223c576826506f92bb651389a3143e48ec5104a0591e20fe4357831f143a07fc57a89bb15da078c99448f18d5e14040ff86230d2a1ac442d87c30d5e0c7c4788a052502003c1be8feb04c20aa41608ff8940b0c244d148f18d5e0c7c34a86b1143a) (q (ReplayFast.packedGroup 6 0x26bc4b649d996360ef4594496d8c2a2d3430a8a6f0d221b0c4b68e15132d26d667188510d863de491649af92aa25c47df496d8c422c624abcfbf0a86299a4aac61f0c3a299a4a4cc1d186523e65238a1091b74f9c81648d3936a36ac4d747b59f7e2d323cfc96b12910c1e49884a9060d18562f6814c829719bc0a58a8a8897054c10d439d81da357a0a6c44b029a0e7426f895509ca1e5c30a86830d6e30a442846158d061adc73286148f2f37542b988f88c2b07fc3578c3113b2310c1908d4a889725545ae839d0f2e1a9c0a684df0d6e216c3e1861509421a2c225800f06c23864154444ba27e2a5a1cec14d0bf2188c4aa87970d161abc35684df11b6139435b81ff10a2216440f844b13ba1ed4521896d06422a546a592d71f96134c4ff900d1f6a40443cf839c8f6b277482a88d30f6a27fc62386c5246a31ca225c797029a139446d89550d161abc4ab8a4309be1ab4357896d152a21042258fbf24161e7c4ec863113e9290e00786750d5a188c34582a9013a239c272815312d9255e3cb895519c6214446d814d0bf2137c356868b0d5e1a0c5218957154a13944b68a81152b182c26988f892af4c544ab8a94954b0f6c67188510d5a1a0c545815309822a94540ca81152a1b4c6144a9595021b0c7df8e45152e155454a4aa591ba154c0cb4a818d86150c7df8e45152e186431085551551290e67188510d062ec47df8bb7150e4484540496d8642226246dc797029a17e426f862312aa1abc2e1877307b60f2c4b6893505c625bc4ab8add11b525b636b8c2d09ca49123dfc6750b851e7e1bd81f70f7e214c35886930fde186463d4307860e137211fc6ad0a8a3ac43cf414d829a08fc357896c847f2a9400785190c561e5c11f8aa5001e18ac28c814d17ca1abc4aa832115ba17e45214add8c56003c9574a438d16003c315871b0f2e258463082b11b8619243a48cff06ba18bc2448a5712d62104521414d954a003c3cb862b0a32053411fc361255d053627591df047e17e44aa8aa509d62d7428c814d0d6e216c3e188510ffa0dec0f38adc829b003c3158be5255e1e5c007862b0d160b844b0914f12620d7c2d18b8b0302053415882a91516029c19e891b0ae24fa25aecead15dd2a9655286230d1625545ae8c5104871a0c35b8243149d2d76726856323ca008c1a44aa598a2477c73f4a4f98d2310a11fc23f1a46265a4b6c5f90a011ebe07187ae913319ec33a889892ab17e417d48e787b60f2c48548db98a230da401cecb12790bee2f682fa8c172d74772425385c6094a225c44b12da3d6c30542fb8f2e0bec1ab834b0c560d1c15886d1003a4aec05842fb8f2e0d5c17d879706964c346288f7918851ed65448e5885f7137c17d456b86963fba17dc6af0f2e0bec1a5856b0a02146438e86230d1605441aa929f0cfe19f41728fb90b86345c3da85511006062c1ab8c2c90074a7c33c83808f6b1c741ab887b241a15c484786488ad71abc17d87970622140217dc62305f61c7c3cb85c30b4a0d2c2b583471ca20aa23cfc5451db515ae345879705f6170c33e866f0cea19ec2b5821b02a60bec2e186750cde1a2c33d87970cfa15ac10d81510f6915ae3cf82fb0f2e170c1a5831102661ed43378803034615ac08f47b58f3e0bec3cb834b0e3e0d5c09985c30b46169467c8dc3011a017c019895511b63efc473479f8d1633b43cb42fb8c461e5c1ab8dc3241e37a42dc879706ae1a2c3118ced0d763b2c1d982fb154a13ac99b8b530d261ac442887fd149e295c926858e85f71e5c1ab86230e3e33e43458ced0d761ed435683b306224cdc6818e7b05f60b847378aa516a61a4c35888510ffa1e7c2c98e818712232a73dc6bb0d02126c5528c0d16a61a4c35888510ffa12d4597479f8f3e293a552c69119c621443fe8aa499db1ab472685450ac60d0c75a4b7185c224c2141c35905052b765928b17160e0edc98e479795ba2b1404286190f2e2dc473f4bfd89d626fa56ec69515ba1ac442b88310bda1e5c28c802118a2021430c8b1b144233b459083510da12b763cb89711cfd287e9838adc8f2f17e43cb80211cf61abc6f48ccd12220b045fe8a568f2f137c73d80210d16289c50f8a21091e333428f8a250f2e28c41a884a10d4a386273fc89d188539ee34184df18a21adc4288f79113a1fa260dc1f1183539d631582b09cd3179c4cb4b5d83062d72732d12110a130a67c28c290fd1311e34187e91f7e1b146234e639c160d441754559a7c6156272cc89d1306310a227c543089d395e154847d019e0a1a726c71b16c530b69928a52952b2a5430d8c2c99f34c9405a4aa58a4633e45528763152a186455449ffa0aa27fa557c71f16c5291e30e861f141128465088621148d0bbe0e482ee95572abc30b8aaa9c9734a42304e458d6e310c42c9377152d38ae8ae8e2a9c7f152470f4e39805200ac2d5489f86d2227a715c6f10dde34a42344df1816e02d400d8df093e327c421189ec942b29240518a149c3f1b2c8504c65987e31942118c7697ef2fdc6fa49a7934e068270ec21723a11eb63f487ad277131168f78c449c331b2c96f8fee9c27189c3244c2f8a8614dc6174e0f81c2067a67ccaa50c42186c3b18c2c97773a0c67c8bba9c1712a468a4e058a7a2ac2043c0c9010d23ae55188ea9c0312842708ebc9bfb134c85f4b9da656) (ReplayFast.packedGroup 6 0x33b615b82611e45319e6b68af696f34fdc8b14a558d3a1c3c676497b8c8e44a215dc6cf12f60aea2f5c63b0bd527ae6338b79048a295229ac53513d517ee38d854d0c4a17ec3244cc78d16331a681c0cf019a0daa676c1d91bf921ae236844110d528de07d8460892b100424a447b8eb6465c23d8a371145335e3138cd698bb006c62e4cd79a520ac2663c629219531ee7168fd9080a3f52639cf031bd610147834379830604bc4b7837887330b94895414d87320532629c6e325c9312e82d847b20c10a6654882cf05312e3e3158a4504b2033c5f745b5971e170a0f5c1eb0b69311e34583c907b216e44b78033172e250c6064c378c5608bc0568c4a88971ab44b7844b00651e760a98aeb0f3a09620f5c1eb080a101c8534c339d4e41c480f909310be3eb2618c62b0b4a08b42e14a8f951e2fba616d26322821632575c6ad15d530a635386cb05eb1a2c2dc82f4983b0b845cb4c0d85ca3d2a5efc36106912f2e90b8d3e976f186c5d8c59f0b5d04ae09586149723128c366868d10ea210a5c7c05f15152d9e1e483d912dd0bd61ed84bd07960bd2407c5550a8606544074b5d8a7a29625adc54908b91eee05581008007000c3dd82951e912d5e82789a895d70b949274add9a3a335a252c18309492b6e816843a95af0ab415882130ad51bbe37086ef07192b561dd8b12957f410c822840517852aae0ca8b8e955314440424aa78a82270215dc2e105751f1e3e38070954b26040f98b829543107c1d988b4953f006401583e326692a5e06f80e10c852a56814808494f309b45e449b58aee4d0247cc31d12d523a63368ef2919f00c477b45698466036a2a1c19516ad023e04780208a2f003c60043ed8d8e2cea047c54307da18b4047854f0d1a443446780850c2e1b1453c88e887db233c04286170d8a29e44748351119e021430b86c507da1a542b443ed810a185c467808f0a8623e42a786170d8a265c3588e9d187621441d984a3106e0fb47f9841f0a2d23e6362812911f229b2474cb451b7e04a2467c4df011f023c53c88cf06a22cba467c085011e0c8c46785410c2e47fa2fdc62f0ac1023e04780850c2e1b145f18cc70ad317ec565408f8ad21a5404780850a8629ec42b86b08ad329e42a188e90ad22b52047c085011e185c3628be3198e26d2047c543011e2a542b4cdd30ad12a560428a790b5a2cbc27589cf09ce2a6c07a49b594be2afc565861f136929f65cc87e894f3338c0428a79068e150c316896d10ad29ee1a3862d12d929e62a18a9514f22a5c2d68a7b14fa2a047df861715563d045544a79952a150c53c8a9795322a5c67188510d861a145f187e894f3338c428884f0d861a1453d8a7d152e3cac3f48a79172214f45504a978b5a266253ecce310a21ecc36186850c3e36740428df9159529ee67188510d861a1454b8a7d14f6185c6ce4a9799c6214436186850c3e36745704a958a862a543178a18952b150c2a6862519c621442b08084950314dc29e8aa6949f17cc4c08c072212190c7e345438a862b1434a81b7044a1ac450fc851104a27666fa8084919f1a546df8351157d150e2a1861d036e089497148b99ef2265a0dbc6510c2a06dc58c4651836e185452180850d8a4e322e8c00f06910ebe72b82b0836f3bbc0db82439ef239fa0dbc4df036e090c0428b1705271b1430b85fa84872a0414983af0da630342e88242875f2a040db8293164202142e88617149d0a4e4b888b8836f0a4c54083610a86036c30a88cf0c3a3efc57f81b707660ee40f28c430d8e194459d86b10a8e128c772885110b213cc091876f103e1c045a242939502185454b83af052625c21d7ca9f152e187406d86150d5e06dc1d983bd07720ebc4ec8a951886194456b49d9836e1a0c50f8851229a17cc4ec4a978c3a2a5c55242939ef2179c1b4856709e60a4a56bc6b11732214442c854709463b943b7881f09e6048c3808ae0919f18744b88fbf119e06da552cddd15d52a7e06d861d15ae2a5e2a18a958d92310a540c0db004106de34181b70ca619447d94a479f7e235c9714a439d5a2c624f9c6c91b051c4e389934a912b153444a451d8a8e147241dc54713e516a6132883a84a716a41294a198e3a332a233c94308cd27ae3628b6682431294090430589060c122c5c53f0b1521be06489ea867f21bc19f4a118dc62b6a05ec547017927fe07b8bca90fb1a945ef483b88de21f2149c72102722d6a06dc29306ae036a27ec68d18a5036e30a829301b61abc27e89ff0c4e0d1c508862f0c72021441d8857250d28467e380da93ff3de41a88ae316322b3436486951d5a265a27ec8c31f8e18e460d8981063a13f42ff40db85260d5c06d48f984e22b8206dc2930c2a27fc1a88f79142223e450d80db143128464ff82931ef228441a88955148608a49714a4394be1a544cb92e30d9208a45304a1185260d5c4ff829306a218548678a6f16322b34571862101b527fe14991390c2a1abc27385fe935f4e3c42048cf877a2cba149c8cf0c2a2d3414983470d6e215c4d78084936b1b242fd48cf852626d446749f5a3464efa4dacce310ae02141a389af8c4e25b638e91a31075255e3178840919f185458c8ead1bb90a4e30a896d12ae28c446781d5164229dc54f86830a8643e493d82931a4e2d4a4abc96d12ae26d426f89ae92af299c30e8956935f)))) (q (q (ReplayFast.packedGroup 6 0x4eec19e8c08822b10fc2248bc707424162075d06301d6414a083c503221503ae048806920be11c400980e701a203346ba8d7905720c2c4ff87f50fe61fc47fc91f923d21e2c5e080ff007607247e28e6105be3e1c01b8e1720ba045c5d28159087e11240ab9059061a4a8c10b8b86800f000482d806920c2004c82f80fd20a63fe4003905d012e03ac83182b913fd03ae82e839501fa3fe482980fb1cc201a482f9061002618bc08380eb20b1041e238803d10d6110467e87f50fe6046c13387cb0dee0ad41e08bf71c7903ae82e839501fa3fe40e1905300d2417c238801301ce03ac82581070e9d03ae02b905d01f6417c075803b053a1cca01dce6114ae00ec81240eb872a417c23880132699001e829905f08e2004c07380070e761d148cb87f901d6124c185838f087e2f1c8314007a0be11c400980e7000e1262075c01320be11c41f7400781fa3fe4034905f08e2004c3fa87f123b203ac445800681d7414c07d8e6120be03446ba82b920c603ac21b8ed3071e10e442e87070b8a423a075d053056a412c15c906301f6398411e905e8003417c8308471000203ac82e83a7022a3bc407d8e6120a60ae415a85df20c6412c3fa8bc723f208f6055845715ce416452b823c822b418482f8471022a1d343fc85de822b418400080eb20ba0e9c064848d1cc203fc8298ff905720ad4831904b178e10fc88b8041036215248128f43022a084c605448d81d6417482f847120a60e9c00982b90bbe418c3fa8bc723f210fc6fd82cd10a903ae82f84710bbe1fcc37b905320be0ae415a90632096175424685030a0e04d47e24001a0be418423880eb1de203ec07e85df1cc23fe482f801301ce303c03187f50fe247e4003800100f9177e009905f01ce1262075d05f20c211c400980e70122135c7c38065039203aa2eac2d920b10b7e730803700c6414c82f84710026039c0678443073a124c67e8289051a1fc452b904b17824b1419e8fc481d71e2c06387f10a06124c21f844321b64172009c7c507fe417c06880eb05b2176c26b84cf0ea249c47c3906101f603fc47f894700ca414c7788ff918fe1d1c408800700260ad437a86c1209503ae3e283ff01a235d46bc90631702418465e9059236e0e7c16f85c50baa177c26b84cb1f0e01940e48c9920a6033406780c901d63bc402b892912de284a075d05f20c60ae483081c900ca11cc07380d11aea35e4048909b102a18d4643904b087a03ac96a8d5f14ad326682f847301ce03ec07f90531de23fe415c809121b2326265ecb8120c2417c23980e7080e398407d80ff20a63bc47fc844918fe160c89a4b81899e1f161ff905f01ce2b4482d80fb01fe01a4237840120a63bc47fc9059012232643a391e90536418c15c8dd7000e2e0214dd05300d2417c07f8ff901f63bc464c87470e9a1fe43e280e7197a3394830829b20ba22242818d630fb50a6e82980ff1ff203ec7788d751af20e84660829b2095339682980fb1de2417c07f8ff9193232f43a687f908de039c2c184969983321ca149311225d0a6e048905f01a20ad40d580071f8a0a6c8304cbda0be034421f84431242417264cc05118fe10fc221905d074206c41ef84c51e8531fe02081b1204a3d0c0bf920098f30b6482d4c4195ce412a60ac4d30fad303e26b87d6981306ac7e24ba5814a0a34967904a970307048308ab789a63e1a4d8c1b11e851d46730905f15a2101c8db90588df33fe473087d702c236647a146dda2962292336c7b325e518363669078871b14bc3698ba50df10dbe1b78b0281bf484c97a84ae802b1b6c31580df002a170472d401581be250c45486dd0cf219d433686770c561e841e783c915da4e9c15886cf1c523284033809d0d9a10fc00a80ab197232f4654846d01f20adc8d18cc107d623ec65a8cbf072a18340e3875081bf1b7460286db0c56170406f846880ef121403b40df8c56037c05586db0b82117c1c68648834f069c64c438d8d9a0b2c68540df8c561b6c2e086cd01c2037c0178dbb08bd037e06f862b0db6170499a86dd0cda19dc6ce81cf08be2adc1d3838d1362303a55bc5c1039e038406680df0db64cd422f83a7156e46bc63f80e10d9a1b2c9824ab781be1b6c36586cf2662165a555c49d18f1235e32a86b8910b078c61647a18d16170c36c86808f37267c047864a8d7b17dc03744bd8d361a5c5c044358d0617e42f68c15151233921d6c5210869095e25e83e2841f078c4424003800631020cbc8d7169903d62858197188600ae6048ab6800b007c017802b00621b3c36586cd018a34fc07a82571942019c5558cb906da45a45568fef034a025c6548377194a0e2c35e820f119e456c1448005059623ec03b91af197e47143d1847705a900161448ca519820eb42e0879b19621e840028b8295571b3400f802f0062445c4e88ac084af1b5c36c82570592192207ac0f5003e1b3c55581910be21b3c36592c122bd34fe36586cf22ce0222555c6cd0d9e17dc6018aab1a7d03d636686cf003e03d49eb8d3f8d961b5c9d38d3f011237762f692269bab089406d4dbf8d0a2c22043c019010d36ae31185c30b462e2a60ac6b119c61a4c60a4d9d845e08b40194ceb8d8623946754bbd977a01f26b6c6811273085449c4d5f8d02085c08e8b86810703bc0414d3f8c461922693c0fd16e934762f685f924e1) (q (ReplayFast.packedGroup 6 0x5640058ff9008204540f881211cc203cc38f8377017e416c2378069054a018481282a1018d04863a48b6b0e6104560058ff9000205640e781fc818f414c52b9171209502fe02081591a5201040058ff902b200046ba8d791cc2031c05f8f43090e0c4c31681d1022a0e9c22c848100c2072c96a41158626014c24387d3115d02fe05f8e60818f04547a180bf82ba135c7c34041817e031c7c3804120b239840ae8f43022b13149f640bf808241640ac8001017d031e778800b1ff207340ac80c71b323d0c9778036818f3bc40638f4315d6002c7fc81cd02b200040fd834b23c600da063c04120b2016c00581651ff1020e087819280830564000804107fe101c0468e608083020c73090531de2031c224874b0fea21540208e6b05120a348128c4120c5031e8298e61089202440ac91d923f237ec52b80c71e8601640978f4300c600bc08781111f0e3f140e287e520c61c6471d905a818f05747c38e3b09ae416a041c15900021f82005c1590002002c73080831f0e056c6a78f428107002c730815920be01ae00080bf20b2135c20e920120b64bc481290531de20a5408640139a523bc2005c1dd00e61f5c26b807303ba05847a187d7021e05640058fc5025e014c0d58ef0801701cc0ee8c15189641840e181611e861f5c08780ef00c60564000809b03a64bbc0058ef10122078c7e5819f259e140c1ae904b018e157415e881320c61fdc242905f15a2417422184928017026c09c800b06ba3f2423e4007a3b245ca000c0c9019a000433980071ff201ac77880fb1cc2004c0ac81610df23d0c0298378802701ac77880fb1cc2414c0909061000e3fe482f8013038e412c08a829d14ae020c8cf8744838f018c04a82b513fd045600080cf043e0ce413f406b822a3d0c0038ff904ae03340d5806a822b001c075c1b11ff1001e06880cd019e24147789053022a3d0c0038241006f06bc7e24007800e1d2c06680cf01a2241477880ff1cc200dc12b905f01ce475472780a520b2417421f910a800f04547a180cd019e03444828ef101fe39840909061002647648fc8e1702ba3e1c26b905b000e0e1c0754115819a033c06889051de203fc730803704ae048483080010ce619fc009905f019235d46bc811309b63f140e3829b022a0854595838f046e08c42d685c10512416422491d50f9a0f0208ac0cd019e03444828ef1012203fc730803720a6417c090906108e2004c0738a57204a37ec61a82950e7a0ae48f490631c9e029408a905c8537414c06680cf01a2241477880ff1cc2004c82f805900b6295c81290591bf60a5467391d484af0484000867f20be095c7e285270dda1bc42a4829b1de206ac0d78ff91e8603fc82982df00b2016c52b90250562416414a844914110b7e00082571f8a0a6c77881af1e86044c0908721026d0a6e090800104ae1c847e280fd1ff206a47a1811327dd095e5d7800081d703ac82e4241800219f4339867f019e35d4144828d04ad048682f824120b20a6c0908e6126d21cec8cb8e3b05990a6e14d812182420b36267905a8243090482c80fb02423bc214dc4d30482416482f84cf20b6034406680cf0fae241477884490871090682f824108e611bc63c906284af0cfc82542418002417c26784d320b63e1c12b829b1cc2324c88282408537095c82d801301ce03fc20c90531ff207041d482b90536418a12bc15922ba05640008e6102ba3d0c089819284830aac5d78fc4847b133c11e905a823711b482e406b80163f12000c0010236416c1668ef1048201ac82c8121a0be112407f8ff920a6004c09090631cd61fcc8f48c7e8243417c23784490026039c09087db0afe06461ce84928243417c22480130a0604847e285210d0e4172090c0ff03563fe2035c24101fe3fe41668ef120be0004028841900d610fc221905d07420eb41ef8fc5098a06a47a1406ba0a60b34778905f0236416c237801301ce01ac81292fd008101ae12080010026034406680c91aea35e420c805109a2134c264925707460c3c03586810b7a01bc8b583e110fe137c09084e30afa06740c84241859a3bc482f811b20b6000400980d1019a03246ba8d7905be3fe42c8830d04ae10e482c84170482170482e806f0afa140c3434439a0be039c24a839d8fea476471d4257a0a6409401d8ce7008109061d084170b2201742e0908510fe01bc12b83e10482134c92b8120861b10fc00082cd1de2417c221905d08924e7c82c42df9cc208f482f42cda0be000408d905b01f6398407e8ff9047b134c0a18f868237133c000c0d11aea35e4000800720b6009620884d509960092003c0cd019e034482f90610b063fe44828ef10236417411e80cd019e034482f85831ff224147789053000e033406780d120be160c7fc89051de203fc73084710026039c97e88548237417c2c18ff920a6033406780d1120a3bc407f8e610026046c76f8e4e8237033c003c289052a0a3481292312095000682f906108e2004c000905b000e3bc408d8ff901fe3984829803701d6417422182df073a0b3467e40eb81fe398401b905301d6417c238801301ce08f42498cfd0fe6295c8f4885505120a34620423da0be034421f84491242416208dc09100d2417c00989ff01d6417c238801320a60ad482585df0fea1fcc8ec91e902360e1c82e411ba0be045402090250426) (ReplayFast.packedGroup 6 0x4c7fc8097000e0004644814511460aac0de82ed20c23f142849025008a018c21487e30e4e082c82588d5243a0cf42bb81a280c7000404d88fb002235d403140bb817e3d0c082801120ba0e5423a8007000235d43e887d50dee4414214814511460aac17690611f8a026c47d8063887a102c90e833d0e12386201dcf8720b6004482e80bf1e86001c730803915a20e1c3ea90dd220a1d147628c88806f417c21f801120ba004c7fc844308823bc45a09058802700040778ef100764164009843f241d004e0778ef1006e004c031886c8027004c82f80f70022417423b81c3012e02fc7a180070176476c6eb91e103523f1406380e301d5031e01d905920be03dc008905d002611dc0e18097017e3d0c003839f018e03ae9968f86818f00040778ef10076416402b80af0512026408b91ed00660c8c19e820704e6412a05dc03b20b202ec7c380c701c60b6483180e98572414a071c03701de3bc482d80e315a205cc97840e3802241741ca91d91dba417a063c01320be160c07b801120ba1fd487740bb817e3d0c009905f0b0603dc008905d08ee125c9fc87f4807700dc0778ef10026417c2c1801120ba001c060886c806f004c82f858300224174003803720b600ec82c80c10826398201dc03b006f0ffc0778ef10026417c2c180f70022417400083950176416476e91d9006d02ee008905d072a004c82f858301ee11dc22084930fea476476e40378fea00da030d0b3084d00de05d920e802741842678037002603bc56889111de1004e83084cf20b6004482e80bf00263d0a01bc4cf20b6004482e80bf1e860ffc009c4d3070e031c7c3401180263fe400880ef1de10046030905f00263fe400890610b0611c407b843f006e1f9a008c2cd00263fe4030905f087e004482c80eb1f8a024c0df810f01d2038c04f80010566076c072410f880211bc03490fa81d703a4071905f00224164200846f00263fe407b809f000e00040eb80e50566134c7c381c1075103a6030905f00224164200846f00263fe407b843f20c2160c0c840e380c2417c0089059080211bc0098ff901ee10fc05f8f43000e120c21890610b06124c0d487f11f8a11ec7e58f86818f441c6db4061a0be004482c80070e9239849b480370e75004e82f801120b2001c01b873b26d239840c28012806f004482c91970eb638ec030905a8027004c0089059017e3d0c01b8185018e416c82f80ed089238ec2378401035e47647e287f507e6051a063c0370187000406340378142024405f8f43000e000473080e9035e3f1401b8481074e133c26b8be720c23e1c15981050392462c23f871920c500de730801120b202fc7a1800720b61d5c5de873b232e1d6c8b980c31896322455b4011806e00447784077849e01f2030c4cf20c2016e05f8f43000e135c071403780024f72008c417017e3d0c003801100b6133c26b90611f0e072464491050e82385c0758e608023417c0088e61021e13948ae4011817e3d0c0778ff9006e0e8482d806101da001c05f8f43007e01f43a287f908de1cec8cb83ef002204547c384d320c2133404f800102de4bbc03b905b08de01a48318007017e3d0c01f80ed00fa1d143fc91f91aea35e48b090530b720c2c642806f0aae279a08ac0071926441423782ab11463f148308d010759043e9338ef1017e3d0c075cd0d01d5018605f8f4315a22c7468680eb1de1016e2679061021e120403090db0a06417c05f8f43000e000423884d71f0e0bbc248811500b501861ff84810002115c82f8ef101da11c408a8f8714a6018208ac091017e3d0c0038001020a07248c582b317ce03aa087c4cf07fe02fc7a18fc5021e115c0d78ef0821f49c486d87210bda0f72077c0bf1361038e9c28f86818f104c0c2808c81834da4528886a817f0024275894e817710fc22b811b0925018626b8ad08077103482d4009801213bc01d81328013002401d8f94808705fc9a840098086416401d850121ce05fc7fc8e6100120182038c08f161d002602190590012417a030c03d01de001c03e87450ff2417c11e886920c1010e021803b27e1016e9078ef08087043c7c3803b18ba010c82d805b0a02439c0bf8ff91cc2050c82f405b9aea35e434f85b92319010e02d803b1aea35e46b8839f07be10fc0218fc527e200b40818113021e3e1c03085a11ef901860e2839f000e49c41fe8c7d1b9a4174071846b20c20aac283875d0ed61bdc0cc842b06460a1c21e40438076016c71040419c76010c22487c68077138482f804109ca00ea020c4e520be131482c80090966001c00089e326a2398401e93690e761cf43ad87c900e20efc1e1905b002216b403784cf13ce135c830855723ea3e1a004c0010802101c82d80091cc100ee2629059000e112477892f11cc2101c4de400b852a1562003d05f000e002c7fc8159000200ec2c981fc8077002c0e78ff8800f02fc82d846f0082002c7fc8159000235d46bc81150afe031c0fd812100c22b4405d800702b200040058ff9022a031c0fd80610176030438f83771af235d40208121017e416c14482a520a6295c8eb803a818f01040ac8d2900163fe40e68f8702b239840ae894f1e85018608a857f017e416c237804100163fe40ac80011aea35e40f881211cc22b440798061000f1c0c824843f00ae124c82c80070fe901866bc8d750002))) (q (ReplayFast.packedGroup 6 0x45b449886ad0b4a105c32c416b804605a62a48f3b095215d42198afb125249d482b41658a921b3404080170466232c0b285c1242905962a48081002e1894119868b118a16ec2f685f716e20046010888d01ee0c645a88145048a00420a3c68b206d03d631285c10bda431402a8bd88103152431280810d16231407a85ed004217dc5a883190c4a03dc0a28245096e00020a2c02115a503de0108a2e81eb020407a82e10d1616e449840f5810218942a48eeb0d9a232c2f6921508620d741b093248183079c541408382d2020a040c549028a431420b85490d9a189407a80810866008c57d942901ee051c0a290c501820b842ff93110c91030617086cd0bfa1a8437e85f10b5600740604145828e020431280f5004610cc57d80f70862005c0a282e106c20d7499280a904a61aac5d485d30c91051e31280f501021524011843315f603dc46289790c91020600b8081028b18942a48de682732d5c4e340dfa2aa079c63340818a922eb43128549002e03d409e864902361774040852525ea21ba040c6250a92119422f805701ea005c09e86490236177406f819d0be217642f985c505b203f407383b30e621b342a988e102721bcc0a293db010201b409b4081810237446d38d951aa233cc65d8d81051621340d98265142e181c4324081828e365c6d18d871ade33a46a28ca708ea098c2028161010208720a3c1471ad635ec64f828b080a281a0a3c26104120adc12691fb0f4a0b5c1698d41194636346c881df031d05166b38c9b1aae35842d48d5282731bac19a85c682371894992813c822b2f6c5eb82210a2103de375866b221d03d631280f50dd603dc0119429002e10c46f986cd05024b7c66587051dd103d607b8549021e1e14366806d0a92189407b8017021e1bcc011843120f210cc20f8f0f0c4a154c324866b1a0e007431786c10be60f8c862904917c619ac683801d005a04dc08a884101ea291c764861f157504569ed8ce11a3e06a469e410f8a42008a07bc6250a921b3407b86f3066e4baa07bc625128a19a400b85490a4a189409e845f019e034405486250c921a34140803107c617cc2b986c0802f18942a48345104203dc0cd810f022a0ac415480ab002e192208ac0f70c4a15241a286cd021e232c4108115053a251208ac345118e189415680ab11f61922087c549068a03dc388871b1e76043c0568115033a046c602813906fa36720a1c4e5094904e6366834502361b7c07b810f104230140569257046d04865ee81e718e9046e07b85490e221c6c79d810f033602ac13d91fd01c904561a292130cfe336425740f790420d1431285490d9a1484218811501ee046c37940f7868a19ac0ed910f123602ac07b411b822a10cc4108521013e15241a286250236446c0198b87015a431208dc3450562309c056827d006504564109429086610c4290809f0d9a15241a290790c4a006c17481db221e246c05582b1218a046c36f871d0e221ea408a897d0d5a054c60681010b7a38749818211256504560ed871100361c743d4871b03fe045410c411b8a921b3446588a0822b0ba40ed801b0d9a1b7c38e87110f5207fc83a897d0d5a16f4277872c821f18944a240f7868a189415682b1218a09f45c340f3844a2fda077c64b16a903ae0938ac680fb0c7403e40e98d162e9a071c5350109031e071853d018e2712071c0e3139a185c7df80bb139d038e0718a95001e2d5a071caa70a7a13d44e240c789be2a9a060c4e322d502ee36580bb010a3dcc31780c10bfa26f42fb89c7018641e400789a916ae2fdc13883611371030e2a785490a9a27044e18aab138903067b986391392273434989cd018226ec358885b0f8623c406080bb010a1c4436586250c9218e44e486930d6221442fd8361138e174466340c186ae02ee05d89cd011e271c2f689c9136e268c18e80bf848a0b1c00040bb936e18942f889c90d3617f44de85f713460b1c4e382450b36000418b8a190c5e173c042882f104a1584492854f138101f6122800080ef17bc4e389c10e1e17d44de83bb1b4219c44e1406b8bee271a034c67b0b7a131a031d36f1d25016e2f882c6807715340db40399e7a3d3c1338e028007192c6318003153900de0078e7480271a4c25e4007915629241228b72800300e4830803720b2004c7308001000e016c882874126d2417a01cc4cf000100de05f8f4300263984000801120ba001c16c906320be133c26b90611f0e04140e480e91565004e000801301863fe2000c00120b6004c7fc801120ba02fc7a1800720be00dc8768e6115a200e40798076806f417c0098ff9000215fc01b816b00d500de82f801120ba416c23a8e6115a2004c7fc801120ba02fc7a18007007203cc060807d20b21d143fc8493087e110c5a08ef0800300ec01b8f870022417482d80bb070e018c3ae86f71112140c00090610a0e3f140098ff903960ffca1a81a08003416c008905d072a11d47c3803701760fdc2e28001008b122ca074001a0b6004482e839508ea3e1c01b80bb07ee018c3ae86f70852167c444838707fe00ec05f8f43020a01a404b80011ae635dc831843d0b9218042849025008a1c9410680c70a0a3f12063c0690022417404b80bf1e8604141ca80450e4a081c04dc33d1fdd018e008905d20b63e1c01b80bb070e0ffc1ca8475007602fc7a1810500d2) (q (ReplayFast.packedGroup 6 0x89400184df0bda17e4291861901de0d5c577830917f903be5108b1516262b143b18b1b048a2c04201826a81c717dc2f684df01de01ec37a80e281df17dc03d8b1f010a259c2fb86190bda2d442cf80ef09be01ec6268b39165a108c24e83b71aaa12d43178d2481df17dc2fc8b0e8053305c5f58c1f1dce3062001c02902ca17e42f6927109be17dc00180ef00f6005c345871b0afe37340b483eb0b2e135426b801f075612ac36d84eb0d0204c40b5817318a600040c7813d028a05ba09ecc83023604f40108415141e4b1c17682e10352217c08f8f6e831f320c7468e7d1c06390470d80971c920adc902417385f20c720a2c18f1c4e06440cc81731ffa419c0af8144833331c40a2908a83233e7c7898f7b02c205120b9c1c91e6a05ca0c7d01d21223a848378fa903822e740b9c26511223a1a0b5c16b1f5605bc238901d21223a8483790a326f2217a0b7cea3216a42a47b5840706dd05ae236847718664de485241698bda1e1c28c924c805313ac0144145a6d2101c8d640298bf217dc26f800300f6005c0a280290d5a0c748058e8b1f2e057c84e89bd269e1704405861502d500a626f85f70bf2051407784dd1d4a01ec3458003196a2b6c00b871b026600a430a864b1ec6381c7998f1102be046a014c5f7026617b42e080291eae25ac1b740298c4612b409984ab063a0c841ab80291b3a33e41a5811f04f105164a784df0bee17e40018cb50bda03bc03d80170c461a2c38d8fcb02d2185428c816b063a0c840a28f5d06960d5c368802924a233e42dc85b482d7192c7ab4169996a1a2c2dd9251028a402c7ab81a91fa9051617e831c827b27844f2842313bd046e4f88a00800f001c5a8400389d6000a003c0070001000e2fc80ef00f6005c311871b25e217dc046916307f24cdc493859723961924067801d0c2a152c45e82810005043e30d8fbe81eb17041d88d9c81df17b4311871b019301143244029819202745c18019005208c417d891e81d302143188b5880f7005c2a6935f002e2ddc2a686230d161c6c03d85ed01d2393437988e90cee19d433c80150f42092408d40e9802e2ddc2f6871b0a9a003c08d862301d24c9424180af003e01fc6dd40e9802e1c6c5bb862300fe10ba03dc07b0b821cda03dc07b0a9a0a8c07a407b8a9a188c345871b01d21bca00bc6230d161c6c00b85c100f6153439b8d8f0de62fc4074c01501e901ee2c9807b02d21c6c311807b0bf2005c2f181f916ea022c074915b232a232c1c485c10bda03bc09e83fd23ca22ac087413d80f6005c2fc85e303f22dd404580e901de1c6c311915b232a1a2c462921723c6232c1c485c10aca192445583eb021f25ac5448be11f7e2fb2077c5f700f617e431180170bc6170438d915b0c920fac587896b15823a0203dc0170bda188c345871b0c9201ec464822d277603bc6e1800f17dd03be03d868b0c46003c62f407b802e1c6c31186490bf2178c2e085f70d1601ec31f8c5f22b64bdc6c783eb01de0c8408788ab17d62f7c01040ef8c8218fc0ee81f503de04545f389d5113a22fc544893f11b2201c4a888cd059e115203dc71b0c46192400b85f90bc617042f685f7044a04f403d915b07d6045444e84f701dd04560c3896a81df17e408a828f0869005e2fb801681c7397401d8b50802f13ac00b40d78692232a05ac011069100ee58f8b5901c62ce201ccc7318f606bc44d40178c461a2c2fc801703f20e0c046803900761e541c040398c461c6c32480170bf207e404680390592051201cc0170bda05a431185f90b26190c38d8fdb03f202343ca80e9023602d426f894f0c9603bc01c8a1481ab035406b864282d30d440b28c1b06ae09ba0b2c62323b9005e38d8623002e19220a2ca57145d005e2f6868b0e3604f436586410c7e005c30a803b0042331c1b48905218a092c2dc83611d71005e2f6813d0c82188c0a280fd01fe0c8400b85c3127a1cdc76982591156295c52440178c4617b409e86cb0e361a2c0a285930de603f431f85b9002e092c0088eb8802f17b42fc8dcd028a03fc19085f91016137c3258016828b073c0fd413d8c46370c54b81fa822b290444e8beb15222eac05182cf19a20a62087c5c1064225aa03fc5450ac6165a00bc89b161d004600b81650dca01fc008801d05c2341c08780f78a9203dc312845e8023005c07b85490c4a01fc0b5813d0a92059438d871101ee01fc0b5801f003a1c5c38e80211eda005c37281691cba2f8c21880230aa62bec683867d00220c6c3f488730466045448c93db06323fac0a2883f024105ae05490c4822b076c53940118c4a17b400885c280ff03dc0b2811500fd05a62a480f71dca05a402990c482d303dc3128115062903de2a481650e361c4479d80f707ae0f1c00b86e507aa0f340b489290e2e1b7c5c485fe82d300b4608411582ca1c6c388871d0dca1b7c00b816a81ef059438d8be30766005c38e87170dca18942a48169003a007c1ec805d00ae11940118afb1a0e0b8401080f706324f6c55a8115059e40c20b4c169004615248fb816982ca005c38d87110e3a18940b781650e221c6c2a486e5002e1b7c38e816903361b34312813d01a21f3c0ce84a9019e191c38b803106fa0e7c1e283a50bfe1aa415d8cdc82df152437286df02d2066c366813d01a21f3c0ce8f3b125200cc2a4813d0d9a) (ReplayFast.packedGroup 6 0x2d0c040805b02de0c4406d8aa5167a08b42b54125817a2d0c02d871d010204943678015167a063c04741258102016c38e83471802071459e8c210a9202f45928be316862cfc3498a27024a2b2c3588857109e20c43d5824505e619746a141259662127404080bd16861a4c4e2805b120e0bb41ab834b062224ec0a886b1168a2b8461b898110a2213c4d5819503e6202486081250a1a3dbc7e88513011221042ad8e350c6638420e2c0bd1686016c0e1c08f0696063a0d7c3f919ad0646446825f199905ae0938b2480b7016c59f80b5035e06445a1816b010906be0c88b43035e2c1c042805b167e2bd40e185ed167a185c2a786c50d6e310c4288c3b104a128c47783b3098e1394493928103fe0c8450741c3960e2f8c592877d0169064602d8190835f016c2f98b3e80b702f402d8b4303532d147ad8084817b17f42fb8b3d010a138c5838be30efa2c9202dc1a9017a06a441e81a90d9606bc040800f0736016c61d8b2507762cc424e8d2b010906be0d485f7010a06a459e81af017a2c942788a9b00f906be59e81a9144e2c5c2e28af50bfa13ec9408b0700fa07fc1dc80790f2e021458b8b311a72108c80a915d1c8d06a65a186830d2606a45f186b110a206bc58b80850d8a18643f441b38c324c5a0d7c909168606a45f186930d6221440b28b3d0d16020431386cb00423dcc0078369170a02ac01b82ad045a08bc2dd8c1d277506ae362918083532d0c341914d10a206a458b9121010906a6040819b8e221b2c28b4199977e394a05ac5ed167902060408b43016a06462f88b3e817b17f458340b5816a02042fb8b42816b021459e9155016a40a40cc8ae0816b29b413885ad144e4554452844517ee208c57a86310f562d149dc835715950206536819b167e02f405a8b3d0c3e02140c886c50e221a4c9738997044a3de40408c3a833b18844cb40b5817a066c59f869314da0214362861b033a06a44cb852f187602d417841a9833a021405e819b167e1a4c53681ab0352491a0d5c351017906a641b87b30b3e186c36286930d062b841ab8e5f04e20cb44238611031a065424d841f24262cc20ceca6d010a186c362819b167e1a4c45c40bd968a1b0c5368085017a186c0cc9158833717b459e808f0bda2cf45368a2722aa066c1ab8af506c20b3c57082970109066e2f68a2714da2cf45a286911d0a02120c8c68314da0214570861b0d8a3c845f18c3b017a2cf4042859d14da2b84138861b0a8e3edc41c8d310c2102f6536808515c209c45a281910d222f8c61d819b167a02f43588ad9213e21420cdca6d03222f8c61d8f79168a021430d888f15b2107c6718851106e37da0cccf79002230ea0c8c0850c363efc5a2418f86ae2cfc5a2900110a2213c8608eef106e2b843418eb3260e2cc45f184a3071a02120b7c357162e02142ce861d16862d146ea8e0880b7016c51385f7167a17c459f801115c21b342a4907906ae2bd40078085088a29b202dca270be22cfc565805b048a1afc000416b962e3de447b8650827b1b94370813180a60ac2096c68b2691042e02b8d3681c71afc7ac40c38ace24bc99d80c306c2139c11f40c786422562061cd55039e030c2b382cb06d6008c8f240c39a32030c99d81f913f5030e070856706a21514402845c8177495430a407f8022127a03ec06b017601de4df8077138e04c44e680e3138a14ec2fe8169137901de4df806b0bda27242fb89cd0c2a01f41ab888d00ed01f600189c50bee27342fc89bd025a4a044dd4077934601f44db406b80fe030c03b89c70006031c03580778262273403b813109d22732061c07f139e26fc06185f702de05ac4e440c380fe273c0c789bd0186021203fc10b137e063c03f410b89c6273409889c70006031a03fc07f139e26f421f813d138e042c2fb89cc82171abc04289cd137a04c44e38003138a1a0c671885110b22a1440f89a90216031c4df410b9736161c4dd85550a3e270a061c9cd0262271c00189c1138a1b0c063810a80ef01dc06189ce821726fc30c858a80ef01ac04280bb137e18645f189c1276e1b141de807727aa2722061c5fd010a27142fb89c701860642063c9c5010a031c4e3810b031e1402085c0bb139e0214250888f0a9e138c09185ed139a272434186910d6218c4428885902161dbc542881f0aaa26a44e187010a3e26ea063c18f0262273427180c3826227344de80c7138a270455580c30c1a270a0c8c9c7031e04f44de418f8bfa273409883f4827b26fc29d85ad0d8604f40b7c9c7026217c44e6416b938e04c44e685fd137a270429f87dc82631abc09840e382d6038a03bc63900ed05ae0b589bd0bfa05ac4de89bf139a45441de84f3138105ae4df83031052215c274914d139905a61dc8aa8828b153462a413d947e2722098c13d139e04c44e486391e5a05140b2ca050109051629e8d55138904f64e681311392021430b86c50d223b542f989bd0776270426f8129138904c604289cd229a213c8608131139e18c437d4131810a167430b869321a2089405d81b681c717c44e4407f89be271203dc6090109005e16091650551000e00180170e3601fa001c08500f6038c26f85ed00061b1407786c5174618643f78b1516261ad45fe40ef8da61812001c07b01c617b400186930d8a2e3458d400381c61ac442b878f10a21ff4362807b0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x153c2a383f1010e112c4738d9d17ca06bc0aa805302ee09e20aac00f0216059c49a85a50942051c94f84e30b461a34356821b02a601a42a5854f010e112c0d78d9d11ce0554315814d09ae16d405381fd130204f658780d71525021e3158019010e0abc45385bd0f3d01a634686ad021612840b381470436054c49a862b001e04f42638069055e239a09ec167001e308434686ad021612840a3821b02a624d42d2929f025e016409e41678cea399c27084e5265e17b426f84e509c219d473384e302ce0bfc18080150d960bb48b18cb902e6323c0458ca1012e26842438ca91922069c3d182b702121ca48af846b211d059e36d80150d9a1ab4250843b074e3e8c985816709b905ce3ca82ff194232e465482b70602323c04b86cd05da322c08283210706069c3d1872922be11dc3ed8cbe8217138c0b9810b0cfa0a6473384e522c60a5c26f828f05ca0b8425080390c1604bc2638463050e0be44c0428780720c841438b0f01ae283a143c4b9261a1adc6218859103e016c04282870c32498c58a42998bf205ce2718173052f042c172829682e71394085828f05ca0b8430581a505320b8c11b805510c605cc6ec42a185c60b840078fef13a50a66170810b05c6003c2508299098e189c1d742998dc61bb417182e1001e39444e9429785321394097817a8217042c17182e5052e0264019867911ce233c1e382e1001e0ed4058429b96122f5c6368c3f1afa27f214bc00f02160b8c94c8d368217003c02e810a851f0a3c27284df0cfa399c31382968533003c250862d015a0cc402c82b0851f137c146800f05c60b84147862709ca301c74a823705510a5e17182e10cf21ab400784a10d1a274c603829e851f19f4315829705ca19e447385c3001e0a3c6008d2715ad0a5e4b28679001e0a3c346854b07cd0a3e33c800f0dc20dc438e828d89ca07fa145d2f105610a1e0b781e300f909e60db81ff0642035c00090091fd639048068ee304c6111c52442599472079c52c417f8c963cc2063c15305ca00b435680c681af36944ed40278fb230f4172802d004e00bc256801b09de21fc0bf868b0f2a051c22540b38ae62a349b940398072374c35380b30202248406b824f8ae64dcc1b08a8c81af040401c82790e221b2c06b800f184230a42a840d786ae1b2c34581010b72489401c827906c2239c38886cb0aa2035a080c101033f17b405980390c461c4435386cb0d160d5c1b085d1119619242dd804503a61544250916116c104062fc8039016617b431185c30bee0d841ab87110d4e24f46e985a3086e19f430a86cb0ba2232c0809373018e04de2728550820305440a99113161e25ac58f8d291155039e0c580fe81671c4413c85ed0bf2374c1fe8031003e188c3b885a30b8608c400786cb18421a9c34591cf05c20da41b38259005e00e468e8649277602cc4888905033e4c24073855081ff320c03e40e78d961a9c8e784ab003e1a9c36584e505f2458403e8379190500e613c82110bda188c6e987110bf200e43b883fd24e200c400f85a308c2170c0558230807309e42f685f7042200e438886230c920d84080862f015603fc1ab836704f217b4388862306d2084401c86490d1617dc6e9890506c2174411f81370d4e1b2c4658549173217e408f8459015604045f1891101ce01141278c4304ff021430d8a64849f0bb44b58bbb184a032c0f5832106020adc8568159097e37949b28097049d04de96c893d249904066e984e522461e5c2528dba81ff2d4453a8e5d17c602149328bb680730a1c13c83690422374c2fc86a70d961a2c13f83d907aa16e45b3922512623e9c09b81a1007204040ef81891bb100e607f90f500710a1e2fb8dd30bf2227413f83b307aa170401b8b0f160605bc0428a650c3628b213fc62306ce1a9c365868b0c8a11a423086f1205a0d341708e95055909e61ab88f504f227a40b742798bee247a10ac139133e4ff411481f28427085410989a7223509ce2fb8a2884e30f741f180571d8d03ae07589b6815f02bc058800f1809058e0f1816284c334a46e282b084bf0fac7e342578562013c5a44253886e11e2127ce331fc610147ef41778c4e1c744c08ad702ee121c3ca8a0c849b073c389424993aa1922005c267001509063bd8e8e844f089c4d681e71365089e0f08226847f116c70f40c181822c920c1c18307f908f60a889391ff61a0210fcc6b086d087629f87e88423374c44f420d8dba373a103c5310aaa3d4a0fdc61722b107d61a38015172907ce0938a2283e30ee456a407f80fe2e2a020c401008107be0938884839719bc0e541dfa2ba392a0eec5491369075e1ab8e6283a71ab418341d18596384a0e6c41b15d9047e3c1811e8397199c44c41c7899621ea0e2c6251a41070e13282d08353000c58440158dae00520cacc6f16f5063e2e08cff1bd102d605e8b43016a0564513816f1596023c18e8b3d0bda02fc59f41258c62021205ac0bd168604940b7808f016905be05e8b430102016c1ab89af1689049605e8b4300b604942fc81c3167904964e2812500b602f45a1816f011e2cf406d85bb0b820204116868b167e289c565824503222c1c38e8627068e063c1568bef122245a47e380cb184218bc38c884109ca00bc5a28e630aa1063e56580bd1686016c136818f06a206a20c7cae11cbe12ec9dc416f817a) (q (ReplayFast.packedGroup 6 0x186c2f6899311be38c40bb86250126025c04a87b310120cac49b8345002225d490f898d12d20dc44bf41a582ce003404b80950d26184c358899310a2000c3b79229131d02e64868167001a0ddc0108091800600e2006c09102ce02e400688f302ce338c1ab8922812300340488166833717b448940b9811e003449986950d62059a048c5ed229a244a006c8f3001a214441b890d245e0212006c19b10a20d2c006809106a200440b386150c461c7405c817996ea05762f6932481731a2c311871d12ba057405c8cc282bb145401140b98c460d0c90e82ac81232144404868b0c461c744ae852f000602d404980971202143c2aa8351124500361a881670d16188c38e895d034a0034048861524620b142c740918e3a0d0c3678809002201b40bc400d8c4616b405c800d0126025c04880951f9e3bec2f6873119f239dc21f801108b642049928fcb20f646e47c68407117605747a641a5869a01fa0cdc8ed10a21ecc0498095065505e6049809711fa487c4804177928622a20b3c16709d224720b3c167123905ce278807c82cf02f42fb853d012e025448b4155a27e2ed20a3c5ad0465043630f810d0452089407f81b718861b1c3648a250022286a086c61f25c603fe29e80b481db1a3428040a586a60bda038c1b7163d010e2a48324807f00fc26f828c807f031418c803f018a137c272814680832ee40f38c38807f00fc038801909c203146a384df00862c244c18041011e187462b404389c23b8c00c80c50512403c021900b021a4024272876080870294507916d008502961cf81b880c3003c62c40419612023c5f5403f80e2031414484df09ca07fc18f81471e623b8c01f80ff201605548068475072a0104281900f01da110c03080a48083031426f84e5063e07fc0a38f3100e23b8c07f900b02aa40341ca8475007e352c14484b30972010480780ed088602943a591d907ee00846228d9318c901060208ee282ab031427084df02aa13940a381ff063e01c407f900b1dc612cc06e9009008301048074155883e137c2728147063e07fc2a38bfb1dca38041d990e913a22e1c02881b719062c3c4fe89f913da187421640ff89be13940ff8019018a0a2426b84cf159240347bb901103923cc40328ee3007e376480781ad05660dca038c74909c2031407f848702aa139426284df00e10556062858081ff03142c084df09c20314272874903fe03fc038c147141e01c458440ff83fe1d24786920f019a055c07f414781ae023c4eb411189ca2fec43e401989c60062085cb650551006606284a10d4a1b2c007801900421c5460084e50d1a0c74085401989ca031418e86cb001e006438a8c010d4a1284346810b86a23864064c627151e260200cc4df0d4a1384062800f09420c7c0ff801925de051c0cd86270e22042c9e08111129a3afc06441478036042e00786270e224f0460981a48033137c06b81ff018a0c7c9cb8fb50216051c00c811a828f003c02c80531a6d04c60078d368033042c00c84df03fe031418f862706ca2e140538dd88237272c574410b8d1a12849cb84df018a1a94270800f0216153c70f410b81ae07fc18f894d0192403460f91632652296a084d1890561032618f81ff0042046c06b900c800f0c6400340c589c2021e03480c909ca021c112806909c6042c00784a1018a24d4084813109be017402c8875009e183c02a83310dda14bc56b8599064207fc9b884d709a624bc0aa86bb152619846c48c43028d055606b89d7179e38244ee413189421a3406280690d5a450c0434109818a042c2eb8934818b021c27280c50262137c08441318cea1ab406892c30f2a0bfc2f541098d9a1b2c35693051eba2d841fc8130818b031436d86cd0d96139404382ed09420fa41fd815509be131c98289a109ae22a41fc91c5191e34443ca8cbf19220bfc23b81090116328414e8179071632a43d1872882ab021c03486cd07d2031436584e505da137c982876109ae0fe46478d1119161e5465f8105012e0bfc0e484770116328414e838b195246f4394408789ca1384271800f010e1b6415882ed02aa4bc492241558db20a241bb82a90562362c9788ca1193a1e546548ced056e0e0c66f87a32355021e313800f010e0aa20a3cd6910ce2f445d58bff1771021e00782af028e042c49a84a10d1a2304043815317ea1664007808709be01a427182b100ae02b477281b70972252c6228d890ad6035c6b4829b22f212c20a9c09b1819051e03480c989c617fa043c6270192051c04386ad0942042c346893500d2454c2eb85aa810f021c08580c9126a4dc4007868d09860e1437941478216032449a8087001e1a3426186f3028e0e149b84147801e032408589350b4e2f92064c087001e0a2c26282ed193a32c4647804900ca03241c789a11152324467d81090eba1c94104820b1942362c65240c98dae051c06486ad1dae457a0a3cc8f0f2a0bb42e282ff13423284648820919520adc1284131a2261e5208fcabf1786101c5b74087801e04c440b40698216059c49a84e5010e01a42d284e3064215ac66640878216059c49a85bd0bf201a42d184a1028e138c19080871dca047c4618d9c823f1ab41a5811f1819021e03484e30642059c00784c30e3a3082034c4e10216059c49a85a30b4a12840a3862b09c61ab4007868d04364a7c0a980690a96) (ReplayFast.packedGroup 6 0xfac324403b8222000c01c800f005217b431581151a6d00a63158003008617b42fb85f902221b5c37187110dca0ac46138a451222031401d8615012e05440ac851905da2d4409e8c4f0cf64dc490690f501363fbc1af8dab0a561f3c014846b1776032c25f8c25056e3924146413d822218ac37282b1018a146479486d70d1616e402b920f172e0b841da403b8c2a2d44938803b0b86015c880403b8c2a3974345867d004a47f401d4135818a24c42a84115a64a483a088c5f700860c6431585ed0bf204540888911006d04565228765184e1922088c5f9000618542fb85ed00020654517800116a209145b68b73091e0902084cb51020728bc1228ad2819318ac61888bd05621b9432440a58d6e216c3e180b5227e2bfa044c0b5165a2ba44078b388087230c0648089014a18ac2c780431bb90226315858f0c5e03242fc834b008617dc38e834700061a2c06884890162005461b86f30112063c081831104a5040e4b5810281632fbc9dd801d01620422064cfc70bee17b406480430e3a0d1c162815d063a04444658a970cc9044608880430bda1c743159325031d04462fb815d063a06242fb815d063a0444315871d008603242f680f5058a2914001813d022a1224321411586ee0a240658bbb022a019c0ba8e49056e12fc09a87db1ab207ac856828682bb04443158043019217b416285f90d1626040e78375118a423c9138489031e25ac2f18137922237a2088c62f0bf2010c2fb8103961e210458840f5858a3f6c32140c9800604f438e83470c561a2c66685f701ea044406486f3026e0c7207ac5f9008617b4315928d0b1e2a5c3c4813d008618ac3458347055a00542c785ed0e3a1bcc22c8a970206068466688c301ea0b2c1a08374820718ac2fc8347055a163c0018043027a17b438e8a970c5e07d466685c10bee064448880b5005e040c12f82cb06ea423c174846b068206347e5850102b205e44b5815c82f30e0c0ae84bf1776032c61282b7052d05765fc8ac3162221046678c02827b17e438e862b0d160d1c366817f008604f40ae8b82827b1c7434583470d9a07440bf851f02f20d2c09e41799f8e17b42548043243a1c7431580450a5a3f6c847404382f21a2c021851f11860244365834706b20d442fc86a5027a17dc66680c9063a08bc11685bb047a2ea40eb9373023a071a0bcc8c30d1e0064001868b26fa0d1c3158551251a02ac0848d2c827b3fbc8cc880282231c7431586cb02f24672040c08514e2186c0408003010a1b144cb9159159e00e45a94081800614f404040938d8e46a2027cdd30d12003c71f804e809715ec406400780e2000c01c80210bee247c35286cb09421a2c00180390bda4e1c2fc81110bee024c6e992f700e2008402585f7000613942628007278e09e2025c003007201c418c802101261a9436584a10d1617b49c385f90222374c97b84e500fa001c02587750036046427e80b70b7209e2025c16d14ae49ca003c04b266e001a088c5ed00e2000c01c80210942374c35286cb0d16085c90b93b522b608e41fe84e509c607fc18f813c81bb008400340938bda0f542a78623000600e46e984e1022245fc22f40718bda1e5c03884c100e20f5406e85f70b720f4c2f68d330176188c1ed80b70d162314141809280e317b43cb89150c7e1a948bf85f9224601c42508003007218fc2f686230d1617dc15185c30c2a168c2728b0f07fa249c47c42a380b20a92038c003122a18fc8bf83510072448c25086a50d961a2c27284e305661c0c18e88ab00e216ec10b921705450ace25084c709c613940018039063a314a152c6cb10850a8e17584fc853b00440dc429b8d6e214434187e91f7e0fb214cc629262501d643a890a801b003403a4297801a16fa147c00d1d0d0a360068de4851700343924287801a0b52129c0c50a0109469519258846b2ddc47d8cca844f089c08689d683e307c439f422983b624ba067c6bf12d5013e114870f046a013c313870f019e0922027c62701ca1eec32480ab057e092c027878c846b189c3658919120a092c03682b1119e421432242298d3a15b444a856f017224b40e78db301c90876488825684371bd427184e9164601bc1dd8be3155101be59d821b043a01bc2fe8b38843b17e435e8c0284372c1410d85f916660d5c047421b83fa086c582821d0bf22cca10ecadf0d922c5430e821d046a39a210ecb150c3a12e44cb85f313ed086e0fe821b00de18945998b990be62cd4349914d10a2021430b89970a5e15843178f72843717e458241fd86c200820dcc233036d066e4b1819a835b10843ac8291206106960848d1a833734a41a383f90dde0ac20bfc54919ed05de8ad921704a5059e0018c448173189c0558cda812f0c8409981ff01ae05fa04acb1f014629d2049c085163e2ce45748bf314e900360068167010a48bc7db8838801b059c00680930172267467188510ede264400192291309024e05c8167012620e44298ce30d62264c349819a8127059c0068377004202e40d289130d561b143418093012e02540bb85ed1326256c671861910a218443d988090b32196c19590c9126e25d41708a0b043a25a20bbc167001a0ddc01080b9034a244c0bb85990ca6197435888510f6620242f68093012e02541938937002225d490f877312d105de0b380b9034a244c04b80950c22))) (q (ReplayFast.packedGroup 6 0x42201ec0bb082202ec20b81551b5e36b46cd8391007a17a413382651ab61e1c00041558d1205420a9c6891b6a0546180831c82431b7c3738649025a04ec27784d702ea04820a5c4ef017504f626b81308277198c3348d0f1d7633c405d82d9080e3412098cdbd1b821014657412d82761b7c37386490d16198c34486691d7633c42ed85fe81f34f7c07c8ca6824b04940968c9b04ca354a096c267103904966538d5704c635ba090c109017504569ed8ce08203040405d41099b6a04062028dae81931a2c34485fe817702ec0648b0a80f7155436a872f0d72081c3db865700f60c9a05dc1090d2e040405d85f7161236fc08a80850c2e1f7a08ac125021104460f78172821302ec35e8b10820302ec2a084e3160503262f880bb961e02ec064889d010a06a42d681fb03c9032658780bb113a1b4c35b885109be3cac58140bb932a2c3c05d8683113a1adc428827f0fd102ee05d8015161102ee5878683113a1adc42989951dde2112052c0a501921adc05d885081930324077c09101310326052803b013205bc4f48af681772f8c0b240a5813202941b486a50ada0d9c05cc6250a9a030c9af890519b502be2ca8a7c814b02940618595015e000c0478acd166629bc58c86950d8e0672057c0c30b2a029435b885106c231443418a7c814b026401d8003014a231c053c3610ba10296313809906ce1a942b68369018603948ee80b90c72000c35b885101861a0c1b08b9901de1fa40db82250d6e214441289d91485026601d802080ef166c2cf8c7680df10840d68ddb1df900ee01d804300dd00ee03780910075012e44784e51796026201dc06f00ee0d4401d86a50d16374c02591230b2a2e642f68a19159e18bc35888571062029c0528c42814f1654621809f0103021404087fb14bd0296501809f8c36021204dc485009502663148cad0176153c0a683d512e5025e363934480ef01bc001803b06a22e6425c8c51188501be1ab809b0076025c37a807707fe01bc0478b7d013e023c357879b0d6221443fe8098813f138403b409b89de01da04cc58d164d025e2f98076811342141384077854e01dc31c8fc70ad101de15386391431012e36588db1b7500ee2b9804b06ae023c1a8803b121e01dc2a483250cd207742938a331c464a3203bc357011e00ec1a88acd0d2a113406180b5163214ec5218996809700ec0dc85490f0a24bc2a4835123da1a9425484dd0822237201dc03b0d161c541ab835109de36841ad80710096152432685a11d7101c6352930901663ee42bc8e0a80971a9434586cb11b62f1a01dc04b0076030c357850106ae0d442b984a90d4a1a2c36585bb1ada3aea031c077024e2c4a025c6150076030c357804b079e1402025c68b0c2a152438a862912ba00ec35785c30cf619bc06185010ae63ac475d403b8a8e04b403840398a8e128c8ad921702ee383c41d40379c160cec9844015807600262fb8043001217b401b80390006010c2fb80150bda03145f18e5d1d364c34800885110b61fa43e1805b010a18640aa8f5b164100e600485bb045a08bc34586cf00c617dc0048043004217b45a88015045a0d145c783190206000200ac0390012170400181010096000c02180090072022400a85c10b7608b411785ed0d1603149128be31afe0a6c052809705b62e5c04c809f08c1025e35b88510f66021442086310c060c9c57240898072005400485bb045a08bc345806392c23072025c5ed0bee2d440218003016a2bf401d8b5901d2095201dc0090006067c01cc5f7008600242f68037911a00a618c800100420422012c01100fe008c81686a51ac9002601b80251106000c0218025005200dc1a28009189e19f42d1866f0cf6004400a85f90d163b84456930509ba3f2c0ec8f708053010c01280370c560d140048c4f0b4601fc33d85ed186217dc1578461015a2a2c01480c7068a086404d8c0480530024627862b006e0d1415780250b4601fc2f68be508c202b489181330302052a004c62b004a00dc1a282af002217dc2f68043000616e41e483d507b20734494802900720b9c68b8e21253a009c091802106323dc47708b5100122a5c8db819513d6172c031826314ba09646168a4c807300941ea85f70bf2000c28080030086009401b862b068a4f6415783d9079224a401c81cd0b7200442fb803b1f96062c18c8c4704fa0bfc111403b8006010c01280370c560d149ec82af07b20f244948039039a17dc1a0827d04f6311c18c822b031500e61a2891916d22f9c100835f263100de0988039006e00940568099189e2a2c33e8c310bf202ac2fb85ed0006094c057929f0302054a01cc00f000600941ea8be308ae116c01b83b3008617e448880ab0bee00a400a85ed1196309c52287af161a49240ed81cf236e14a4906849b0072103c01d86b710a2216c3fe87c3096a2c9489f8af0807702240904039945e1adc42887fd096a288a01bc02900860db2014c711004a17e4315868b001e1a941578037047e02ac627867b0af2012c12440258052044430a85f70086000c315868b001e00e4062809702a200ec627867b0cea19f4379855103a2029c3d7901326620094128852c814f18ac00785ed022203145f285f90006010c30a85f7012e00ec627868b005219d4379855102a24dc40c080c90b4619ec1578bc51516029c1ae8571241a) (q (ReplayFast.packedGroup 6 0x11429b86c70d6e2144023922d0d6e21449fe8a690ffa1632093c08f05c2011c0988f0f0b32063426f80110d6e21443b788250b5a06dc11285b10da6238c6d488d3024e06d2060c3b909e602ea023c4eb008e13940528147036e023c35b8859103e04340b780c1002201140fa81f283b316b414e404789661a0c35b8851008e06dc11281d512aa25c43f44047808e1adc42887fd0022011441584e70175011e04786b710b2207c25980a5021a05bc0238a6714c625040fa81d883ef02244b541f5821a05bc2aa8a7683e72f8c2c441eb83fa07961a4819083c3147477241dd821208da0edc6250e3a04020ecc0110089075e3618332824318b42a6812083a708cc0998199042a226a0e6c1f31345026e01a807c8017002c04d4135801604d2038c00b00e100960058024806f002c01b41c78016236a085c00b021506f600588708373002c4bd41ad80160e620d4c00b03a5067e0058e4c833b002c55741918016387a0c7c00b21fd0606005925082ff002c67a417d801631820bcc00b174105de005937c82eb002c8b0416580160a7a0afc00b08cd0576005839282ab002c9e44153801647aa0a8c00b17a505160059388827b002c9c3413b801645aa098c00b126104b600588c0824b002c68a4121801624aa08ac00b239d042600582168203002c37940f980161a0207bcff51f5e141c7f840ed810a2d2c95586b31c6d020600e801f0b5500e62a48044801b00342f6800d002a00e405280030d062dfc358885110ae20c405a808500d62a148dd808080d72a145014039801a01ac07b80390a9e223c8dc82988073003403580070c2a188c01080390bda2dfc07640f78042003403580070bda2dfc31192271432185407680398016151c462803881db1aec2f38a3c80d70054006c08f00d60034566406b8176002c0478acd00d600ec5a68ce310a21ecc076856914de18942a688c515c637e404240ed80161c7401d808f169a338c42983470c4e2d8c02280ed12ae332a076c6831632290c767406b80161c7401d8b4d19c6213c86086c3016a01ac1a3862713ea0114366851f0de62c9c2a48b19076e290c516406b80762d3405a86c30d2a2664094405192d602ea022c04500a201ac27f8b3881930eec05d406b808a03b4064859500d62bcc0528b3b008a1adc14d884f10b6187486087c3162a15341bd897722910146028807c81db000c599405180a2032626f804480a301440358af31672078405281f7167501160228b39166e30ec0428c690d6e21443f480c90c2e0054599406b810a014459c803b167603b4535806b016a1a440018b331d0a2892078c00b028903b6076805116721adc4288043166603c42fd808481e3014459c803b0bce2c5430e829a81db01ac05a40c9810a186c535406b8afe014459c803b16761a443618c3b010a04a40fd861b1666010c53540579222258c6ec405189d2011627880bd09c62f8c2fe80bb00a22c8c29981e30bee2ccc1dd80450ed1014602886f500d5014659d821b10f1011603c8a24807b187c721400d85da0082005c00d008a002c01e818900ae00f4005868b0dd61a2434686e707f24bc4158864b00a2045202bc03d001601140c4800b0dd21b9c1fc876d036d0146005868d02fa04ca01ec03d008b1074005403d807a002c374868b0d121a3437380bb01da36d40228daf05b2176c6d69271099e117c0c28db91292160c6a440459b6a02ec02284011b59011600586e90d161a34373805107ba0f8c1d0891108c900f600586e90dbe107401e8daf0e32133c00f92910b2d00f6005841d017636d4374868b0d1a1b9c2008dad0efe343402883e31dea0e841cb846480171b7c3738649007a002c2f98044801b1b7c37386488017002c0788cb301760034657840119750036005803d001a134c646400d81921a2c34683dd0016003407b88330dbe04942ee8cca801b1714345868d194e00f436f86e700ae0f943248cbb07c632dc245863d0bba03e423688cf193e326c00681bd0382241464a40f78d1a1a2c1ee843f001620cc6408ca70dd61b9c64d82b10bca0adc15a8c9f065e328a078c4cf0079002e01e84cf0176002c07b80bb0d161a341ee8130801702ec00580f101ef101c98f40f1826202ea005c00b1b3e1a3434586e70dd22a7c01e86df0d1219246e580f10a02134c0ac8d0901ee11946e4805708da0f8c01887551af60a3c0e088fb01fa353207bc68d1b961a2c1d083e50202308c66990f527e503c6346868b007a16446a680f11b920e841f28c2319dd03c601e85911a9a15fc6e586e71b3e03c4345868d18ba10fc2a9841f08da43bc4c387f50fe60e3c3af86f7084e140c0ed81a109a64fc46978d090b660aaa005c68b0d1a1b9c3748a9f017600f436f8405001616446658d5101ee261c01881211ace04240af84d31a1d048634588ce8213369c9ef803d04ce1d4c3a187a711f60b2c16987bb0502365207bcd510d161a341d083e518464fd2005c68d0d1602ec202843f007a1a2428084d302b2369c68780f71ba20e841f2908519aa002c6b340f7817610146d386df0dce19240ac868b0d1a317420f84750192177407b8d81037a0a3a07bc03d09161ba433486390afa03dc23c403d807a32ac01e812d191a1a240ba8150807b04b436f86e70c921a2c346813b0242054c01e83ff080e04f462e82d92226) (ReplayFast.packedGroup 6 0x5e0028013004202ec0218009002e0eec04b4021868e010c3138021026d005e009801702b202ec0218009068e230c38e83770c4e0a2465881010a92011403380ab0c921a3c31785ff0b8a18f42ed85dd0c7603940428bbb019607b41a78355029e22d40e182b71c9222c425f842526ca38ba033c71d068e189c65881010a92010c6f488cf1fba118200bc00500261402002c013010e147c1a38627015e152c62c8ec3028a02140098005008a0d1c1bb8627051246745568017122236ec3ca8ca9194232e41c182b700ce10943d181a7050d02be28f804500260d1c021871d0c4e192416587db0bfe18e42ed863b01e6051408088b1000a46746e380ae81e70d1c10e84e5016302ec18e84c112d502be48888488027004c042406b81f6095a009c04300120d1c38e862700261924317806b251a03cc9ec406b8086002438e80130c4e17cc0fe864914f621dc40084e10162038431f8b4f091603f402280af16ee13bc0be80b50b1a05c403540af802602c43138383068e13bc8848261015d03f60088b5a81631c7431386490be6230c5f440139f8e17cc1a3871d0c4e03f4974801326fe489c18e834b0161004e38e80fd25d2010c004862f0be607f42ce83110026489c1a8809f013204fc02340138be603f438e92e90622010c004862f068e189c0fe936b105e230c5f4863f0026040c6f040fd89de073c1c1871d0c4e17cc1a388c301fa275413087950202164c52740f384da03ca07ec347244e03f41a8919b151d01a603a810f04ea01a2091c0a1002a04a2050c015010a002430b8d890d8a00440b186d50142081c0a1807e81431ddc00881631532028410b84e502f6035c09181ba842f00440b18902840f153c3138464801300245a540ed801203b203bc00900ed040e004810282cf00240b3409580120252100c00904b1010600480408237002408d41958012065206bc00901ad03a600480e883fb00245a841fb80124f6a0fac00924e507ce00492aa83d700245ae41e580121aca0eec00927c107660048c4483ab002461741d1801238120dbc00911d506d60048ab88357002411041a580122a8a0cbc009173d063e004840882fb0024325416f80122af20b2c0091165058e004888682bb0024879414d8012257a098c009123d04ae004898a821f00245b940ff80122a72077c009163d03060048bb8814b002457e409f80122ba204cc00915a5025e0048b2c81270024468408f80122ac203ac009189101ae0048c5a80d300245c9406180122d6202dc0091469012e0048a74808f0024517403b801228e2017c00901220c6a015c6cf05c203e2010c9110349003617580f8801300842f6800d005e0084034802f00121adc42c876700560084035803b0bf2053409580bb024601f40b180b4807700bc98a86cd001a008490b915b00e9002600480210086011435b88510d06025c017802100963142017c03b001b0034010402d805a006c017879c8077002401080430d6e213c8608851101200ac5f1803b0d5e1a0c691808500b6011c08787e914d20c8c04280b518a217e42a18045198a12a47e485ed14e20ff47f085532419016e0428d230fd629da023c085016a010c35b88510d062a141a58a60801300ac010803b0d6e216c3e1804700b60024042861b0181011e015824300761adc4288683008e0a6c3f480112619011e07f802b800600860308047004200ec0154061808e00844cc8fbe808f14f403084df016900ae35b8853008e142c341802b1089018601d8061012615040474093808e2c9a047c0470f6901860108047013e29ba010c03b0042011c5a64021810a189c010871b011d008605a803b00c2024c01083470e3a189c671884f218227d402286cd020215240db871d22ce07448cc8b82812701847a080450d9a189c00786ad0952042c161816480c3338c429806107a20112030c0610696024c00881b705c21b3c671884f218245242a986ad095204c40ee925b031e0202049c01119c62144023868300fa0c248908bb280c326bc010403b81de026435380a500761b2c0fe80930a960da40ae81b700c208ca0aec56d01861c443128191125a092c1a480ab0491024e05a80a50032026435b88530d4e0294341815d008a024c00380a50076254c2a781ea82bb029401d8547172206dc003829d03c901ae35b885b0f86057489f8a1d0d6e21440b7815d0d06010c035808482df011c514415d816a011c0018a28801b17e400641478aa20402094c377007d011e0948047036d04a61128a1f0d6d036e31682b10dca1732057c79502b9023e8d18840808f1adc42b80470c5a021406d896d011e016c1498084811f036c04780850c2e011c316854d033e05f405740db801e011a057c6b710a21a0c06280ae808f021402386b710a2209401d85ad1bea065c34880470d6e21444128df5044a036c30b86c5025217ec05a41278a4a0112086c7210089011e023857f021a1adc42d87c3018344fc53140478b5a02d44cc80c1008e0d2435b8851028e1a0c09341478d9a0572093c0970089030635b8851104a06dc11281d5024e18742db83bd018225c49168a68824f023c0db822503aa1adc42888250b5a255493d8a67163648b435585e70f2625c2023c1270d6e216c3e188510b5a04340238683028e06ac113837b150d051e093810d03b22a02093c4df024e)))) (q (q (ReplayFast.packedGroup 6 0x1b402781fd001201dc0178042809f002c04884f103be1afc0e9403b8e221a9c1ab8033006e02ec378800b0122017400186cb0cf619f471c808124b20844180802500da483409d8a37019d009602286c70a5e254c2a880b704ee138c4558d89004900de353824e806701743889271006615cc6d0851b192e06a2019c05d24e2374c04886a7185636ec229801f017617fc2789163019d002e352803b000e002c01988828033062c04d400b8076001c0bf8003003215446d8836300160d1400a862700ba0d9400b80e50bfa01ac05d803707ba033a01dc01500ba000c1b080850d8a013c0fe80090c2e015c01d815d0bfe016c03884f90c1501c60ee8d928077005400481310a92189c01d8f67015618bc8628aa108c9016e1d98d9280af005402d8003009e002404281632052089406d80ab00ad016e00186270e221b2c062800f028d013e2fe836106ae005431380030e221b2c062800f06d23bfc46382a1009e154409a8da11da601c202bc00f118e084202ac54709460c1423c403b8d4e36c444f403787fa49c41d58036801b0684689811d0159002e00a8345118d001e00580070d3a017438886cb0bfa374c02b8a5500b6003426490bf1a06073c02a80bb0bee1afc3f0803b12d50156003869d0016015c365805d0bfa374c02d800d095602ec02a85f7001e0c5c0d781f680b706f41fe400d800e1a7402b805b00ba17f405d85f70d961afc4b59163003a006c006405b800e17f402a869d0bee0174365815318ba0f8c00e82eb0102049202bc4f1000d01562718006801b0204006400b800e138c005403b846602ec3b0915d190604e40cc400b9ba6001c34e826f00aa1afc2fe862500b617dc3658a19001600ec5088a3308ca117c054815307c500ee365805d000e1a742fe803b00b6002c137805501761afc31285f703be033c34781d302a642141a393d880ab016c003893b00aa02bc35f84f10266015a057c0070bee01541ee805d058e016c001855102ee08cc35f8a570e5613c409981cd1ea902b689380f880b7001c2fe800700b602b434e805d0e221b2c6d0803b016502b634e86cb038e087a02dc73900ab17f4003403b837a4b82003c05d058e01740fe800700260152003c00700ba07f4042859f0206026404f804b03e60b7430d800106321a9450c870b1bbe18bc2af400781de0174388803b0c4612dc02d803b002a17e405d800722ee01740fe8097076e040c0f9904d0b82408a02dc05d03fa00ec00a8007044a146412d85f9017645dc00180b5020607cc24790508053017401440558632015201dc05d03fa00246c4861d015a07ec057803b0132027c36487ac8077004c001805b0076080439a40ad8012187402e81fd0b36000c05a809f0a7627ca02ec7110c7201742f680ad06a202e42f8800903f6368404280450b3a37d4411883501de07cc0d940b9815a17c400940ad8e2218e42f68e13015902be001815c815b17cc05685f1046607ec818863920823624004805d031e08a449785c500061bd4057807312223bb481f808508e607d431b8df50f7220b43c8826b147602e40c28202817324447768d5d1fd606fc0e08fc11f02045c0ae80251312110c81e40af8be208cc49786390d461b2c0238a570bae17842648154815b17c41908187046617c418c81fb05fe0c0419081890be20bb42f9805d09ca02ec1ee81a51f0640cc8138e5510be3fb2050c5ed011300240fd8a9480bb189431c8f66800713a4001800909ce021405d85ad0186355426f80450c5e01740d2899b01dd01766aa86411ba6153412680b8807f06349f44031887e107c211804515b2078200bc0170062028400b8013002a00fa00bc3450c4e005c154805d00620894042801503b21b14009804080ff123c05d4041801239745f180250ef2010202ec08900670d1400a88c700222284467821300fe00cc056805d08c102261a280171809021e00a8008808716b472e86c717c6211425887ff0776010c592404180822c92033c1fd00ab040c0004017810a1b140188013002e02ec02a8015001236240ec859d02ba00941dc84b080ab00c400b80bb002201140b18013010a1b1400a80a10012362430b88450ffe02d4021cd89001220ac020ce4315e100960208d690181005e042833904da00c436780150012362430b859d002e004401281630b5e18bc48181c4802f17cc52281fd002a3624004809d04da00c41a280130c4e057402a871102fe0d94324801713aa0894035804280ab021430b80e91761010e04280090c2e362436283610632000452b81951c8600ea018c627068a067c02286c70e3603c40ea800300121b3c62c808502ce16740ee84b08043129c0d64017810a0054004859d0c2e1b146c180130356048c5f140138e3a230c0098017004204848ce80ab015a08d41c192910f2900860218013000a0f740db80170c4e0d1c0ce80bb0e3a19241658031019a07e49748021199a0ab402a85ff0e9208dc45086390bb6084c3c0837515ba0c440be40218e3a189c324862f0086008400440318e3a189c324862f0086004c00281b700120d1c5f7802184da2f24042401780260084002804300120d1c38e8627002e06dc1ee8cb102021544324862f0bfe1764254808514f2042a00bc017000a004c1a380430e3a189c0448031003e233c4e98a7f27b233fc32481451d2d) (q (ReplayFast.packedGroup 6 0x138c00e831d127a17b412d806680430c7c0ff80d7201d007601185f709ca009c01180c500fa00741e983d5266e137c440802501160082012c003013a17b4095814d012603541a581fd00fe00dc025402180461ab417a401d8046188c25080c50d5a008c00e802109be009c2e185a103fa00c4017834b004900c601184a1018a1ab400e80210b8616840188027098e04bc38e88cb06fe00b2018c6d90f7d008690b8231025e042436d84c6803b008c2fc84df00460f6c01380c5094217b41a581fd00620074029888f098e37c40104031804617b40fe80c509be009c1a584a10c1e00bc012c0250043153c017800302ca118c04280ef016a00c47ff401d87b600741428021189e19d42f68623003e00cc021805e809b00dc023404b810a3aa473c863102dd010e019858f25c200fc26181788067000c02140218bda188c001807d004207d401b803300874aec0464033806639547398ded01de0a4403f808e8067010404a8def01de2b2406c40278046009c26f84e500fa012c026805303fe035c019804300420c840fa80371c81010e06b81ff0085012e01184e509be138444781ff01ae016c021c321201d009e0118027111e137c2728033018a001c0ff80d7016e000c02d804b01de02d4030862120ee010c052405b81de01fc05a402780461ab406284a11c4a044c013805b0b42485c3d0405b9c4a1394063403fa1323a3c01f909c806717e4011c4e3004500961a583550065008e011854f018a063c6c4800909ca01f427080c5005e1b1c2a7854b0a5e219c40f8025011e03fc03f820e804b00bc297854f0a9603bc36380a3016a009422884e100fd008e06284a109be138c27280091b1201f402d861f00ba001c00180b500c2075c2a985550046049a02ec0070012187c0018d89032e02d4030922d03c6075c40d92630aa6049c20f80ec80b7138c062804a804b1384012404f809e428a02bcf07210e0a5481f40559f32056c807404fa14a141c7ec404583fe0c7c26280e68017002c0fd4043812a079c664402b8d5a00aa020c401017500fe20180ba807b101405d403b880e02ea01bc079017500ce28181a2805f151c02240298d9a0112010c54f053100660998cea802f000c005c017013e0064313808501d207f40038021008a002c01080450d9a00546c480610d86003443087b110961fb43f488730012167431380b5001e12a4014802f0cae1a64193809904da04b44e9402f80260294030800d0d8600546c488450ffe002441382dd013203146b4809703d239b40a5807c8053004c030800f0032189c00a80090d86003432a865f227a0ca41938553031a09b430492d30e4203bc0ee80411e4e113a010c00d00c21b0c00a8d89109620a401080b511ae01ea010c0150012137c04b85f3124a02ea00cc0151b12018400c8017013e1b0c006800710c21f7c08d88b68033021400a8d8900120184361800d002e027c00387e910c23b243ef88730f62107c37f86570aa600fc1944011841e45049c9400d810a186c30b80870095001e00384df03c9002e007819e800f150404b400380ba000c0058019004200bc01980bb006e001c01485f7058e00341198bd518ce2f345af848f048a40aa006c007006e00cc05d802f0016000c2fb80b514de123c1678204800f00dc00c8007001a004407785f7163100de0178019000e003400880210016017401b8aef16362b141348a66806f00cc05d80030032001c00680111ef205a2019c019000e0034008800b0042017400185f90bfa063c11981fd02ba00240fd83190b3635746c1402f8032001c0068011144200cc01780bb0bfa011a019c273008d00be0018019000e00340088f79005e227451f402f80ba28aa006c00d005217dc02286c70042002c02e8003168e1a1405e8a71007a2be2006c0290bfa01740108003005e0034970801f0d7e135c27884e303fe458c04d400d8d960174014869d0bee00640038365005e003438580230bfa002c022802100061afc01984f1017608cc0ff93370332037c6ff40338d7e02ec11986c70066047c3988247149603da019c6bf0176455463380df0a7a13c40ff80cf1a8e35a40ef8952805f1c44014869d0e1a154c2fb800b0042000c017915518ce037c29e837b0f82207c2c4402f8e2200a434e870d099e00a400585f70466017400c82c70d7e3ada014c05d004200641638028804b0ee405d402180320d44003401986ae00643658021014e06e2010c0850d96000c02e86a70016024401287110e1a0d8400c83570692064405d802f0042254c2a980370d8a00ec633803301be193c1bd8a6f15c619b43de403b8d8a08cc27881ff13ae34ec6b48bcd0d8a275c0a040378d8a1b2c001805d0d4e002c04880250e221c341b0801906ae0d240c880bb005e00844a98685006640a2010cbe30972008427d8054806745547218c66805f07f400481b502ba00da012c00b0122017400185fd03fa021400481fb06ae40a40e881ab041a07aa00cc00b012214bc00c85fd01110066019805d0d4e0da40058091005e374c1fe83ab095600ac0af93090d96045400f8367047646dc37880030e22135c1ab82f9004a01b451b8d3511260062017c711005e1bb444b4037947e03ba017c033006e011405d86f10d4e000c365803b005e1544250817516c100be1ab800b0122017400187110d96) (ReplayFast.packedGroup 5 0x8e00689a4800f1c5c003402189e2001a00dc00709e201f4010801b1d1d008600384ed02b234a47838021201e249c0d88f5880430564009801d801a07fa00dc00d02b2006c807801303fd006e003807302c227bc7ac808309ae13b401f40198bee001a008c011002f4cdc04691631eaa3d64068801f00820ff47ab40158be2001a009c4e9000d004601b8e02801b0044312800709d202d42fe800d00fe00145f185f7163202140f885108023001c27480b50bfa003403f8173000a2f8c27885f7002228845898b19006e03240318018802300440098015005200e40ed4015800e000c0b984e9016a00145f184f10bfa005401b8017165e2394064801983c61da200bc0070d8e13a405a800517c605cc00b87991036206491690c114d23f1c2f8862f259a2ca200bc00709d2044405a4015800e000c27480b502e6001451181ef1461004e00380110bee000c006817309d200145f184f10bfa003c71580090be2006400980370076280c515861f1b25004e11980050266380c10a8e528023001c2788005026617dc001817309d202d42fe8a29164e267c5a6803703de00e43b680091c050036003800d000e05cc2fe80370022134c27480b50d7e3a3c00384f10bfa0014694892707f2258c0cd8de300ae4ff2006c005144613a405a81730bfa17dc0064011800e05cc35f800709e200140998011000e01540714011800e13c40028133048e05b2006ca2901920042005c5fd000d002635f8007802e003400380051cba000c03086c310c2430404280091c1a07f2004c0070141001627180090026138c27284df000a138400e831f03fe035c9008e41004200f401d900b2012135c0224009802a08cc002c4e509be138c00e831d09c6002c009801500fa001427081fb00123fac4b1804d1ca5002600a84e3002607ec00480852052161405a400b89c6007418f84df03fe035c7f584e3002a000c005400589ca138c00e831d09c6006c81f800509c600540fd401b89c6007426f8020802b139400e84e309c2008c26f888f0bda00542e0801b25de4cdc18e87950b720f2c1ed800303021364269811902a204340ab800101a603840ca8929020e013c03f806880374cdc18e80e7180e097452b8046802b17b431184e109c6000c011801d0942139426386e3002a02c4992808c802b007427184e10046137c44780150bda139425084c700361b6c18e8003099e135468e813d00020654017831d00fa0094978824718a60372012c0e71f3605b4381855511fe01d200dc0230942131c27284e109c6007426b801b019a1f84058401b82ae006c8b180b0804713940118059002a4eca011c4e5098a))) (q (ReplayFast.packedGroup 3 0xa2c104820b00022914738400f9ca600345bc4007919e00341fe4005803a0084005800507f20142002c01d003200840058005000e04e481d90390082006a003c0210016003c0d78050800b0074005800700a2008400d800b000a249c00b816b00fe00140108062800f0074003802100160014312802525e2249c0ef8d850c92005c07a806f27f900960058050803b004401680230042064c010915d1c06001403e816b003a00d426985388047002c01180370049008e010800500450096010807c80230014010800b002a004c01180110e4602fc0754011804604cc008807c804704cc00e81cd00463cc2006c00d0f5d) (q (ReplayFast.packedGroup 1 0x8c010800b0022006400e800509ae132c26781cb0056001c007800d00220bb40c183fd003e0e3c8b18e891c363a44701804900ca072408281490eba) (ReplayFast.packedGroup 0 0x240018013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40964 : (runProg 6 (evenMask 217) (s40964,get4 s40964 0) p40964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h84 h88 h90 h95 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40964 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,Z7427,(R u1 Z4 1)⟩,⟨(R Z808 u78 78),(R Z4899 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1819,(R Z5683 u117 117),Z1819,Z1819⟩,⟨Z2722,(R Z6737 u88 88),Z2722,Z2722⟩⟩,⟨⟨Z165,Z3914,(R Z7673 u104 104),Z165⟩,⟨(R Z1072 u117 117),Z5236,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),(R Z6832 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R (R Z4283 u26 26) u90 90),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u95 Z1373 95),(R (R Z5352 u26 26) u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u108 Z2294 108),(R Z6192 u88 88),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u95 Z3246 95),(R Z6993 u28 28),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R u108 Z588 108),Z4654,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u95 Z1635 95),Z5508,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2458,(R Z6430 u104 104),Z2458,Z2458⟩,⟨Z3491,(R Z7205 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z7487,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z5712,Z1876,Z1876⟩,⟨(R u62 Z2792 62),Z6758,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z247,Z4022,(R Z7753 u28 28),Z247⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5980,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6869 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R (R Z4310 u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5372 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z647 u78 78),(R Z4751 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1692 65),Z5587,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6508 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z7267 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R Z7530 u28 28),(R u1 Z41 1)⟩,⟨Z922,(R Z5136 u84 84),Z922,Z922⟩,⟨Z1925,Z5742,Z1925,Z1925⟩,⟨(R u120 Z2860 120),(R Z6783 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4146 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2173 108),Z6028,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3124,Z6895,Z3124,Z3124⟩⟩,⟨⟨Z514,Z4426,Z514,Z514⟩,⟨Z1498,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1498,Z1498⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6302,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3355,(R Z7090 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4789 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R Z5613 u117 117),Z1735,Z1735⟩,⟨(R u116 Z2602 116),(R Z6610 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3618,(R Z7310 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7594 u28 28),Z88⟩,⟨Z971,(R (R Z5194 u26 26) u90 90),Z971,Z971⟩,⟨(R Z1972 u104 104),Z5821,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2948 57),(R Z6808 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4234,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R (R Z5333 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6114,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3201 126),Z6934,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z557,Z4552,Z557,Z557⟩,⟨(R u95 Z1592 95),Z5443,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R Z2427 u43 43),Z6374,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3427,(R Z7147 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z770 14),Z4841,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨(R u116 Z2649 116),Z6716,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3663,(R Z7378 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7445 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5062 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5689 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2735,Z6742,Z2735,Z2735⟩⟩,⟨⟨(R Z190 u84 84),Z3943,(R Z7705 u88 88),(R Z190 u84 84)⟩,⟨Z1076,Z5247,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5959,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4288 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1384 95),(R (R Z5357 u26 26) u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2313,Z6206,Z2313,Z2313⟩,⟨(R u95 Z3256 95),(R Z7011 u104 104),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u108 Z592 108),Z4666,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1644,Z5524,Z1644,Z1644⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6452 u88 88),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3503,Z7220,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7494,(R u65 Z29 65)⟩,⟨Z877,(R (R (R Z5082 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z6764,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z286,Z4042,Z7805,Z286⟩,⟨(R Z1124 u88 88),(R Z5288 u117 117),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5988 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6877 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4330,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5377 u26 26) u90 90),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2345,(R Z6252 u88 88),Z2345,Z2345⟩,⟨Z3322,Z7068,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4768 u26 26) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1700 65),Z5593,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R Z6516 u88 88) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,(R Z7278 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R Z7567 u88 88),(R u1 Z45 1)⟩,⟨Z935,(R Z5146 u84 84),Z935,Z935⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R u120 (R (R Z2928 u88 88) u104 104) 120),(R Z6788 u104 104),(R u120 (R (R Z2928 u88 88) u104 104) 120),(R u120 (R (R Z2928 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6041,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6901,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4472,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2382 126),(R Z6310 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z7107 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4794 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5627,Z1744,Z1744⟩,⟨Z2630,Z6630,Z2630,Z2630⟩,⟨Z3633,(R Z7332 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R Z7607 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5198 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1976 u104 104),(R Z5833 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6813 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4256 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z5338 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6126 u88 88),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6941 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4567,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u95 Z1598 95),Z5448,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u107 Z2433 107),Z6392,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3439,(R Z7158 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z777,Z4853,Z777,Z777⟩,⟨Z1765,(R Z5659 u117 117),Z1765,Z1765⟩,⟨Z2659,(R Z6720 u88 88),Z2659,Z2659⟩,⟨Z3672,(R Z7400 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R Z7450 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5696,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2744,Z6748,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3979 u84 84),(R (R Z7718 u88 88) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨Z2048,Z5968,Z2048,Z2048⟩,⟨(R u57 Z3019 57),(R Z6845 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4294 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1426,(R (R Z5362 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2320,(R Z6216 u104 104),Z2320,Z2320⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7046,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4679 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1663 1),Z5531,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2487 108),Z6470,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3515,(R Z7241 u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R (R Z7512 u28 28) u88 88),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,Z5731,Z1899,Z1899⟩,⟨Z2836,Z6772,Z2836,Z2836⟩⟩,⟨⟨(R Z295 u78 78),(R Z4124 u84 84),Z7822,(R Z295 u78 78)⟩,⟨(R Z1128 u88 88),Z5296,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2128 121),Z6000,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6886,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4344,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u95 Z1475 95),(R (R Z5390 u26 26) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u62 Z2351 62),Z6268,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z7072 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z663 14),Z4776,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1706,Z5601,Z1706,Z1706⟩,⟨(R Z2582 u52 52),(R Z6544 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3589,Z7294,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R Z7573 u104 104),(R u65 Z65 65)⟩,⟨Z943,(R Z5165 u84 84),Z943,Z943⟩,⟨Z1950,(R Z5770 u117 117),Z1950,Z1950⟩,⟨(R u57 Z2938 57),Z6794,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6057 u88 88),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3181 62),Z6919,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z529 107),Z4508,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u95 Z1583 95),(R (R Z5410 u26 26) u90 90),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R Z2396 u78 78),(R Z6330 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3384,(R Z7121 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),Z4801,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z5636,Z1751,Z1751⟩,⟨(R Z2637 u52 52),(R Z6654 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,(R (R Z7343 u28 28) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R Z7624 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z5203 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5846,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6819 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4261 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R Z5342 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6149 u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6961 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z580,Z4582,Z580,Z580⟩,⟨(R u95 Z1603 95),Z5454,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u107 Z2438 107),(R Z6408 u88 88),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,Z7181,Z3454,Z3454⟩⟩,⟨⟨Z794,Z4881,Z794,Z794⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6725,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3689,Z7405,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7469 u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1859 108),Z5707,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2780 62),(R Z6753 u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4002,(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),Z5262,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),Z5972,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z6860,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5367 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2326,Z6234,Z2326,Z2326⟩,⟨(R u126 Z3303 126),Z7053,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨(R u1 Z1675 1),(R Z5562 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6484,Z2507,Z2507⟩,⟨Z3524,(R (R Z7252 u28 28) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R Z7523 u28 28),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R Z5125 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1921 u117 117),Z5736,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2856 120),Z6778,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4136 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5308 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z6008,Z2161,Z2161⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6890 u88 88),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4400,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u95 Z1484 95),(R (R Z5395 u26 26) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 Z2360 62),Z6292,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4785 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1724,Z5606,Z1724,Z1724⟩,⟨(R u116 Z2589 116),(R Z6558 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,Z7301,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z7589 u28 28),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5176 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,(R Z5784 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2942 57),(R Z6801 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4208,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1208 u56 56),(R (R Z5328 u26 26) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6104,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3197 126),Z6925,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z546,Z4528,Z546,Z546⟩,⟨(R u95 Z1588 95),(R (R Z5417 u26 26) u90 90),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2415,(R Z6360 u88 88),Z2415,Z2415⟩,⟨Z3390,(R (R Z7132 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4834 u117 117),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1757,Z5646,Z1757,Z1757⟩,⟨(R u116 Z2644 116),(R Z6680 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3651,(R (R Z7357 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,Z3885,(R (R Z7647 u28 28) u104 104),Z161⟩,⟨Z1049,Z5215,Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5859 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6824 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4272 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1368 95),(R (R Z5347 u26 26) u90 90),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u108 Z2283 108),Z6176,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3232 u64 64),(R Z6972 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z584,(R Z4636 u117 117),Z584,Z584⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5486,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u107 Z2444 107),(R Z6412 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3471,Z7195,Z3471,Z3471⟩⟩,⟨⟨Z804,Z4887,Z804,Z804⟩,⟨(R u107 Z1799 107),Z5670,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6732,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3696,(R Z7413 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R (R Z7434 u28 28) u88 88),(R u1 Z5 1)⟩,⟨Z809,(R (R (R Z5057 u26 26) u84 84) u90 90),Z809,Z809⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨Z2723,(R Z6738 u28 28),Z2723,Z2723⟩⟩,⟨⟨Z166,Z3918,(R (R Z7689 u28 28) u88 88),Z166⟩,⟨(R Z1073 u117 117),Z5237,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6834 u88 88) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4284 u26 26) u90 90),Z387,Z387⟩,⟨Z1375,(R (R Z5353 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨(R u95 Z3247 95),(R Z6994 u28 28),(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩,⟨⟨Z589,(R Z4658 u117 117),Z589,Z589⟩,⟨(R u95 Z1638 95),Z5509,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2463,(R Z6432 u104 104),Z2463,Z2463⟩,⟨Z3498,Z7207,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z7489,(R u65 Z26 65)⟩,⟨Z859,(R (R (R Z5078 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨Z1879,(R Z5713 u117 117),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6759 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4026,(R (R Z7754 u28 28) u104 104),(R u14 Z267 14)⟩,⟨Z1119,Z5271,Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z5982,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z6871,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,(R (R Z4311 u26 26) u90 90),Z440,Z440⟩,⟨Z1447,(R (R Z5374 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1694 65),Z5590,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6510 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7272,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7539,(R u1 Z42 1)⟩,⟨Z924,(R Z5137 u84 84),Z924,Z924⟩,⟨Z1928,Z5746,Z1928,Z1928⟩,⟨(R Z2877 u117 117),Z6785,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4148 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5315 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u108 Z2175 108),Z6030,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4450,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1530 126),(R (R Z5401 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6304,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3357,(R Z7097 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4791 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1738,Z5616,Z1738,Z1738⟩,⟨Z2611,(R Z6611 u104 104),Z2611,Z2611⟩,⟨Z3619,Z7313,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R Z7596 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R (R Z5195 u26 26) u90 90),Z973,Z973⟩,⟨(R Z1973 u104 104),Z5822,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2949 121),Z6810,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4240 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R (R Z5334 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6116,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6936 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4562,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u95 Z1594 95),Z5444,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u107 Z2428 107),Z6376,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3428,Z7152,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z771 14),Z4842,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1762,Z5656,Z1762,Z1762⟩,⟨Z2651,Z6717,Z2651,Z2651⟩,⟨Z3665,(R Z7383 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7446 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5063 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),Z5692,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2740,(R Z6743 u104 104),Z2740,Z2740⟩⟩,⟨⟨(R Z191 u84 84),Z3947,(R Z7706 u88 88),(R Z191 u84 84)⟩,⟨Z1077,Z5248,Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5960,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4290 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u95 Z1385 95),(R (R Z5358 u26 26) u90 90),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2316,Z6208,Z2316,Z2316⟩,⟨(R u95 Z3257 95),(R Z7017 u104 104),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z593,Z4668,Z593,Z593⟩,⟨Z1651,Z5525,Z1651,Z1651⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6456 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3505,(R Z7222 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7496 u104 104),(R u65 Z30 65)⟩,⟨Z887,(R (R (R Z5083 u26 26) u84 84) u90 90),Z887,Z887⟩,⟨Z1895,Z5727,Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z6766,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,Z4046,(R Z7809 u104 104),Z289⟩,⟨(R Z1125 u88 88),Z5292,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),Z6882,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,Z4332,Z470,Z470⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2346,(R Z6256 u28 28),Z2346,Z2346⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z654 14),Z4770,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1701 65),Z5596,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),(R Z6524 u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,Z7280,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R Z7568 u28 28),(R u65 Z62 65)⟩,⟨Z938,(R Z5151 u84 84),Z938,Z938⟩,⟨Z1940,Z5763,Z1940,Z1940⟩,⟨(R u57 Z2933 57),Z6790,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5320 u26 26) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6044,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6910,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z522,Z4474,Z522,Z522⟩,⟨(R u95 Z1580 95),(R (R Z5406 u26 26) u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u126 Z2386 126),(R Z6311 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z7111,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z5631,Z1746,Z1746⟩,⟨Z2632,(R Z6634 u104 104),Z2632,Z2632⟩,⟨Z3635,(R Z7333 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,Z7612,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5200 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1977,(R Z5834 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6815,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4258 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R (R Z5339 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6131 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3206 126),Z6947,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z577,Z4570,Z577,Z577⟩,⟨(R u95 Z1600 95),Z5449,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u107 Z2434 107),Z6402,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,Z7160,Z3443,Z3443⟩⟩,⟨⟨Z783,(R Z4855 u117 117),Z783,Z783⟩,⟨Z1768,Z5661,Z1768,Z1768⟩,⟨Z2665,(R Z6721 u28 28),Z2665,Z2665⟩,⟨Z3674,(R Z7401 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z7461,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z5069 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1853 108),(R Z5698 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2745,Z6749,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3985 u26 26) u90 90),(R (R Z7724 u88 88) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,Z5258,Z1086,Z1086⟩,⟨Z2052,Z5969,Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R Z6847 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4295 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1430,(R (R Z5363 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2321,Z6224,Z2321,Z2321⟩,⟨(R u126 Z3293 126),Z7047,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4691,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1666 1),Z5540,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2493 108),Z6472,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3517,(R (R Z7243 u88 88) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R Z7514 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5107 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,Z5732,Z1902,Z1902⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨Z296,(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7824 u104 104),Z296⟩,⟨Z1129,(R Z5299 u117 117),Z1129,Z1129⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6887,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4347,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u95 Z1476 95),(R (R Z5391 u26 26) u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u62 Z2354 62),Z6272,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,Z7075,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z665 14),Z4777,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨(R Z2584 u52 52),(R Z6548 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R (R Z7578 u28 28) u88 88),(R u65 Z66 65)⟩,⟨Z958,(R (R Z5168 u84 84) u117 117),Z958,Z958⟩,⟨Z1955,Z5772,Z1955,Z1955⟩,⟨(R u57 Z2939 57),(R Z6796 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4192 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R (R Z5325 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6074,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3191 62),Z6920,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4510,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 Z1584 95),(R (R Z5411 u26 26) u90 90),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3385,(R (R Z7123 u88 88) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),Z4814,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z5637,Z1752,Z1752⟩,⟨(R u116 Z2640 116),(R Z6656 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3645,(R Z7346 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R Z7633 u28 28) u88 88),Z141⟩,⟨Z1044,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5849 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6821,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4263 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5344 u26 26) u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 Z2279 108),(R Z6150 u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3210 126),Z6964,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4624,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u95 Z1604 95),Z5462,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u107 Z2439 107),(R Z6409 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3455,(R Z7183 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z801,Z4883,Z801,Z801⟩,⟨(R Z1789 u43 43),Z5666,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6726 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3690,(R Z7406 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7471,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1860 116),Z5709,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2781 62),(R Z6754 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4006,(R Z7747 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5264 u117 117),Z1107,Z1107⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6862,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4306 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1443 u90 90),(R (R Z5368 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2330,Z6235,Z2330,Z2330⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7054,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z641,(R Z4716 u117 117),Z641,Z641⟩,⟨(R u1 Z1677 1),(R Z5573 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),(R (R Z6494 u28 28) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,(R Z7254 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R Z7524 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5127 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5737,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 Z2857 120),Z6779,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5309 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u44 44),(R Z6010 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u116 Z3115 116),(R Z6891 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z493,Z4404,Z493,Z493⟩,⟨(R u95 Z1485 95),(R (R Z5396 u26 26) u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 Z2362 62),Z6293,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R Z7084 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z4786 u26 26) u90 90),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1726,Z5609,Z1726,Z1726⟩,⟨(R u116 Z2590 116),(R Z6560 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3614,Z7304,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5188 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6803,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4212,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5329 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u107 Z2233 107),Z6106,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3198 126),Z6926,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z547,Z4531,Z547,Z547⟩,⟨(R u95 Z1589 95),Z5419,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2417,(R Z6362 u28 28),Z2417,Z2417⟩,⟨Z3422,(R Z7134 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4836,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1758,(R Z5648 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z6713,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3656,Z7370,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z162,Z3886,Z7661,Z162⟩,⟨Z1051,Z5228,Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z5865 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6826,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4274 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1369,Z1369⟩,⟨(R u108 Z2284 108),Z6180,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6976,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4648,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5492,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u107 Z2446 107),Z6422,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3472,Z7196,Z3472,Z3472⟩⟩,⟨⟨(R Z805 u78 78),Z4888,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u107 Z1808 107),Z5671,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2706 116),Z6733,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3707,Z7416,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7437 u88 88),(R u1 Z6 1)⟩,⟨(R Z810 u78 78),(R Z5059 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1825,Z5686,Z1825,Z1825⟩,⟨Z2726,Z6740,Z2726,Z2726⟩⟩,⟨⟨(R Z188 u84 84),Z3931,(R (R Z7690 u28 28) u88 88),(R Z188 u84 84)⟩,⟨(R Z1074 u117 117),Z5240,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),Z5957,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6836 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4286 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1378 95),(R (R Z5355 u26 26) u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2304,Z6202,Z2304,Z2304⟩,⟨Z3254,(R Z6995 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u108 Z590 108),(R Z4659 u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u95 Z1639 95),Z5521,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2469,Z6440,Z2469,Z2469⟩,⟨Z3500,(R Z7210 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7491 u28 28),(R u65 Z27 65)⟩,⟨Z864,(R (R (R Z5080 u26 26) u84 84) u90 90),Z864,Z864⟩,⟨Z1885,Z5715,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6761,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z270,Z4030,(R (R Z7760 u28 28) u104 104),Z270⟩,⟨Z1121,(R Z5273 u117 117),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6873,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4316,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1464,(R (R Z5375 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2342,Z6245,Z2342,Z2342⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u78 78),(R Z4755 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1695 65),Z5591,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6512 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7273 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R Z7541 u104 104),(R u1 Z43 1)⟩,⟨Z926,(R Z5138 u84 84),Z926,Z926⟩,⟨Z1930,(R Z5748 u117 117),Z1930,Z1930⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6786,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4150 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),Z6032,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6898,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),Z4462,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1535 126),(R (R Z5402 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R Z6306 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z7100,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4792 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,Z5625,Z1739,Z1739⟩,⟨Z2613,(R Z6612 u104 104),Z2613,Z2613⟩,⟨Z3620,(R Z7322 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7605,(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R (R Z5196 u26 26) u90 90),Z976,Z976⟩,⟨(R Z1974 u104 104),Z5826,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2950 121),Z6811,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R (R Z5335 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6120,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3203 126),Z6939,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z573,Z4564,Z573,Z573⟩,⟨(R u95 Z1595 95),Z5446,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2429,Z6380,Z2429,Z2429⟩,⟨Z3430,(R Z7153 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z772 14),(R Z4845 u117 117),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1763,Z5657,Z1763,Z1763⟩,⟨Z2655,Z6718,Z2655,Z2655⟩,⟨Z3668,Z7398,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7447 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),(R Z5065 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2741,Z6745,Z2741,Z2741⟩⟩,⟨⟨(R Z192 u84 84),Z3955,(R (R Z7707 u88 88) u104 104),(R Z192 u84 84)⟩,⟨Z1079,Z5251,Z1079,Z1079⟩,⟨Z2035,Z5962,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4291 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 Z1386 95),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2318,Z6212,Z2318,Z2318⟩,⟨Z3258,(R Z7042 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R Z1658 u88 88),Z5526,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u108 Z2481 108),Z6466,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3506,Z7232,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7501 u88 88),(R u65 Z31 65)⟩,⟨Z897,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z897,Z897⟩,⟨Z1897,(R Z5728 u117 117),Z1897,Z1897⟩,⟨(R u126 Z2818 126),(R Z6769 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R Z4121 u84 84),(R Z7818 u104 104),Z292⟩,⟨(R Z1126 u88 88),Z5293,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5992 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6884,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z481,Z4340,Z481,Z481⟩,⟨(R Z1472 u30 30),(R (R Z5380 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z656 14),Z4771,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u65 Z1703 65),Z5597,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩,⟨Z3574,(R Z7284 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7570,(R u65 Z63 65)⟩,⟨Z940,(R Z5155 u84 84),Z940,Z940⟩,⟨Z1945,Z5766,Z1945,Z1945⟩,⟨(R u57 Z2936 57),Z6792,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4176 u84 84) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,(R (R Z5321 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6052,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4498 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u95 Z1581 95),(R (R Z5407 u26 26) u90 90),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 Z2388 126),Z6322,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4797 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,Z5632,Z1749,Z1749⟩,⟨Z2633,Z6644,Z2633,Z2633⟩,⟨Z3641,Z7336,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R Z7613 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5201 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5841,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z6817,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4259 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R (R Z5340 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6949 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z578,(R Z4574 u117 117),Z578,Z578⟩,⟨(R u95 Z1601 95),Z5452,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨Z2435,Z6404,Z2435,Z2435⟩,⟨Z3446,(R Z7164 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z790,Z4857,Z790,Z790⟩,⟨Z1771,Z5662,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6723,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3675,Z7403,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7462,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1854 116),Z5701,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2772,Z6750,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3986 u26 26) u90 90),(R Z7741 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5260,Z1088,Z1088⟩,⟨(R Z2053 u56 56),Z5970,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),Z6857,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,(R (R Z5365 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2323,Z6232,Z2323,Z2323⟩,⟨(R u126 Z3294 126),(R Z7048 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4694 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1672 1),Z5544,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2499 108),(R Z6474 u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3519,(R Z7249 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3801,(R Z7515 u88 88),Z35⟩,⟨(R Z913 u84 84),(R Z5113 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z5733,Z1919,Z1919⟩,⟨(R Z2848 u56 56),(R Z6774 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7834 u104 104),(R Z297 u78 78)⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u44 44),Z6004,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6888,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4356 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1479,(R (R Z5392 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u62 Z2356 62),(R Z6276 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z7076,Z3337,Z3337⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4778,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1720,Z5603,Z1720,Z1720⟩,⟨Z2585,(R (R Z6550 u28 28) u104 104),Z2585,Z2585⟩,⟨Z3594,(R Z7297 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7581 u88 88),(R u65 Z67 65)⟩,⟨Z961,(R Z5170 u84 84),Z961,Z961⟩,⟨Z1956,Z5773,Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z6798,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4196,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R (R Z5326 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6082 u104 104),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6921 u88 88),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4516,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 Z1585 95),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2404,Z6352,Z2404,Z2404⟩,⟨Z3386,(R Z7129 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4826,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1755,Z5638,Z1755,Z1755⟩,⟨(R u116 Z2642 116),Z6664,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3647,(R Z7355 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z156,Z3883,(R Z7636 u88 88),Z156⟩,⟨Z1046,(R (R Z5206 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6822,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4264 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5345 u26 26) u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 Z2280 108),(R Z6151 u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3211,Z6965,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z582 108),Z4627,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u95 Z1605 95),(R Z5469 u117 117),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u107 Z2440 107),(R Z6410 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3456,(R Z7191 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z802,Z4884,Z802,Z802⟩,⟨(R Z1790 u43 43),Z5667,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2700 116),Z6730,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3691,Z7408,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7474 u104 104),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5710,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u62 Z2789 62),Z6756,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4010,(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6863,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4307 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2332,Z6236,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7055,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z644,(R Z4719 u117 117),Z644,Z644⟩,⟨(R u1 Z1678 1),(R Z5582 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),(R Z6502 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7265,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7525 u28 28),(R u1 Z39 1)⟩,⟨Z917,(R Z5128 u84 84),Z917,Z917⟩,⟨(R Z1923 u117 117),(R Z5739 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2858 120),Z6780,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4143 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5312,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2164 108),(R Z6012 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3116 108),Z6893,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z496,Z4420,Z496,Z496⟩,⟨(R u95 Z1487 95),(R (R Z5397 u26 26) u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6294,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3352,(R Z7085 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z705,(R (R Z4787 u26 26) u90 90),Z705,Z705⟩,⟨Z1729,Z5610,Z1729,Z1729⟩,⟨Z2596,Z6602,Z2596,Z2596⟩,⟨Z3615,Z7308,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7591 u28 28),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R Z5192 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,Z5818,Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z6806,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5330 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2241 107),Z6108,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3199 126),Z6932,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z548,(R Z4540 u117 117),Z548,Z548⟩,⟨(R u95 Z1590 95),Z5431,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2423 u43 43),(R Z6363 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩,⟨⟨Z758,Z4837,Z758,Z758⟩,⟨Z1759,Z5652,Z1759,Z1759⟩,⟨(R u116 Z2646 116),Z6714,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3658,(R Z7372 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z163,Z3895,Z7667,Z163⟩,⟨Z1054,(R Z5231 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5871 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4275 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R (R Z5350 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u108 Z2286 108),Z6184,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z6982 u28 28) u88 88),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z586,Z4650,Z586,Z586⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6424,Z2451,Z2451⟩,⟨Z3488,(R Z7197 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z806 u78 78),Z4892,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1814,Z5680,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6734,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3708,Z7417,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R (R Z7439 u88 88) u104 104),(R u1 Z7 1)⟩,⟨Z811,(R Z5061 u84 84),Z811,Z811⟩,⟨Z1831,Z5688,Z1831,Z1831⟩,⟨Z2729,Z6741,Z2729,Z2729⟩⟩,⟨⟨Z189,Z3935,(R (R (R Z7692 u28 28) u88 88) u104 104),Z189⟩,⟨(R Z1075 u117 117),(R Z5243 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),Z5958,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6838 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4287 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1379 95),(R (R Z5356 u26 26) u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2310,Z6204,Z2310,Z2310⟩,⟨(R u95 Z3255 95),(R (R Z6996 u28 28) u104 104),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4660 u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u95 Z1642 95),Z5522,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6450 u88 88),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7493,(R u65 Z28 65)⟩,⟨Z868,(R (R (R Z5081 u26 26) u84 84) u90 90),Z868,Z868⟩,⟨Z1893,Z5716,Z1893,Z1893⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6763,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z285,(R Z4034 u117 117),Z7800,Z285⟩,⟨(R Z1123 u88 88),Z5285,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 Z2119 121),(R Z5986 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z6875 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4328,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5376 u26 26) u90 90),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨Z3321,(R Z7063 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4761 u84 84),Z651,Z651⟩,⟨(R u65 Z1698 65),Z5592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R (R Z6514 u88 88) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7275,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R Z7547 u104 104),(R u1 Z44 1)⟩,⟨Z932,(R Z5142 u84 84),Z932,Z932⟩,⟨Z1931,(R Z5749 u117 117),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6787,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4160 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5317 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2187,Z6038,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6900,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4466,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1541 126),(R (R Z5403 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z6309 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z7102 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4793 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5626,Z1743,Z1743⟩,⟨Z2629,Z6620,Z2629,Z2629⟩,⟨Z3632,Z7325,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7606,(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R Z5197 u26 26) u90 90),Z982,Z982⟩,⟨Z1975,Z5830,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z6812,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4252,Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6124,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3204 126),Z6940,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z575,Z4566,Z575,Z575⟩,⟨(R u95 Z1597 95),Z5447,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2430,(R Z6382 u104 104),Z2430,Z2430⟩,⟨Z3437,Z7155,Z3437,Z3437⟩⟩,⟨⟨(R u14 Z774 14),Z4848,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1764,Z5658,Z1764,Z1764⟩,⟨Z2658,Z6719,Z2658,Z2658⟩,⟨Z3670,Z7399,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R (R Z7448 u28 28) u104 104),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5066 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z5694 u117 117),Z1848,Z1848⟩,⟨Z2743,Z6747,Z2743,Z2743⟩⟩,⟨⟨Z194,(R Z3978 u84 84),(R (R Z7713 u88 88) u104 104),Z194⟩,⟨Z1080,(R Z5254 u117 117),Z1080,Z1080⟩,⟨Z2041,Z5964,Z2041,Z2041⟩,⟨Z3018,(R (R Z6843 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4292 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5361 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2319,(R Z6214 u104 104),Z2319,Z2319⟩,⟨(R u126 Z3291 126),(R Z7043 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u14 Z603 14),Z4671,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R u108 Z2486 108),Z6468,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3512,(R Z7233 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R Z7502 u28 28),(R u65 Z32 65)⟩,⟨Z909,(R (R (R Z5086 u26 26) u84 84) u90 90),Z909,Z909⟩,⟨Z1898,Z5730,Z1898,Z1898⟩,⟨Z2825,Z6771,Z2825,Z2825⟩⟩,⟨⟨(R Z294 u78 78),(R Z4123 u84 84),Z7820,(R Z294 u78 78)⟩,⟨Z1127,(R Z5294 u117 117),Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z5998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4342,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u95 Z1474 95),(R (R Z5381 u26 26) u90 90),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2348,Z6266,Z2348,Z2348⟩,⟨Z3327,(R Z7071 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z657 14),Z4773,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1704 65),Z5600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u52 52),(R Z6542 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,Z7293,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7571,(R u65 Z64 65)⟩,⟨Z942,(R Z5156 u84 84),Z942,Z942⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R u57 Z2937 57),Z6793,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R (R Z5322 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6056,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6918,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4506,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u95 Z1582 95),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u126 Z2391 126),Z6328,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R (R Z7118 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4798 u26 26) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1750,(R Z5634 u117 117),Z1750,Z1750⟩,⟨(R Z2635 u52 52),Z6652,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,Z7337,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R Z7618 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,(R (R Z5202 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z5845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6818 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4260 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R (R Z5341 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6142,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3208 126),(R Z6954 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4576 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u95 Z1602 95),Z5453,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨Z2437,(R Z6406 u88 88),Z2437,Z2437⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z791,Z4867,Z791,Z791⟩,⟨(R Z1787 u43 43),Z5664,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2694 116),Z6724,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3677,Z7404,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R Z7463 u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5072 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5703 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 Z2777 62),Z6751,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3998,(R Z7742 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),Z5261,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2054 u56 56),Z5971,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),(R Z6858 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5366 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2325,Z6233,Z2325,Z2325⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7050,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z615,(R Z4696 u117 117),Z615,Z615⟩,⟨(R u1 Z1674 1),Z5561,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2504 u104 104),(R Z6476 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3521,(R Z7250 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R (R Z7517 u88 88) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5120 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5734 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2850 u56 56),Z6776,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4130 u84 84),(R Z7847 u104 104),(R Z298 u78 78)⟩,⟨(R u7 Z1135 7),Z5302,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u44 44),Z6006,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6889,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4399,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1481,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1481,Z1481⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6284,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3339,(R Z7077 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z4784 u26 26) u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1723,(R Z5604 u117 117),Z1723,Z1723⟩,⟨(R Z2586 u52 52),(R (R Z6552 u28 28) u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3596,Z7300,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R (R Z7583 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z5171 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6799,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4200,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R (R Z5327 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6092,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3195 126),(R Z6922 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z540,Z4524,Z540,Z540⟩,⟨(R u95 Z1586 95),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2411,(R Z6358 u88 88),Z2411,Z2411⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4832,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5641,Z1756,Z1756⟩,⟨(R u116 Z2643 116),Z6672,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3649,(R Z7356 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,Z3884,(R Z7645 u28 28),Z160⟩,⟨Z1047,(R (R Z5207 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z5858 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6823,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4266 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R (R Z5346 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2281 108),Z6172,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3228,(R Z6966 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z583,Z4630,Z583,Z583⟩,⟨Z1606,Z5483,Z1606,Z1606⟩,⟨Z2441,(R Z6411 u28 28),Z2441,Z2441⟩,⟨Z3458,(R Z7192 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z803,(R Z4885 u117 117),Z803,Z803⟩,⟨(R Z1791 u43 43),(R Z5668 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6731,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3692,(R Z7412 u88 88),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7480 u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z6757,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4018,(R Z7751 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z5267,Z1110,Z1110⟩,⟨(R u57 Z2093 57),Z5978,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6866,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4308 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1445 u84 84),(R (R Z5371 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2334,Z6238,Z2334,Z2334⟩,⟨(R u126 Z3306 126),Z7056,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4720 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z6506 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7266,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R (R Z7526 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z919,(R Z5132 u84 84),Z919,Z919⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R u120 Z2859 120),(R Z6782 u88 88),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4144 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R Z5313 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2166 108),Z6020,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6894,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z499,Z4424,Z499,Z499⟩,⟨Z1490,(R (R Z5398 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u62 Z2365 62),Z6300,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z7088,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4788 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨(R u116 Z2598 116),(R Z6609 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3616,(R Z7309 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3868,(R (R Z7592 u28 28) u104 104),Z87⟩,⟨Z969,(R (R Z5193 u26 26) u90 90),Z969,Z969⟩,⟨(R Z1971 u104 104),(R Z5819 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6807 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4231,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),(R (R Z5332 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6112,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3200 126),Z6933,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,Z4548,Z551,Z551⟩,⟨(R u95 Z1591 95),Z5437,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2426 u43 43),(R Z6364 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3425,Z7146,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z761 14),Z4838,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1760,Z5653,Z1760,Z1760⟩,⟨(R u116 Z2647 116),Z6715,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3661,Z7377,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z164,(R Z3903 u84 84),(R Z7668 u104 104),Z164⟩,⟨Z1070,Z5235,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z5886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6831 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4282 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1372 95),(R (R Z5351 u26 26) u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u108 Z2287 108),Z6188,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6985 u88 88),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4651,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u95 Z1633 95),Z5502,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R Z807 u78 78),Z4897,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6735,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3710,(R Z7418 u104 104),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40964 ok40964)
