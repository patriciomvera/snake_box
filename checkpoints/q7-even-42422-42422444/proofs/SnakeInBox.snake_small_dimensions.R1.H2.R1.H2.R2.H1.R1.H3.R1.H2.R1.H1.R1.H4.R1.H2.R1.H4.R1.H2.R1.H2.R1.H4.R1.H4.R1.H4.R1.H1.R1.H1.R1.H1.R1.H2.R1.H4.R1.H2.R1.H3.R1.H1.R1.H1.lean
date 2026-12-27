import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 56628540153895) (lf 8043681219631762702360) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 118760007204926) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758734477) (lf 3375481) (lf 13758734477) (lf 13758734477)) (node (lf 12819243183) (lf 15033172008) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 126459138850916) (lf 14966972615) (lf 14966972615)) (node (lf 1958097) (lf 7674701299961603538964) (lf 1958097) (lf 1958097))) (node (node (lf 10268893331) (lf 11543830572) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 8634058105779951190060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 1103472079396962336) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854497302812229816) (lf 891817192172601406) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 1144050653250650164) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690051161) (lf 108861986488346) (lf 53332690051161) (lf 53332690051161)) (lf 3195157))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 162730942472230) (lf 139648178307096) (lf 162730942472230) (lf 162730942472230)) (node (lf 8634058124478226456714) (lf 136352864600136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136354878750920) (lf 118761215164496) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 1144039658134208552) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 9371972930014716657754) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007715) (lf 6125057710773940551712) (lf 1007715) (lf 1007715))) (node (node (lf 119307280507029) (lf 125353654517812) (lf 119307280507029) (lf 119307280507029)) (node (lf 12752142490) (lf 1026920777309929524) (lf 12752142490) (lf 12752142490)) (node (lf 50033349713947) (lf 134705074077790) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544365527102) (lf 8191291221909447508030) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87046201075363972919787536) (lf 17046683659) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 8412634131997808754742) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 122056528871456) (lf 141302345490649) (lf 141302345490649)) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 105557411659816) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 139651667968076) (lf 121510062301387) (lf 121510062301387)) (node (lf 129207784521898) (lf 8191093036038052151308) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456909) (lf 864774700399067160) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 8043600165833586163756) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9371999957110039068772) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7453232293481722200100) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10404368998033136959498) (lf 900825487650652224) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575583) (lf 13690830900) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 82473304375316) (lf 1810525) (lf 1810525)) (lf 2105593)) (node (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 8634085132875273601078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746396616225063072) (lf 108862791794726) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440941))) (node (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 96768634470564) (lf 12885426216) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 17114718443) (lf 7674755338759085572108) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 105562176487464) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 8265060173910305767468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564253847) (lf 16443228222) (lf 14564253847) (lf 14564253847)) (node (lf 17114783975) (lf 8781559996377811468324) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832279693) (lf 1053952273028038728) (lf 14832279693) (lf 14832279693)) (node (lf 35738356162593) (lf 1053962166686400564) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 90170020102166) (lf 123710025195727) (lf 123710025195727)) (lf 3514795)) (node (node (lf 55528894308389) (lf 94568200896536) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 8412634137495366893632) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382426180) (lf 111062486171696) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473719)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8633977029991542095896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 112163608428616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 114362363281476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 16643981352) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 128658296356966) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 8781370837496880168982) (lf 16040730801) (lf 16040730801))) (node (node (lf 12282159251) (lf 1026915279751708679) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 9150593961442522431532) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272217) (lf 1103503965234642976) (lf 15101272217) (lf 15101272217)) (node (lf 1007725) (lf 909834889216999492) (lf 1007725) (lf 1007725))) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 8265006136212335362102) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 130852219371546) (lf 53332689952801) (lf 53332689952801)) (lf 3211543))) (node (node (node (lf 1597603) (lf 3342675) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 8634103130781108699160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609034) (lf 130856380121176) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 819749693805723692) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 9371999951612480929882) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 7674584212968361459744) (lf 679987) (lf 679987))) (node (node (lf 101715631349909) (lf 900819985864507399) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 918839882200645684) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 87970325725196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388959) (lf 8191264204709729747014) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805780625) (lf 1117012562409111563) (lf 10805780625) (lf 10805780625)) (node (lf 55530236715013) (lf 119858981978166) (lf 55530236715013) (lf 55530236715013)) (node (lf 141302345490593) (lf 12349374500) (lf 141302345490593) (lf 141302345490593)) (lf 3227941))) (node (node (node (lf 882795696851353733) (lf 3375461) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 59926672416805) (lf 126450682724392) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793849485) (lf 8634058123372137234508) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742765) (lf 7674611223571009454092) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 10201653272) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 8043645201829859950636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794259) (lf 16442818572) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 828759099465662500) (lf 2040053) (lf 2040053))) (node (node (lf 1269907) (lf 981890277923356683) (lf 1269907) (lf 1269907)) (node (lf 140200686117047) (lf 1053954470104891444) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305051) (lf 91269397528596) (lf 15101305051) (lf 15101305051)) (lf 2105537)) (node (node (lf 15235063971) (lf 774702701744554008) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 9371972910223507357750) (lf 56629748359235) (lf 56629748359235)) (node (lf 6778806339) (lf 122056931524646) (lf 6778806339) (lf 6778806339)) (lf 3211569))) (node (node (node (lf 1663115) (lf 3211631) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 1116998268757737512) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 9372062994310682837068) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 8191327223218675843084) (lf 16040911055) (lf 16040911055))) (node (node (lf 29138736029701) (lf 119852807553035) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966907031) (lf 16443375696) (lf 14966907031) (lf 14966907031)) (node (lf 16577781943) (lf 828759099599880230) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 13690830859) (lf 120956615032972) (lf 120956615032972)) (node (lf 175926222913568) (lf 1035951066443415604) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114603743) (lf 104463671476246) (lf 17114603743) (lf 17114603743)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 819738698689445912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460473106039095364) (lf 123158187999296) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13134604257418382180388) (lf 12752191550) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 8412634115505134338072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 8486421118188385828936) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504023753) (lf 111063962566726) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187979) (lf 3219847) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 1035947767908483112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 139653681234026) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248690353) (lf 8781587010278994346006) (lf 17248690353) (lf 17248690353))) (node (node (lf 18143619768341) (lf 105562444922932) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475160) (lf 9371972904725949218860) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709622395033) (lf 1103478676869480486) (lf 123709622395033) (lf 123709622395033)) (node (lf 2105565) (lf 936859785516154954) (lf 2105565) (lf 2105565))) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 7527172402059630149686) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517664) (lf 96767761055776) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 918828887084204072) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 9371999941716876279880) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176132714901618730) (lf 828747003226963980) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 2214731789) (lf 9060024331) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 981879282806980652) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 9371972933313251541088) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 909828290536620064) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278484) (lf 12214951990) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823216672815) (lf 1035933474257109044) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733373595) (lf 12349177868) (lf 121510733373595) (lf 121510733373595)) (lf 1153061708850118846)) (node (node (lf 15100813457) (lf 1053965467167572064) (lf 15100813457) (lf 15100813457)) (node (lf 112713432342723) (lf 128655075131446) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345441489) (lf 114360215797796) (lf 141302345441489) (lf 141302345441489)) (lf 3408169))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 864791188308672552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 8634085144969901506636) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 882806691430170636) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1008889888475185176) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 7527172396562072010796) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 16442982432) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7453340379872779288612) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 13422878792) (lf 14698111123) (lf 14698111123)) (node (lf 12819292319) (lf 15033172020) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 107762072190996) (lf 1843421) (lf 1843421)) (lf 3227907)) (node (node (lf 15235113123) (lf 10200875032) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 9372062982216054931510) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 108863060230186) (lf 15369789603) (lf 15369789603)) (lf 3391797))) (node (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1144024264971190312) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 128657491050586) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 7010483405318030360596) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10268876933) (lf 125353386082344) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669463) (lf 125355869110316) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568621060246) (lf 1103466580496564236) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307161204) (lf 972878685722574886) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846487) (lf 1117004866834595916) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1035953265466703924) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 118757322850326) (lf 14967070927) (lf 14967070927)) (lf 3162383)) (node (node (lf 125355869642914) (lf 7527091320773662916632) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 136352327729216) (lf 13490512069) (lf 13490512069)) (node (lf 1099004218327990436) (lf 13960151120) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 125354526933016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 123158724870216) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040037) (lf 130855172161606) (lf 2040037) (lf 2040037))) (node (node (lf 1695889) (lf 3441021) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 1053965465221333032) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 9371954915616207143002) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 7453277323980437848090) (lf 1007735) (lf 1007735))) (node (node (lf 1261056276323049494) (lf 119852807651339) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12819259547) (lf 864791188308672564) (lf 12819259547) (lf 12819259547)) (node (lf 52233044189267) (lf 134702926594110) (lf 52233044189267) (lf 52233044189267)) (node (lf 69826438225983) (lf 1071971072872398928) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53330676293663) (lf 16644104312) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 8633977046484216512566) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 108862389141536) (lf 123710025212121) (lf 123710025212121)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 1053936877918584872) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 125358016593996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 129207851638955) (lf 7453205258689818394636) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 123154362793995) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 1116987273641361452) (lf 3691405331) (lf 3691405331)) (node (lf 123709085524113) (lf 9371999954911015813216) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 8191210140623480274976) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320454294) (lf 1026920777309929483) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 96114251527134608588390430) (lf 981894675969933364) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253867162) (lf 114358605185036) (lf 999920078253867162) (lf 999920078253867162)) (lf 17249067257)) (node (node (lf 123708011454609) (lf 1144037459715145824) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 8412697182392592056374) (lf 125907840311429) (lf 125907840311429)) (node (lf 8302034753247350751392) (lf 96768163708966) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3424615) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1026920777309929512) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 8634103159368411021388) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 999900281742016524) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 1143997877296545816) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8633977040986658373676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054535) (lf 16443113520) (lf 14967054535) (lf 14967054535)) (node (lf 7986798647) (lf 8191237164420267802660) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328853) (lf 981894679258415176) (lf 14832328853) (lf 14832328853)) (node (lf 140200551833775) (lf 16643981364) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 118757188632596) (lf 69825498701915) (lf 69825498701915)) (lf 3318163)) (node (node (lf 29140078338083) (lf 774702702281457688) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893165251) (lf 9371846814931498893376) (lf 13893165251) (lf 13893165251)) (node (lf 15772442819) (lf 12349472816) (lf 15772442819) (lf 15772442819)) (lf 3522869))) (node (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1053954470104891432) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 126458870415456) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 7453223277486374420500) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256524826167014998022) (lf 136348770959400) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 139649520484396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1103472078994309146) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 909828291610361904) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112411) (lf 15033171975) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 1117019159478976564) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114587343) (lf 91269800181786) (lf 17114587343) (lf 17114587343)) (lf 3293455)) (node (node (lf 125355869642884) (lf 105563317338136) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399365) (lf 8486484164185122619456) (lf 14027399365) (lf 14027399365)) (node (lf 13208400242012121219110) (lf 107764890763326) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522881))))) (node (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 30239724199971) (lf 8265042148516679974936) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979623499) (lf 8486529200181396406336) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 122058542137406) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 15301640232) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 128658162139236) (lf 16040714439) (lf 16040714439)) (node (lf 1958065) (lf 7969903248337021779988) (lf 1958065) (lf 1958065))) (node (node (lf 100615985504407) (lf 11543085067) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 9371927868729675431980) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549304248486395928) (lf 134702523744288) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1040507) (lf 909831590682116158) (lf 1040507) (lf 1040507))) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 111061009776666) (lf 53332690051105) (lf 53332690051105)) (lf 3227925))) (node (node (node (lf 1597579) (lf 3260753) (lf 1597579) (lf 1597579)) (node (lf 162730942472228) (lf 8412697165899917639704) (lf 162730942472228) (lf 162730942472228)) (node (lf 8634058123378647646346) (lf 139651399532616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 122059750096976) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1117019159478976552) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8634112174264247173210) (lf 14027448525) (lf 14027448525)) (node (lf 1007667) (lf 7010501426313609642016) (lf 1007667) (lf 1007667))) (node (node (lf 101715631349911) (lf 126452897726516) (lf 101715631349911) (lf 101715631349911)) (node (lf 12752076954) (lf 1053942375476805684) (lf 12752076954) (lf 12752076954)) (node (lf 104576584825608357357961290) (lf 1103503968455868496) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953151) (lf 8191327250706466537534) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805829785) (lf 1008926169741606923) (lf 10805829785) (lf 10805829785)) (node (lf 42336097181763) (lf 8633995060882726027318) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025179297) (lf 130852622024736) (lf 123710025179297) (lf 123710025179297)) (lf 3244321))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 426024) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 8265123241897275113548) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071985919098699946) (lf 8781388846397831544844) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 900803497418096664) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 8412535047308448284716) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 9372063008604333998182) (lf 6107586627) (lf 6107586627)) (node (lf 991349) (lf 7674593222366639472676) (lf 991349) (lf 991349))) (node (node (lf 10404368998033136959498) (lf 12886007872) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114341567) (lf 981896874993221684) (lf 17114341567) (lf 17114341567)) (node (lf 6510321755) (lf 84672327663636) (lf 6510321755) (lf 6510321755)) (lf 17249018081)) (node (node (lf 11208532131) (lf 1144039658134208523) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 9150593966940080570422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 111061815083046) (lf 1859683) (lf 1859683)) (lf 3457325))) (node (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 981890277923356712) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376005711) (lf 9371981929517390020684) (lf 6376005711) (lf 6376005711)) (node (lf 16040943823) (lf 7969903243938975268876) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 109960223064104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 8412634126500250615852) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577667223) (lf 16443277380) (lf 16577667223) (lf 16577667223)) (node (lf 2089207) (lf 8191291207615796346916) (lf 2089207) (lf 2089207))) (node (node (lf 87971266199692) (lf 1117002667811340360) (lf 87971266199692) (lf 87971266199692)) (node (lf 175926223028272) (lf 1117012562409111604) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 91269531746326) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 55528088969221) (lf 8412490000317058220056) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964805) (lf 9150503900445091135552) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382426148) (lf 114361021104176) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 9150485864056349065240) (lf 100617059360931) (lf 100617059360931)) (node (lf 113813212455107) (lf 8043699260418551283784) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 118760409858116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 17046683688) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412365) (lf 136354877866086) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105553) (lf 828759098526138390) (lf 2105553) (lf 2105553))) (node (node (lf 12282224791) (lf 1026915282100977708) (lf 12282224791) (lf 12282224791)) (node (lf 105565532897432) (lf 9371954890327439704108) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711885001) (lf 1103475378200330276) (lf 16711885001) (lf 16711885001)) (node (lf 893021) (lf 936856486981271620) (lf 893021) (lf 893021))) (node (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 8412580088802280210486) (lf 6644359235) (lf 6644359235)) (node (lf 53332555800609) (lf 90170691190816) (lf 53332555800609) (lf 53332555800609)) (lf 3227927))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 94561490010152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928820162635) (lf 8634058121173113978952) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176133265261609002) (lf 130856782774366) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 864785690750517292) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 9372063002007264231514) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 8191093047033168429088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 119307817394325) (lf 900819990092513334) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823350956087) (lf 12885426228) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825607806998102042) (lf 91268860657676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310257855) (lf 8191291228506517274698) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12953329817) (lf 1144034160575987723) (lf 12953329817) (lf 12953329817)) (node (lf 11953940561512800755778) (lf 123157516910646) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 123709890961617) (lf 104464611000356) (lf 123709890961617) (lf 123709890961617)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 128649974415400) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 9150566957436944203852) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 8191120057635816423436) (lf 7315693645) (lf 7315693645))) (node (node (lf 936845490254913676) (lf 10200743947) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11363716796102272647188) (lf 8265006130714777223212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728707) (lf 16442884116) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 855785095276511268) (lf 2007269) (lf 2007269))) (node (node (lf 14698111123) (lf 1008911878707740736) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117039) (lf 1117004865827602484) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853197) (lf 96766955749396) (lf 14832853197) (lf 14832853197)) (lf 17248821441)) (node (node (lf 11476983971) (lf 83566373699608) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 9150620988537844842550) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181492323) (lf 130853024677926) (lf 7181492323) (lf 7181492323)) (lf 3244337))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 13422362664) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 123159932829786) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 5682272796012252938260) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 119856096297000) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 9371864818334892130348) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716375) (lf 16443441240) (lf 16577716375) (lf 16577716375)) (node (lf 2023607) (lf 855785095410728998) (lf 2023607) (lf 2023607))) (node (node (lf 120957017686156) (lf 13691347020) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115691389105) (lf 1053965465221333044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 107762206408726) (lf 15101321375) (lf 15101321375)) (lf 3244301)) (node (node (lf 125905692565667) (lf 10200973336) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188665412) (lf 125357211287616) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15369789637) (lf 13154844740) (lf 15369789637) (lf 15369789637)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 8633995044390051610648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 8633995070778330677320) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040039) (lf 114362497499206) (lf 2040039) (lf 2040039))) (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 139654620758136) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753461969072) (lf 7453205266386399789082) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 48929945346069) (lf 109960223064116) (lf 48929945346069) (lf 48929945346069)) (node (lf 1116998273120780440) (lf 9150638997438796218412) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136904298930329) (lf 134702523793446) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007261) (lf 972888582535184458) (lf 2007261) (lf 2007261))) (node (node (lf 14966841503) (lf 15704342539) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 109963377180726) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600452128) (lf 12349341728) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 11543085096) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 9372062992111659581512) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 7453178237092054122508) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 100064618266635) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1008900880973856812) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 8634112177562782056544) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 972878685319921696) (lf 2007219) (lf 2007219))) (node (node (lf 972865490711134356) (lf 981884780365135883) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216672799) (lf 1116998268757737524) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245066955) (lf 107761535320076) (lf 122610245066955) (lf 122610245066955)) (lf 1153061708849987774)) (node (node (lf 15101075617) (lf 1053965465221333003) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311491) (lf 136351656640566) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 118758262374436) (lf 123709622460577) (lf 123709622460577)) (lf 3424553))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 12214255656) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990906280989769924) (lf 9150593979034708475980) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 1035911486239457304) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 109962706092076) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 16443015204) (lf 14967054547) (lf 14967054547)) (node (lf 8121147447) (lf 7674701308757696561188) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797005) (lf 13422362635) (lf 10805797005) (lf 10805797005)) (node (lf 17114325175) (lf 15301640244) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 108861583835156) (lf 1810637) (lf 1810637)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 981868287690604568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 109964048269376) (lf 13490512067) (lf 13490512067)) (node (lf 15772475619) (lf 111062083518506) (lf 15772475619) (lf 15772475619)) (lf 3424565))) (node (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 13690830888) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 136354072559706) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 7969714097152671875092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83572884127876) (lf 126452897726504) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642742935) (lf 126455380754476) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 1103496267847827476) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228128799) (lf 1144026463994478603) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 1053967664244621364) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114587355) (lf 122055857782806) (lf 17114587355) (lf 17114587355)) (lf 3211535)) (node (node (lf 1026915284114751620) (lf 100065759117336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 139650862661696) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 14497022040) (lf 1892455) (lf 1892455)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 125357748158536) (lf 129207314768067) (lf 129207314768067)) (node (lf 1876169) (lf 114362765934666) (lf 1876169) (lf 1876169))) (node (node (lf 1302667) (lf 3473789) (lf 1302667) (lf 1302667)) (node (lf 35737416572945) (lf 1117015860944044072) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502292496) (lf 8486529214475047567450) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 882806692369694746) (lf 974947) (lf 974947))) (node (node (lf 1261056276323049492) (lf 119856096297012) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12819194011) (lf 918834384642424884) (lf 12819194011) (lf 12819194011)) (node (lf 52233044189259) (lf 134703731900490) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544902529118) (lf 999917876880851032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293657) (lf 16643981323) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 9150485880549023481910) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 111061412429856) (lf 123710025212113) (lf 123710025212113)) (lf 3195163))) (node (node (node (lf 9592613182896179609605) (lf 3342687) (lf 9592613182896179609605) (lf 9592613182896179609605)) (node (lf 15771984035) (lf 1116987273641295912) (lf 15771984035) (lf 15771984035)) (node (lf 100344827939109294114947084) (lf 126457528238156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857656139978) (lf 6125057699778824273932) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 126452897726475) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 1144008871808237612) (lf 1499315) (lf 1499315)) (node (lf 14027399313) (lf 9372063005305799114848) (lf 14027399313) (lf 14027399313)) (node (lf 1859795) (lf 8781587015776552484896) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320454292) (lf 1035927978913873974) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 11732696719070564040734) (lf 1026930672914726964) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999920078253801626) (lf 118756651761676) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105599)) (node (node (lf 8265006124671624741008) (lf 1035953267681312868) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026932878649893058) (lf 8634058111277509328950) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005191840) (lf 12349390886) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309867))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1035927976698888232) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 9150611993433217990732) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584176538449985582) (lf 1071957875780075532) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161191059) (lf 94560953106443) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 9371846803936382615596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716441) (lf 1507445) (lf 16577716441) (lf 16577716441)) (node (lf 17114800375) (lf 7453376408669798318116) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832328845) (lf 1008916276754251848) (lf 14832328845) (lf 14832328845)) (node (lf 140200551833759) (lf 17046683700) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034719) (lf 122055723565076) (lf 53332690034719) (lf 53332690034719)) (lf 3326211)) (node (node (lf 55528894275619) (lf 6715389545532692463640) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 112163071557696) (lf 15503843527) (lf 15503843527)) (node (lf 15772442787) (lf 104465416306736) (lf 15772442787) (lf 15772442787)) (lf 3359031))) (node (node (node (lf 11610988677) (lf 3424627) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 1117004865827602472) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 128657893703776) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 7969741118750436147220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256632915856673923078) (lf 139646432772107) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 8265123224305089069100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1103475377529241626) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018073) (lf 936849889374634032) (lf 17249018073) (lf 17249018073))) (node (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 1144040757645852724) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114587295) (lf 96767358402586) (lf 17114587295) (lf 17114587295)) (lf 3326223)) (node (node (lf 1368103) (lf 9150449835259330035736) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 8634058116775067467840) (lf 14564270277) (lf 14564270277)) (node (lf 13208400238163494748198) (lf 108864402407486) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3547567))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 8412616101106624823320) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 8634103152771341254720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 108864805060676) (lf 16577781959) (lf 16577781959))) (node (node (lf 139275) (lf 3424633) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 15435874344) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 136354743648356) (lf 16040845519) (lf 16040845519)) (node (lf 17248936145) (lf 7969930269934786052116) (lf 17248936145) (lf 17248936145))) (node (node (lf 10671562903) (lf 11543863340) (lf 10671562903) (lf 10671562903)) (node (lf 136902151184567) (lf 8412724198492798189612) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 1103496268653133856) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 936853188446388286) (lf 1007723) (lf 1007723))) (node (node (lf 12819112095) (lf 15301640203) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 105565330604086) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 118757591285786) (lf 53332690018385) (lf 53332690018385)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8634085116382599184408) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 8265123239698251857992) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030211084363) (lf 130855843250256) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 1117021358502264872) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573321) (lf 9150621008329054142554) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 7305649331493499338784) (lf 811091) (lf 811091))) (node (node (lf 119307817394327) (lf 136347495333899) (lf 119307817394327) (lf 119307817394327)) (node (lf 11946770586) (lf 1116992771199516724) (lf 11946770586) (lf 11946770586)) (node (lf 104576584825608357357961242) (lf 1103503968992739416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358887615) (lf 8191327254005001420868) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12953329823) (lf 1026940571136852058) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 9150503894947532996662) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 91270471270436) (lf 141302345490641) (lf 141302345490641)) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 119852807651368) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 8412697194487219961932) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742821) (lf 828755799320117260) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879587985) (lf 900803497686532120) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 7527136367765052981292) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 9372063010803357253738) (lf 6107586579) (lf 6107586579)) (node (lf 958565) (lf 8191102056431446442020) (lf 958565) (lf 958565))) (node (node (lf 1302683) (lf 12885426187) (lf 1302683) (lf 1302683)) (node (lf 106115691372719) (lf 1026932871938015284) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 87970862596116) (lf 6241869901) (lf 6241869901)) (lf 17249018049)) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 8486529194683838267446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6913040483) (lf 114360350015526) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 1269899) (lf 3441003) (lf 1269899) (lf 1269899)) (node (lf 95119165653132) (lf 1008911876090232872) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449747535) (lf 9150639015030982262860) (lf 7449747535) (lf 7449747535)) (node (lf 16040943791) (lf 8191264172823892541452) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 1105960) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8486421102795223040044) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 16443293766) (lf 14967005335) (lf 14967005335)) (node (lf 17114783927) (lf 8781587017975575740452) (lf 17114783927) (lf 17114783927))) (node (node (lf 120957017735316) (lf 1144024265575612488) (lf 120957017735316) (lf 120957017735316)) (node (lf 175926223028256) (lf 1144034160575987764) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195679) (lf 96767089967126) (lf 123710025195679) (lf 123710025195679)) (lf 3383707)) (node (node (lf 29140078338053) (lf 9150359763266782461976) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852103) (lf 9371864829330008408128) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604253569890156580) (lf 118759067680816) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 9371846792941266337816) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 8265060189303468556360) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892581) (lf 122058944790596) (lf 1892581) (lf 1892581))) (node (node (lf 253963) (lf 3539321) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 1008926169741606952) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 139653412798566) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105521) (lf 909828289865531414) (lf 2105521) (lf 2105521))) (node (node (lf 6715326495144419672198) (lf 1116987273641295883) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136352328261814) (lf 8634103141776224976940) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564270233) (lf 134702523777060) (lf 14564270233) (lf 14564270233)) (node (lf 1711434936395595868) (lf 999906881764573252) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14966579355) (lf 15436177510) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8486367065097252634678) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 91270202834976) (lf 53332287299617) (lf 53332287299617)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 819749693805658152) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 9150566955237920948296) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261412394) (lf 7453160222693544607756) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 918828887084269612) (lf 12953460881) (lf 12953460881)) (node (lf 14027432137) (lf 8634103170363527299168) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 8781388857392947822624) (lf 2023669) (lf 2023669))) (node (node (lf 119309428007061) (lf 12214919222) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823350956079) (lf 981890277923356724) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610379350219) (lf 93467883945996) (lf 122610379350219) (lf 122610379350219)) (lf 140203773386943)) (node (node (lf 15100813465) (lf 1026943869403299936) (lf 15100813465) (lf 15100813465)) (node (lf 11953832472922519257092) (lf 125356540198966) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890961569) (lf 107763145932836) (lf 123709890961569) (lf 123709890961569)) (lf 3309863))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 136347495333928) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9371927886321861476428) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 7453277316283856453644) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 981868290710913048) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 8412580083304722071596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728659) (lf 16442900502) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 972878685588357156) (lf 2023543) (lf 2023543))) (node (node (lf 1794203) (lf 1008911876090232843) (lf 1794203) (lf 1794203)) (node (lf 140200686117023) (lf 1144026463994478644) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810651) (lf 12349243412) (lf 1810651) (lf 1810651)) (lf 3162371)) (node (node (lf 12013854883) (lf 819738698689347608) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 96768432144426) (lf 15772459235) (lf 15772459235)) (lf 3309873))) (node (node (node (lf 9887652990688889487364) (lf 3260783) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1026930672914726952) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 125358956118106) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 7453160227091591118868) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243006692703223812) (lf 123154362794024) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505339063) (lf 119858310889516) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568621060294) (lf 16443490398) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2039929) (lf 882806693175001126) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1008918475777507404) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 1117015860944044084) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 108861718052886) (lf 140202833862863) (lf 140202833862863)) (lf 3293453)) (node (node (lf 125905692565637) (lf 1026904284635496472) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061658452038) (lf 126456722931776) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15369789605) (lf 13289062470) (lf 15369789605) (lf 15369789605)) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 119856968712216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 9371864833728054919240) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892553) (lf 118760544075846) (lf 1892553) (lf 1892553))) (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 1026943867054456872) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 8412724223781565628506) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958563) (lf 7453250302382673575962) (lf 958563) (lf 958563))) (node (node (lf 48930482233367) (lf 1105972) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261784) (lf 9371999926323713490988) (lf 136352328261784) (lf 136352328261784)) (node (lf 1117015867454455960) (lf 1103512761730449446) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17181868252) (lf 1071967774337515594) (lf 17181868252) (lf 17181868252))) (node (node (lf 8191210140627843104918) (lf 15704612970) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 8043681236124437119030) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 104464342564896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 981879282806915112) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 119860458373196) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411962027) (lf 6051252709085342334988) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 112159246352395) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 1026915279751774252) (lf 3557187603) (lf 3557187603)) (node (lf 14027432081) (lf 9150621011627589025888) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 7674701306558673305632) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 1008906381149601846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11732417495893667069982) (lf 918844280247222324) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 108861046964236) (lf 122610245001371) (lf 122610245001371)) (lf 1153061708313116862)) (node (node (lf 106113677861009) (lf 1053965467436007520) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840344261) (lf 139650191573046) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441441) (lf 122056797306916) (lf 141302345441441) (lf 141302345441441)) (lf 3457321))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 981884780365135912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936861435992506508) (lf 9371954907919625748556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 936849886958714892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570224147) (lf 1053925882802143243) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 8043681230626878980140) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352199) (lf 16443031590) (lf 14564352199) (lf 14564352199)) (node (lf 8523800679) (lf 8191210142822503530532) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832378011) (lf 13422911560) (lf 14832378011) (lf 14832378011)) (node (lf 17114325167) (lf 15435874356) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 111060607123476) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 1351717) (lf 1026904284635398168) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 8043681241621995257920) (lf 13893181639) (lf 13893181639)) (node (lf 15504007363) (lf 114360618450986) (lf 15504007363) (lf 15504007363)) (lf 3473717))) (node (node (node (lf 11611021453) (lf 3482023) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 981896874993221672) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 139652607492186) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 6125057704176870785044) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 136348502523944) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 128654404042796) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568620961942) (lf 134702523662358) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 206716307144792) (lf 8781623047872106397734) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6375612447) (lf 14630838362) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 1117018059967332404) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 130851950936086) (lf 14967070879) (lf 14967070879)) (lf 3244303)) (node (node (lf 125355399856260) (lf 8412535036313332006936) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 8265123235300205346880) (lf 14027399367) (lf 14027399367)) (node (lf 61029808365607) (lf 14899675230) (lf 61029808365607) (lf 61029808365607)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 1333091880732508196) (lf 128653061865496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 126457259802696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16711983305) (lf 122059347443786) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433739) (lf 3506557) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 1053967664244621352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 8634103167064992415834) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 7453340374375221149722) (lf 974931) (lf 974931))) (node (node (lf 88520954929301) (lf 123154362794036) (lf 88520954929301) (lf 88520954929301)) (node (lf 12013887643) (lf 12214255668) (lf 12013887643) (lf 12013887643)) (node (lf 51133398278219) (lf 134704134553680) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544902529086) (lf 1071975470918910040) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625612834976808763408) (lf 16644137080) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 112162400469046) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 114359947362336) (lf 123710025212065) (lf 123710025212065)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1144008871808172072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 128656551526476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857656139946) (lf 7010501415318493364236) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10035389090458612408332) (lf 83571943735320) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12282388643) (lf 7527091331768779194412) (lf 12282388643) (lf 12282388643)) (node (lf 15101206673) (lf 9371981942711529554020) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 7010510435711887654948) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1116992772475125814) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 1053952271081603124) (lf 12953575607) (lf 12953575607)) (node (lf 990912328639266970) (lf 122055186694156) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249067233)) (node (node (lf 2617548835) (lf 1053967664244621323) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 9150566945342316298294) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005126304) (lf 104464745218086) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375405))) (node (node (node (lf 221195) (lf 3506535) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1053942375476805672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9371972922318135263308) (lf 1695823) (lf 1695823)) (node (lf 13503584176538181550126) (lf 7453340366678639755276) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 9060122664) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 112161729380396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967054487) (lf 2007224) (lf 14967054487) (lf 14967054487)) (node (lf 2040055) (lf 8191246171619522560036) (lf 2040055) (lf 2040055))) (node (node (lf 10805747853) (lf 1026930675263766600) (lf 10805747853) (lf 10805747853)) (node (lf 9371810785588483047582) (lf 1026940568519524404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913153249393756454942) (lf 130851816718356) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3449251)) (node (node (lf 29140078370853) (lf 7379472332187444281368) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 8043699256020504772672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8634112179769926238370) (lf 107763951239216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183))) (node (node (node (lf 13758472325) (lf 3539315) (lf 13758472325) (lf 13758472325)) (node (lf 11879702699) (lf 1144026463994478632) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 136354475212896) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 8781397857995132813332) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256632915856606773254) (lf 94567060111404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 8412697176895033917484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 134702523695130) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018041) (lf 972878686393663536) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375596055) (lf 15033171979) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 1117021358502264884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9371954918371161129118) (lf 12349292570) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490065)) (node (node (lf 30239321546787) (lf 7527172385566955733016) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335817) (lf 8486511185782886891584) (lf 14564335817) (lf 14564335817)) (node (lf 15504007367) (lf 111063425695806) (lf 15504007367) (lf 15504007367)) (lf 3227973))))) (node (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8486403077401597247512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 9371972915721065496640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 111063828348996) (lf 15503777959) (lf 15503777959))) (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (node (lf 12819226795) (lf 15704342568) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 139653278580836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936113) (lf 8191327227616722354196) (lf 17248936113) (lf 17248936113))) (node (node (lf 12282175639) (lf 981879282806915083) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 8634085127377715462188) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 1103500666699710496) (lf 16711950553) (lf 16711950553)) (node (lf 1007707) (lf 972881985465417790) (lf 1007707) (lf 1007707))) (node (node (lf 14966595743) (lf 15301959780) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 8043645207327418089526) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 122056126218266) (lf 53332690018337) (lf 53332690018337)) (lf 3162391))) (node (node (node (lf 1597587) (lf 3277139) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 9150593950447406153752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 8412697192288196706376) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 122060286967896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1144050653250650152) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448521) (lf 9150639022727563657306) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 7453223284083444187168) (lf 811059) (lf 811059))) (node (node (lf 119309428007063) (lf 139646432870411) (lf 119309428007063) (lf 119309428007063)) (node (lf 104465551409306) (lf 1144014369366392884) (lf 104465551409306) (lf 104465551409306)) (node (lf 104576584825608357357895706) (lf 81373255860236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358756543) (lf 7674755370644922777670) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15100813471) (lf 1053962168901124186) (lf 15100813471) (lf 15100813471)) (node (lf 42336097181701) (lf 9371864823832450269238) (lf 42336097181701) (lf 42336097181701)) (node (lf 123710025113761) (lf 96768029491236) (lf 123710025113761) (lf 123710025113761)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 123151745187880) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8486484170782192386124) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 7453250294686092181516) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027071633) (lf 918817891967762443) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703204) (lf 105564659515436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1522266157645053970) (lf 2007163) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 958517) (lf 8781397866791225835556) (lf 958517) (lf 958517))) (node (node (lf 14698143899) (lf 12886040640) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372703) (lf 1035940071326974004) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 90169885884436) (lf 6510321741) (lf 6510321741)) (lf 2105569)) (node (node (lf 12013838499) (lf 1144042956669141003) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8634103147273783115830) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 118758396592166) (lf 7181475939) (lf 7181475939)) (lf 3178801))) (node (node (node (lf 1400971) (lf 3457387) (lf 1400971) (lf 1400971)) (node (lf 96768634421388) (lf 1026926274868150312) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302214727) (lf 9371999943915899535436) (lf 5302214727) (lf 5302214727)) (node (lf 17114718439) (lf 8781559983183671934988) (lf 17114718439) (lf 17114718439))) (node (node (lf 29138736029715) (lf 327691) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 8633995055385167888428) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 16443326538) (lf 14161600663) (lf 14161600663)) (node (lf 2023655) (lf 8781650068370359042084) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735308) (lf 13691314252) (lf 120957017735308) (lf 120957017735308)) (node (lf 1441187619047604256) (lf 1026943867054456884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321423) (lf 12349259798) (lf 15101321423) (lf 15101321423)) (lf 3178765)) (node (node (lf 55528894341157) (lf 9371720692151699734552) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 119859653066816) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076771388835266596) (lf 130853695766576) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211583)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 112160387203096) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 8412634141893413404744) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711999717) (lf 130855037943876) (lf 16711999717) (lf 16711999717))) (node (node (lf 81605370723245044590002182) (lf 3187075) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1026940568519524392) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 136355146301546) (lf 53331750395977) (lf 53331750395977)) (node (lf 1712305) (lf 8191291199919214952470) (lf 1712305) (lf 1712305))) (node (node (lf 1253401) (lf 100064618266676) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 9150611975841031946284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711884953) (lf 1103496268921569316) (lf 16711884953) (lf 16711884953)) (node (lf 2105589) (lf 1071964475802632260) (lf 2105589) (lf 2105589))) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8633941017687197483062) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517712) (lf 93469226123296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 864785690750451752) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551710789) (lf 8634103157169387765832) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288167125515646877738) (lf 6272586616372495335436) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187857) (lf 83571943604235) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 11543150636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 9150612004428334268512) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007267) (lf 828759099197227040) (lf 2007267) (lf 2007267))) (node (node (lf 119309428072601) (lf 12214255627) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956063) (lf 1026926274868150324) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350171) (lf 96766418878476) (lf 122610379350171) (lf 122610379350171)) (lf 1153061708850118878)) (node (node (lf 12953329809) (lf 1035951068658057312) (lf 12953329809) (lf 12953329809)) (node (lf 11953940561512599404548) (lf 126456051843126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709890896033) (lf 108862657576996) (lf 123709890896033) (lf 123709890896033)) (lf 3375401))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 139646432870440) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 8412724216084984234060) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 855785093665898508) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 981868287690473483) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9371810775139363586092) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 16442933274) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 7305766427282834440228) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 1026926277485690944) (lf 14698143899) (lf 14698143899)) (node (lf 12819292335) (lf 14630469684) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 104463537258516) (lf 15101305037) (lf 15101305037)) (lf 3195139)) (node (node (lf 15235080355) (lf 900803493189976088) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 9371999931821271629878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 107763548586026) (lf 15369789635) (lf 15369789635)) (lf 3375413))) (node (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 126458467762266) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 6051252713483388846100) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268876947) (lf 125351036780551) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878626533526) (lf 16443621486) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1693419988264583256) (lf 909828290939273254) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846491) (lf 1008918473160097803) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744825) (lf 1144037459110920244) (lf 141300197744825) (lf 141300197744825)) (node (lf 140202833862815) (lf 114359276273686) (lf 140202833862815) (lf 140202833862815)) (lf 3326221)) (node (node (lf 94569074278532) (lf 7379517368183718068248) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658452036) (lf 128655746220096) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15369543845) (lf 13557497930) (lf 15369543845) (lf 15369543845)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 123155503644696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509461699) (lf 119860189937736) (lf 129206509461699) (lf 129206509461699)) (node (lf 16711999689) (lf 122059079008326) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 1035951066443415592) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 828759098794573850) (lf 958547) (lf 958547))) (node (node (lf 48930482233365) (lf 425995) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819259563) (lf 9372062976718496792620) (lf 12819259563) (lf 12819259563)) (node (lf 1794139) (lf 1103512761998884906) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 972891881070067792) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 8412616117599299239990) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 107762877497376) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 1008900880973791272) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 123158993305676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411765419) (lf 6272613637970259607564) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 1105931) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 1053936877918650412) (lf 3691405347) (lf 3691405347)) (node (lf 15101206729) (lf 9150639026026098540640) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635))) (node (node (lf 972878684850667668) (lf 1026920779659116598) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11732696719620923834398) (lf 13422362676) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999920078253867210) (lf 111060070252556) (lf 999920078253867210) (lf 999920078253867210)) (lf 1148553160883421374)) (node (node (lf 123708011454617) (lf 1117015861950873696) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 8265123229802647207990) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191888) (lf 93469628776486) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522857))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 1008906378532012072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989769868) (lf 8486529206778466173004) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438291503) (lf 972878683977744396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 1116976279532273688) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 8412616112101741101100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564352151) (lf 16443064362) (lf 14564352151) (lf 14564352151)) (node (lf 8523800631) (lf 8781505953182282924068) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 981894678989979720) (lf 10403094669) (lf 10403094669)) (node (lf 17114325151) (lf 15704342580) (lf 17114325151) (lf 17114325151)) (node (lf 53332690034767) (lf 114359142055956) (lf 53332690034767) (lf 53332690034767)) (lf 3293443)) (node (node (lf 29139809902627) (lf 1116976278524985368) (lf 29139809902627) (lf 29139809902627)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (node (lf 15504007331) (lf 122057199960106) (lf 15504007331) (lf 15504007331)) (lf 3506485))) (node (node (node (lf 13758505101) (lf 3359091) (lf 13758505101) (lf 13758505101)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 125359358771296) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485263) (lf 7010501419716539875348) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84022336846697872777953286) (lf 136347495235595) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 1103496267982045206) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16712130777) (lf 855785096081817648) (lf 16712130777) (lf 16712130777))) (node (node (lf 2080595991) (lf 14630469643) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 1144039658134208564) (lf 141300197695649) (lf 141300197695649)) (node (lf 140202699612367) (lf 90170288537626) (lf 140202699612367) (lf 140202699612367)) (lf 3260687)) (node (node (lf 1026915284114751620) (lf 7379562404179991855128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 8412697187890150195264) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 15973417070) (lf 61029808136231) (lf 61029808136231)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 162730472685604) (lf 136349643374616) (lf 162730472685604) (lf 162730472685604)) (node (lf 8634004080183119200394) (lf 128656283091016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040009) (lf 130855440597066) (lf 2040009) (lf 2040009))) (node (node (lf 1695883) (lf 3539325) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 1117018059967332392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 9150612001129799385178) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 8191291202118238208026) (lf 974899) (lf 974899))) (node (node (lf 101715094462613) (lf 125353386082356) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752142506) (lf 981884780365135924) (lf 12752142506) (lf 12752142506)) (node (lf 52232909840411) (lf 134704671424600) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 7969930293024530235454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756950164884619280) (lf 17046757502) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 8043699250522946633782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 118757993938976) (lf 123710025179345) (lf 123710025179345)) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 100059182432296) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 136353133035596) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857655943338) (lf 7674584201973245181964) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10805715085) (lf 819738704125280280) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 9150639028225121796196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 7231871364596804927524) (lf 1728691) (lf 1728691))) (node (node (lf 1270031589404983306) (lf 1144014369366392843) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953575599) (lf 1144024264971190324) (lf 12953575599) (lf 12953575599)) (node (lf 999919527894007962) (lf 130851279847436) (lf 999919527894007962) (lf 999919527894007962)) (lf 17249067201)) (node (node (lf 2885984291) (lf 1117018060974129252) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 9371927874227233570870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 107763280150566) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391789))) (node (node (node (lf 352267) (lf 3539303) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1116992771199516712) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8634112166567665778764) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 7453367388276404027404) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013723795) (lf 9328558120) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8043699245025388494892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577667271) (lf 1507451) (lf 16577667271) (lf 16577667271)) (node (lf 16712130743) (lf 8191264186018032074788) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832377997) (lf 1035937874518523976) (lf 14832377997) (lf 14832377997)) (node (lf 1581121) (lf 1035947767908483124) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 87970996813846) (lf 15101321435) (lf 15101321435)) (lf 3457285)) (node (node (lf 55528357437477) (lf 7527046284777389129752) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 108863462883376) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 14630469672) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 139653010145376) (lf 16040714443) (lf 16040714443)) (node (lf 2105583) (lf 7969786154746709934100) (lf 2105583) (lf 2105583))) (node (node (lf 100615582834835) (lf 900814492534374444) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 8486484153190006341676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 1103492969715548186) (lf 66526963769369) (lf 66526963769369)) (node (lf 16711884985) (lf 999900284157935664) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375858207) (lf 15033524320) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231053472) (lf 1144042956669141044) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1843297) (lf 107762474844186) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 30239724216359) (lf 109961363914776) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211819716) (lf 8634085138372831739968) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15504007335) (lf 114361960628286) (lf 15504007335) (lf 15504007335)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p35211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d563aa800a8ea31d44005474f8e9e002a3a6c74d00153fa6069804d1fd1416e0b7905aa033015480c4f9380ce3e4a7c6c0671f191076034841c8107018c041421180aa084220fc069083d108e03484228433015410c421580aa0852109c0550425085e02a8216847b019c11e43dd80ae0f72086c053021917c636585f08e031b243805033823e40ca797c0551e5d41fe39e8714a0fb014c0c181230219416e02e905aa0f7176401550798faa1f0e43a87c2a0ef19fc38a50758afa41ce264853ca0e31984777c73b0e691fae41c87ea9d1b3bbc1698e8c902b1fbc40a4799911e1e62837c0cd022203da836c1e11e8941ae30f830ca0d301540c182ef0219419e0e1828d00aa180c109506581fe038a3bbc3d709e5023e047877710de20dc2ae5063851219f2830c4770d25417e2748300a0bb1ddc047505b819e04fa82cc0c9209b11dc0564ff59fea01c23c2c86f0f091dc6047904d0ee141061c39040a0af2004409c89110254156033827d015910860348420a0a70aac056442580d21092828c05504fe02b20bcc17900ba034c1698752a097412c212504f80ea099a826c88f103e1262825c01d0159412603b80aca08f12d4056477b8ef6023a822c7190675410e0908514a083189c204503f8ee2023a0fcc1f9040d21e644b88790d5540f60408264a0771c6419c47e990de1fa281cc78b0f393f96005808f1fca1d3a3ddc8390f751ff643f87fca06f07c40fa9035838a098a819c0d70f7120263f788089feb3fd40475031807e0974817c1c503dd1dce3b9808e9fcf023c7f3813e9ebf023c24b8f5f0ee140b680e8368a057030415750298552098a7f5c1c31fd5409e0948314844f017c11347b58f6a403e361900e8f6b1ed44445025852e0da2811c78b0f45408637f83148edf20943f7876ea03f03940b2501d910a1fd280dc03f02d1406613f8210a02f1bc480ac70d1106225c44a47b590ea1ed410e50138faa404643a87b4a01f1b3c378500d914a20be44b882ea01715542784885910e22123bcc779011d402625b85c0a00f1b1c08882c8a00b12c434950038b8a3d12450c8a311423ef2800c47901593ffe242857c8f73014c0c782eb021908a6114808f1fca1ee23e4c6c30da61f2207cc04d01f11d4e02687529ffb031c2d981ba9ff71b1c3e4c2c71f761bc23b4c7690f920a727a4c8910ed11f1e3e3829c8ecb1aac3868f4910ed1c7e3b2871e9ff31b0c3b28fbc9fef22443dc4ff58ee2223c3b348078166091c14e47758eea023a401c87f10051eb63d68839100d3fce3b487c991221f227f8c0691fdf11cc0564fed9fda023a3e6c7cd011d1e2e43f878a9fdb1e2c43f87748f9b1ddc30280f68ea7023c3ba87530f1603f23acc08f0ef20a7e14f87590f991e1e44787869fbf01347ef4feb8516015417482109fd305dc07b479b91221e6a0a0c141011e3f9e3cd8fe591221dca7f1c79f033d3f8604a82ae9fbf034c7eec08f0eea1d4c3c580f89fb71e843c0c8910f013dce0348f729fb32294431c89710c507e63d6808f0eb21de20f8c1f1002607e23e3c08f0f8e223c3b84fd780aa0a2c0e182109fab1b3c7dc871c9fa715642c74fd1802a3f3e01481ee9f9b1b547e5c71d0ecb22843b2889391261c327e4c3c709e53ce63678f389f8f1cec33387308fc71bac1818107057a0bea3b1c7630fc53f160e681cf0d813e462a98f909f7322843b28fb89f87041c17e4fc180ee116a7dfc6d10ddd3ef63678fae9f77220c3e8c8970fa11d76442875d0fea0d8a7dcc8810ddd3ede14983629f6b1b7c3648745060a1c027d9c6d70e3d3ec60cd83648fe31fc43edc8a30fb53ebe381871e8fa71f4c1b2875d0fe93eb645088a30f9d3eae1648f778e1a3ddc3e94fa985663e9e10082d890f721ec35547958db61cc23b0c7610f2920b6451882c9f4b03141574fa3836617027d0c75d0fbe0b6a7cfc32106460b0411e4f9d910e1f4a7cdc37f1f330ab415280ac9f2f009401385dc9f2b154c03b81b102cd3e4e0e8828904793e460d7807702cd3e3e3578f4e9f1b0a1411e4f8b8a9610542294f898b1e3e1e442888710813e1636b832b05b13e0e00880270779071e0e381c506493e06190832500ce0714143823c9eff0d0c1904f5d872a3d727bec06908f60e5421247e584da0a7c19b87c7111e1f923c6c73f0e291816437878c8bfb0f742fe86050d813dee04f80a500553de6386884d1eef221c44c4f75838e072436044ef8dce13bc02b847b07b93dce23e84249ee31bfc7b7c12f0a293db624280ac9ed7153c22b4f698d6a1aec2784f678dc632ea2c9c5590b253d9609585149ec7153c22d4f618d921b6c3804f5f911e207a7aec06908f6107227ac4f50d6e13ba7adc5a50b361c527aac069071e3d527acc1870b4e3d5e23b857c9eab10fc239841c9ea71c341b18895112e1fca379c6d309fe1bca09ac4e509a604d27a8c6b11e9f154c38a4f4d8a8a1c1c20186471e97148c386882d1e93228c4494f478e0e191c201862c9e8b1b0c37885e31e87220c425c89710953d0638385450c9e3cfe128870d0f8621d444d4f3d8d62153c38a4f3b8e0e151420185288973150c29244a5894a12e40564f398de21c744408f379146228279ac6c309f61bd2799c6c30da61bca798c6c30de61a7c1634f2f83960a1410c4f2d84020872377c6c30ddd) (ReplayFast.packedGroup 6 0x466e3c180eca3330b0c0154fdd809a3f723cec1771fea1e7409f51978e7a1cba8cac5d50dd21b028c9c2a7232301e41314769885a091c3b48070a2e711ec8b94fed82e23fb407d518f8c560ca4112831ea31b0c64860518b8182020a8c4cf9d0fe9461e19e82bb063d46162a9808102d546068c08380a3073cdc38d5181a15e17028bfc5c50bc545f63f78848a2f7210c45551798a2615442dd51778e8a1c528bac28706b945ce1ca83dca2e32114432513b8102099a1e2d13b08790eee1dd8015078945be36487410e2945b60618082a2d70104223838f077945a615987d9058d459e2ac91658a861642886c6452219458e2a5808122c305340b4515f820e457637584f6a2b71bac17d50098e8e40228acc2b306560b6a8abc82710c218ba8aac5551f79454e20a907aa2a320c48a7c8850de1453625885c0a2971bac08382faa29308d419251478e8e1c528a2c5cd0c75450e0d9837ca2830ca4190513f8aaa449a89ec54b082a14da89dc855102d44e62ac8526a20b441442051378992449e2a69126a26b1b3c37751338e921c52898c19b0b2d44be2648538a0a70a8c829512d8d5a1c52895c6cb0e2944a63588714a24f053429c51258cde19b4056911f097a16f2891c66f0159448680e8364a23f06c40d380aca23b2184413511b86520d9288cc2350c79445e0968164a22b1c3434c86eea22715cc3995111846a0c7a887c6610e614436030805f2201442e4428864a213405437751078e560c82882c8850ddd440e23b84bd015944062e3862ea1ff1d2c38a50fd80c602fc05650fb8a9614f2853c19d214e01b287cc421084a0e3c7b150f7808607d287acf49100141360c380c7209943ce017804d016201b443d87870ecd43c636581f4a1df174c31d50ed8ef21fac19a50eb816610c40198070a1d315440b540eb806a03aa873c57121cb132429b45bf8e2214bc2cd857d0dc61cc22dcc5bf0e2216e2871c17b05a603da83dc4c90a92157c29b4f2b821a137409d4f298bb641ea793cf2908c611b47934f299e56118479450e18bba1b0286fc5690b6d0b9e17382f1072f0e641cb86c09e07153c2294e8d9d1a3c0a1bcc3790e2943761eb8a1aa1b711d41ee50d98cda1cba86bc281018a0dc415750d5838e07d276fd07904a103ae0ee80ea9db73b7c2408edaa1a70fc41ee50d18b4e06ea867c6e30e7a15a439950cd83220432865c68d0e2943263438714a18f04cc287830ca18b19dc39750c38cc218fa860d0b506b942fe2a1877ca17b11943b850bb815612fa85cc73f0e6142de37f8514a16b0aec19250b3868202b2858c6910e2942be140819320b13db60c98f6ca15b0e0c1e550ab8cc602b2854c19f00de429e7a487a0a14b0e4c1e04f6d851e3db2851c5cd0c8142863c080eca13f10cc037509d805207d284dc2c70fa21fcc1b150998b1a067a84bc475097d42560b0908aa12718640f8509180520efa811d02301f1423e0e381ee9fc71fec7f1508d81f240e40a1489f913e1dfa3c2c7850ea9422e3458714a113057c38a50878b6a1c52842c483071a0f72841c6e30e5d4206017806ca0df1cb4147835c8f3317bc1e0416f81a605bc3b38799027d41a616c87630d554106061844d010540fe1c683c09ff31dac7fac78b01f13f563868fb38ff20d921c9c39307221b027b0c28f0e4a0d7279cc7391ec1228e39e86e30ad21cba44fc78701f122763ed87ce91371514414489990ee210c2c74897818e12fa44ac437103a21da3d6c6fd0e290bfe375830085ef0bdc35c82fe879b1eb41e6489181a603f2447c05b1fe907e602781f88e3f1c0c38f45fd80ae17f2277c4ef09e1221e030904082f309dc0bc487f8e063fe243ec7031e7121ee0b8906e90eb010c0f748738e063f52438c7031f6518c638286308c5b1c14316462f8e0a18ba315c7050c5518a638286288a571c1c29545278e0e149a291c7070a45179636285e48bcf1b142f3413f80ba04fa038c05b00e1050e02e8142879b01441e6406d80b601b2203c061080d0f2e02883ca879f01441e74209809e0822103c04f040d03f602680fc81f7013407d40f7809a03da202c061080901be02d806e85971b1c16542c98d8e0b22166c6c705990b1e36382c68457017c115440980c21022378c6c30de11c6e381871a8a531c1c29445258e0e149225cc70709711bd636186f48e3b1c0c38e47218e061c822f4c6c50bd1178636285e08bc71b142f14867824641a242cc88710f521364438858901b221c40647df910e1f7a3d9c8870f651e4e4438792908b221c4264829912e20a240cc89710311efe44b87be8ea321fc3a847a990fe1ea23c1c87f0f051fee447903e8e9b223c3a647f98ff61fe23ecc7fb0fb11f163fd87c48f6f1fec3db47978ff61e5a05ec8450179210e4228842906b211441a481d908a2072408c845102100ee43a803a90c321d4433485b90ea216a40dc8751035203e43a880e909f21d4427475f91461d7a42ac8a310c11fbe4518854898f1fbc263486f8fde21ca41dc7ef107520963f788248fff1fbc3ff4839907221c23adc86f0eb520de43788368f4b21bc3d2474f91221d3a386c89f0e1921de44e870c90532254386482791361c323bec8990e191aae43e86aa8ebf21dc35544c79052131a3adc827098d02f63be80bc80771d7c01d400b8eb6002a3abc7570015)) (q (ReplayFast.packedGroup 6 0x248e2a1871e921f243c30992c2921f185c37f80551b75234e87a806e8c2f248c46986170142024c71392bb121e06ec6cf861f12b5243e4728fb500aa371c0298d71001a006c4dd81f51b66086c6f2836b1c020b4c48781e1126d248e30b88bd07be015c00e800d1c2a0f848348e0a91a7185c8d792bb060e239402a800d0036371c30c81f51b66184c491461791ca234c3a292051f6a185c96548d391a64a4430f92c6a5231b7c05180a100aa014c183870105ee0bf439c83172319234e30f88d2a1370acc84d48d391a622f402b801d001a186494883e507ce0f04702529192560804309895ea0d318641e048d38c3e22f44a8805700aa0f946e048bd80aa4a5c95e88d3117a0c1c47292910c324b346e286dd11c21ce430984c10d021e541948573125a262448a898312ea1b642e286c705661c1c83452cd8dba4b0602b805309e54a469608613131126ee307861d2521248e49181e1126e08044dd4923921e080449152c5a44a0b1a95cc0571c5217dc70a48bd917a2322470c0a50142015c02992b90af922f630c88bd0142024c0dd9297001a006c0fa92cd258a36cc7108d9f11c2086c3478de4a5a70ca418052d19a8e044c6b052c58c3e4b12967cd650226352a966c00d00324b3407992c8a59b01546e348bda57a4a5c02a8309117a371c965c019001a03cc46492c980aa014c6b180550226352245ed2bd060a0c2445e8617a586185c963c8c9258b25ec27e8950a58723944c492c1840224b295fc05700a635b46b08d751aca17dc10d88f2917b4af446992971c42014c6b8830506121d1405280a100ae006400686dd09e61324079857d1ab2184c45e81111b3e0db4340879491a74a5c8d748bd917a234c45f52bda52e46bc95dc0a50142015c02991ed0e7215f436e92b9899213ca95bc74523d94ad66f981151acd4ace6c98d4d00a64ac60888d66a55f35bc0888d56a55b006400680f2a557014c6b982d31c052386476819b11c1460e8c1883ca553150438a52a7865621c4952c36325471fe445652a18a9a05340b2495b92b6230c0cd8940a53f03347ee52978dfe4a5a469c20111a54a7638a890b8aa60ef247ec34306fd237646e88fd03ba0784485529b8a9a1c5294cc05500a60d4c15d8300a52f142c6f886c9252b029404984bf2527154c8455291925608044af528f801a006c0fa528d80aa014c1a482f6a51714c420e422b9fee189c11541f984d607e2944c6bb0d7e074a943c2bb0641081e13c8206a50b3dec1ee528389060f7286cc73b21b14a06396867ca4ff111c93ec38f083949ee3728730a4f309bc0598774a4ef3d3c041504582fe09ec822489182ee224293ac4cb073a1b02939c5351eb908261388208a4e3152c20690e6a11b05dc0698111211949be0cd91210de949b628285b7235e1292935c47f0c660e7420f52698966499e88f9258a4cb209c4308628923f218441948f1a1f23daa46ec8dd11e2077448f48dd83ce077c46e52639106212c2f052618cce1b84397525f8c9e10da92ec6eb0d81495e3259256a4b7171c2f052598aa216f2907c6e50692483a92bc3a50bc1495620a8458a4a7171432585e1086e207442852518dd613b2927c711081e115a926c5430ab2148a925c08104c5492632681df052e095a923c32b06c9491642987b70439490e3be8ee99f3a0b1a745ce8b1dd20b4c77b4fc78dc23f1a920c42d1e1548fe0ef85e8a47b01a4032923b8a9a14ea91cc3871fc948de8d18590a46b141c8f6521d8a9e4872919c1b70701007e031801f001e01940798168a463154c22b522f8ca21c72916c2c90fb22234377522b80c6003c033802103ea0992914c06300ce098a913c5e3244b213c3ea522385660b2290cc06300ca4862910c0e502d1487e36986f0a43b01a403184b108ad486e2e385e2a43315440d98166a42f100c317521580c6007c007806501e6058a909c1ab06214846031806704c9483e39f8732a41b1554292520b8a1e48263a091eca40f018c007806700421e348788264a40b0c248f65203904e213c2f0520190c218aa8ffc26523fb003c01081f4a23b447431551f5a3ea1bc2814c06300ce40a229fc4c90ae614fa8fdc06900ce430a8fbc6d323ed3e867d088a6a3f347d416d51e58fb247928fbc2db0dde47d63b1888ca3e715a42dd51f180d2019483951ef80c601942a881ad02cd47b636e8700a3d70aa41c051e98cc21a4a8f3c6dd0a1e1d1438051e5911a1bc28f1c2850396084a8f0c27f23b1477e0208082a3bb2a0c53983a514d53f3638186490ca63f328edc6c103a20c928ecc1c3042510262338387079e415c204474d809e06f43a650d3871a434a8ebc0c506ea0aba8eac46b070e474e2fb83cea3a3018423487faa39f09dc0bf8774a39b02cc05b8d28a397030412d8082a3931b5438e51c7818a47160c280aca38703148e0c187015946fe13e863b047946f61b287f30fea1f444428f309143228444051bb9e861bc28d7c053235d46e62e385e6a36f467c0568065064946ce8d98312a36b405479951b38dba06140dd85070e8646c61858700a35f015c27a42df89061cba16bc2d70d3e0b7a8d6c26b04de39f28d5c04301e546a604b81ba827f05dc069813ea34f0a04157519ba3361daa8d2cf4900dd468e4218876a34300dc076519f80ce0a1c056479d81a61e728cec28b0421) (ReplayFast.packedGroup 6 0x3dc42da912aa5af016c0308d27088e355295cc3df003a00341e04cdf8ef6209424d4cdb935a1692392c05700a61aec35a84f6871700242d289ad071500261ef85992572422c00446fb8b664a52004cdf104124b5c1ef800d2572169400c8d4d25b2364c05c8589001214240794009a5b2364c0298d6702fa007400683bd084e22f423685990e2a014c6b38cdf19b601546dd84f900961bec28a89b7021e002449d8df710e637a439289b8a5b304ac95652d780ae37b295cc3df003a003448552998d7213da79ac3e31bd516961048555235d0e263788fbb059108261c4820907be015c2d28f351c2a384c1f38e050e8e015c7158ce50e293cd61ef8f3519d638841f08e0b251f38ac8a34f3587be0f941f18e090e8e3cd27efc8a1201d3cd67158ce90e2938ae00e800d0a9e0ef2468c0571bda37cc1f28df08b4b08241c491af07be16942cd88d10e2a015c6758ce507c6338a0fcc21b03f1356e8f292228b33007400686cb07810e261c48599135a37d22ccc389041216642d092ad025a337438a4d53829a4a1a4b3c967074a260a6a8c6e5253126c609680f2935b04b495648d1803a003489583c0841308244bd480591061f4491147ab803a00341de438987120e2e02b8d528713356c1c486170a0e35641f283e31aae0e2c6a843898412356c1c488051172043c02a8d4900a635046658d4d07be012c00e800d05a21eac6ab89bb08c20f946ac8f710782134c26d8d450bd61b040b880b912763f7c6a783191a85201602988050a1204ca3d5c10f00aa352402b80530d02001c6ae8d450bee04bc4d786e70c161aec279438987120f941f18d571aa20e2c4688501136d0e2e66583df003a00342d2929c8713332c6ac83890b32168438a43898f563562168c0551a9209e41358d5d0d06352a004c5f704f21dd440183cf00120e2c1c4875305aa0b444c4c6ef0ebe2202402c5a30b4e35641f28d568f270e842e185eb0ba626b44d886450bc108262bf8e1d0c2e26241048d4d1ab21eac0978d45021e355c003c0531a8205c402a8d4900ae354c025868f0d02352c6ae91ad016e11bc2fb8793079e001c0048fdc8f27201440186050eea001407c4209931215fc30b83df00ae1e4c6f682091c2926262bf8e2a8f27185c45a879291631f54808821e8f274ab470e879300aa22c46f88dbb1b521a046fb85f71312183494748b1825a1e4c6d98e1d1c4201546e3800d00361a040fa92b90c1a2622420c5c70c8a178a3c9ce1d0c2e22c445a8595108222143c9811b1e6a4b5c6f9812b1b254b5e09681291b3d3cd679a88d6a5971aec35a84f291630f7c96586170d021a3c96b820900aa014c6dd8d671bee37640de817108de17dc10d80b7116207e296bd2cb0d1e185c45a80551b8e379496ac21b11c94b36408888aa597387430b92cb116a3882965ce1d1be20f7c30b8208a587432c6f1444b889612fa95fd13304554af63e882cc84570284049822aa577110484552ab814a024c846cf4f097d112e345844b0e2938ae30b88b48f33007400687989c3b015c0a0848d1bd938662f7928e9bcf17bc12f81f29baf1b3c38d4dc9882a18ea6c4c73b0e2924ee16982771fd9123630b848d116b13ec4cc448d891e050402b8e17116a12342498e151276043c096812f1aa6366402b80531ada05c406680551b8202940508fdd04f209c413b8e191ba237ec396857d0a2e0c6c8468d80916b015c67280a50142018402e88b51c22360429a857d1aff1cec7a7493b8282015c30b8e150f570f7c28a44058102116a104c12d0a290506249848d080a1d2433f873b041205340a0422b825e06ea0a0c3df092612341f283e1080a1c443a4873b0cfe1a3410485170c2e0294050805500a644bc83a87ab045636fc6b58e0f1afe09e40a047ab8142028c02a80531ae2371c4708d850dd605e41ae8e008283012c02e80d302ee0502115c05500a6007400683c10a2a45ac30685ef021e26241158d631af2372c6dc805d02ee09bc7ef422ba57e17dc6f38d3f1b1209ac02d92c284130294050805500a6012c00e857d1b9235cc71582790bee08246c3805d02ee1dec404886f0cb2188c21291d51c39082605280a10afa01546e48e2b0bee015c0298209255608ac27b86eb0dce24ea115c05700aa014c35b86bb0d7e182c180893a8413028402a8dc91c5617dc13c80a50146015c029801d06360d746eb82cf0dd6070410484f70f561aec115863d084a3872202c3e1091a123c2498617257a37ac70683e100a635ac1f28e0b07be14547b8810f025a136c6cb89bb02e2033407c87890f1e1e2c40988390f464aec28b908d1afe14d4703838708094aee0298d6b02e201546df80a5014215f438b9299033a4aec1af8df920de383c13c85f70cb94b0e0bb8fdea57b0f7c00e800d07821b2c94e52bb80960b4c13b88b31fd94a5e44192918fa20b1a91fc2d30f9948160f3864d0bd1466e0508093021e06ec9595069a33601ba45ec05b00c222d469884471bdd1bde13c826b1bee1a0c6ec4617917a185c37f86f700ae37b41ef801d001a0f848348deaa1eb03cc95946f78c2e43d430b850b01421bdc049810f0376185c37f895b1b2543d628786170a16230a487c64d247d1bde3a286170d920294050805700aa014c37f86f7121e4a3417e86bf09ee4a6c2be49bb80ae24de6a983e11aa1))) (q (q (ReplayFast.packedGroup 6 0x5de0bb824302ee001c08980e500a623240d681328487015c02984f50aaa22d20bbc00701ca014c12181770efd0dde1358203816e3f720bbc3df01120ddc71083e11c1605dc715820282ef02241bb88af000e03341218e2108c21bec2498fdd0142001c0a080cd048602241bb8e2108c21e4c70086f701461234167835d19d605f40bb8e271b0a1c9c0aa8714891b050404483771c42001c066824308c21bdc24987930df622bc0cb8ceb00aa371c02587cd02fa05dc24686171b0a252c4db8155219624744768de5043646f2457c0551b8e09ac13c8de50d0638a2249cceb09251e4e37d8ceb00aa371c025827705a605ec3e684938926124405d896d1376379237dc05b00ba34ec0a98d848def01546e3804b06ea0db46f28e0104d602ec169817b0f9a22bc18188b286ef0f7c05280931a6a12fc2a98ceb2115090e67581410112001c1ef80a10126043c0888d9f0486382c1f08e2106ee34d40dd437786ee06cc9554243800e04446cf810f19d605041ef80a101260074006824303760ddc94e444b8d7e0c02121c3df1c56001c0888d9f040733ac12187148283001c0a082030896044c6f9444b80a6359a101c20319ba001c0728141256602241ef8deb07c21bec6f842038282001c66e80e525660f7c101919b1c56421a101c3df003a00341de855319ba44ca0a0c089000e0f7c029800d0036359c06682031be20f842308deb028205f43c98dd9089600bc01a8d311bce36a2225c8d1117a0f7c00380531ace03341018df1011211841f08deb028205f4225878900aa36ec02587991b5206f43a783871bde111c69880b50dee3f72468c3df040637c404483e10f5637aa076c03501d922f604482031be20f846f583df117a109c3d5479380a6359c02a8dbb003a003413580bb1fba22f416ac427077905066fd8089040637c41f08deb11a213e402a8dbb00ae014c6fa85a30282185c4db82d5126a0bdc1948fdf13721cb43958df705fa17dc35e860b135d0b5630b89b71bea014c6b380551b76015c16982d51bd23f7c37789b911061cb4395884b1bee17dc4d787930c15112e6fd8089040637c41f08deb11a213e400380531ace033402a8dbb00ae438c6f48dd11bea168c0a08617136e3f7c4dc872d0e5637dc2fb89af0c161af43c982fd109e24d444482d50ddd080e22582030f2220240448deb070601546dd86811bee11bc8e942038112112c79a8df307be029404990690b66080c25f5069800e014c6b380cd1b2605c407c420399ba4a4a07bc02f00b603340b8806f01621dac3b3878b0ea21fec10180f69feb05c47fc806e9b330294049844d251e12fa228c01d001a11441de444b9bf60f7c2cc80a5012636642d9844a9b330f7c6cc4e1d82e2384606680f89bf7001c0728053026223226e8c17d01f10d9e1b3901d0de9366669a92949b0316b48434d358b4e46ba4ddc55321950ce62bf8338935b152c22b489f8f16033443d81fd0ea11e0e227908a845703347fa40fd8aa2451a044c057000e33946f680891c2a03f46cc822b0f060b4470947838afe015c0298d6d02e2033408880f90f161e8c05c819e8457015c0298d6d000e37b407e8d9902e2033408880f90f161e8c1ef822b1c2602e40cf83398b123872115c0a5012612fc02b8ce52525070602f81c10e9d05e6017806f816201ba07ec057011238540298d6d019a33941ef80a501261e0c115837701fa423470940fd84560d7c02b80531ada0db46fd817b00aa37041ba8ddf04d60b4c07e878f0fd60ce438b80bb113e1d4c0bc805b1b02054c69a489f80ae339405280a108c6117c70b8e110afa14b495c47878e2e0d723c1c0570112385409786ff03660c52121c5a9235d050e072816a8113015c0298d6d022613e407280891a6a050c6c081530efd050e4d6805700a635b408980cd02ee03e43c487810f36022469a84f901ca02940768143006e381493f8e110a3e385c121877f82662322121c05719ca0294050815f0e2a16a439d857c8113015c0298d6d019a02246c08177113e1692044c02f00ae014c6b680cd00aa370405180ed0efe1e0c3c3876b21c603e46fd808902e20c6c0368d991ba208fc12191d71bbd26b627c805700a613d42aa855f116b185c45a897a8b4b00bc0764209805e00260589068800f16944d689bb00120f7c37f8f71257e3514003810f0a2900264dd80090412015c02a8053009633746a68ded1b76359c6f5846d02fa0e0c340868f1bee37642fb83cf10124b6484a8d309377002402b89bb19b737b46f583e11be126ee0048cdb13754b7e02b8d971b3a0f846cc52dd87c2371296dcddd07c2378a96cc05b04d602cc3bd49ad8012169402b89ad19ba37b46f583e105a237c24d6c55113594b5e0298d6b13630f846b749ad801216944d887150b6226b44ddc9bb1aad26c600c800d1362332a95fc12d216d4ae68a392bea4f31b8c46c4d5d848e01c26aac8890de91a2e26086c085a31a2c2d5871480130f7c00e800d077a00242d28019001a26c416845b580a605d40be8d5e871701546e280b91b190b461688209071611b40298d571a824b5c21f844d02fa355469380551a92012c340868f1aba352c8ea880324f10b46104838b08da00242d283df25720b442bf85891ee23512168d2d705a2014c6a0817d084e0f7c0258cdf016a02e46938d4508a2) (ReplayFast.packedGroup 6 0xdb48d9477f86ea0dda393c48503261cb42be46f78dc613242b984ec8baf30d43278aec8b6b359c08a8d928b630c9412c8f808b57236443988d683e707140f945a38bae00aa0a1c6cf028516663a486928927180494144518ace447a224c1cb1f1910e623e85350af90e2e2ec84130c750dde06280fd03750ce600a80f285ab063c1ae42d1846a0982121c1ab0e7e0df2103c6b50d5e1aec7e2827f042507e632585e083431b442e292630de105062a3843881170acc3b240898c963d12037c5c50de2220c42588790e121782004c5f7040d001e0448009000e014c6b883e51ade090c8d78053199a3d6a003c053001205041ef806f000e3dc46af400780de002404483df014a024c00e800d000e12fc1de92d6800f001c045819701ca05de2a9816a8117002402980551ac63334037814101120f7c04592d71ade114423083390dfe432c4db8d6504d605dc02980551ac60f7c00e800d077e17bc6b0821b11d905de2138715117202e40cb804b0e76337c4dc85b502e63f7a045c053199a0f7c05280930ded01be037805300123334168406f8012014c04492d700de38646b0406f80a600241ef808925ae166471590cb1aca015496a8d62801300240bb800702820684088806f011616cc2d885ab19a21c52045c007028205dc004808b03420444037805700a64b7c2d188b5011605dc003814100120684088806f1b024b7a0e0c3e11c45068600488c882873ee438d40f7837a07e2045c3df001205dc0a090b707be1664947406f87be42da004c3df003a0034037890b000e02240bb8141011601bc00480f700d612241ef801d001a115c1de40f78112001c0a0817700de022c0048489025e015407b838b1b1a0ce402a812f1b1a05c4087872681ef05dc2848089000e05040bb806f01160024230812f021e13e4066804b0a1e03dc0b880b9067203e445c89b70f1624ec7ee87a304d606843ae86f481ef0f7c00e800d077a109c2308599019a0294051804b1b3634a4030838708a21e648658d8b1b2200d40de80bb04d6002c7ee8809102a05f40bd91d5079e101c6d08d951b4617cc3119280801304bc08783df003a003407b80091b3a0b540a1400981ee0f7c097810f0f56109c3478008805f468c2cb4009805e033402a81c1001236320e0c02f00d6050c6c88d9b239a469440091d511a1050e01780cd1fe903de097810f019a0f7c02a80f7092634dc6948d2b00c2119c34783771a5d03de1ef8599025e367469c84512586386c233806100aa371408788f2811701bc1ef801d001a0ef40378447088a05dc0a0812f0286001a037c177028204bc0878007019a02241ef80a5012611243bf88b7038224740b8808b097e109c221806f1a663fe40bc406f87be029404984bf0886109c0b880cd070600dc07b846f0f0e3d2403786811a7d03de0528093097e110c0b8805501ee34ac697826b016e4a7a07bc0a5012612fc213817100aa012c05880f7253e36e413788ae916b1ac435684f68117043c09788b7123a03342bf859f126a0e0c01b808b12ce1b2c168408b82e2109c22188b5011611b48548d3c916b015402588b51b7203dc69748b582e2033402a80b7215234ac45a8d3c926b05c402a8dbf1bba383413580b708da3f7248ec3df19a2029404982d1257612fa468c6811b4522be3408dca838302240bb877f116e11240a0812f021e001c0668055009622bc4688467070e07046df8d971bba37e41358171016e48fa0e0c0cd00aa012c01b891d1b1a36446ca826b02f6438c16987cd0f1247343a781c1037a363c8188d8a923b00dc0668055009605c448e8ddb1b72438c16982770f121f343a781c1016206f46e68d2f2062369a48ec0cd00aa23cc6de826d040523ce066837691a301540258d9b1b8637846fe8171016e09ac16987cd08de1a0470f48af811205dc0a0812f021e001c0668055009622bc6cd8dc31c0e05c41c180370f0e1e6c0e08dd3063604fc6c1437782e20dda101c171040522ee0f785f0915f02240a081770efe22dc224812f021e001c1ef80a5012622bc45d84bf117b154c22c48bb8b5616c438a86cb19c611644b348af88ce033402a88af0b3e0b446768cd119aa336445ac17d06ed22be1ef80a5012612fc22788b502e222ec45780b719b24a4a45dc055211633541358cd8916b334494948af88ce3f723bfc177028204bc96f810f000e1dfc45748b38e761cba457ce09006e05c444fc0cd0f2742843c3c78901f11dfe044844925b605dc0a0812f25be02dc0b8810f000e0ce4393c19f02e2033481146fb8162429a224c089000e05040bb868f0d061e4c23786fb0bee04bc96f8171021e033400684491c12338c05c833921961c9c02f805b1172373c699854f23951c9e13c80a30142012c3e6877b059e0b4c4378df90cba0dac3c34449811205040bb868f0d061e4c37d86ff025e4b7c14983e119d2432c3bf860d08921c9c4724449801a017c02d80611baa34e470d844923951c9e0038089021e012c39389bf074a154c4b847939c4a0f84707477f8112001c0a081770d1e1bec37f812f25be05c4149810f019a012c23785f704f222ec47989c50e4e382405c8fdc8e4f09e42fb846f019a0e0c01b889f10d6197480788892022088c0de87550c0a37448718fde8df7015496e8dbe8def1e0c25f44938b323662246d0a10f11)) (q (ReplayFast.packedGroup 6 0x13da987c88310c618a43289082a61b191c3228be09b33191c3228b44927713e49288d9909da0d7449d530b8c8e191462753098c8e191462d41f983f23d0c89a53078dd213b427b81070c2a1452982c65323214c0e239847f0d254c060f0917ea5ff123c6c052fd8d723dfa97dc473083d4be61a986e50e654bde3639108a34b191c8d2519585764652525c39508f6107a524ca49149e292c32991c89f673ecc45652f592761cca94cc6451051366694c8d98a5e72ea41958c74a5e304f429352ef969e2d4c5958b1d16a22d645ab8b5b0ab21914976c32b10fd4bae0c0818506454ba615d8351063d4a660c5818f25320c926ccc31f06461ae46cc52e78e0a171c32292e59ef2178a971c2b3252d4aae3228da6a4cb01fc13151918e0a171c32292649b9b414c8c880ac8b2744dc2c9823124a9164e89b8593080237344c992ab13094b8615991f6a5bf1094251845aa5bb02a41ae5105a20a164296dc6e30d814b66432884524b54b5e36186c516e94b5639c8d08a587001c4b252bf800e258a4a0c0071281386e1958e1aa577001c4b052b9845a454486c8733084a0c5c1ab839b073a0e3c36091b70e2601e425a845a8673009c19c52618d9602042a98dd3a4c21c543468dd2a53f0acc165529d8102154c8c2816701ca04f416486a90a5149a61da8404a38f12bc0565151803a49a2843c19706c9263e14983688b2744dc6e68231045a02042a98f7d044a100492a91c70d0a164c21f908722a24a7c36792ab17d6260c4c78c7693071b3c0408553080215644c186ef1106222c41788431a66164409e819702cd260e4c1806909f613fc60d8a19095a23b494e8404a5571b1c1128db8a53f1b1c2008db9190d45462a9916f0d8e10046dc8c84a203191488050bd820e23b2843c23124aa1b1c11284011b7231b221fc685055210fc7f6801d0849164e89b822d0d0a154c04091c7046249548b78dcd044a10046388c91191e264421f86cf0d8e154c21390870b2631ec4c7c4b120461d1c0cb85b70d2613e43ebc293205a1bba2c9c6cf131e15648a88d33249a04f4354816902ce03940cb82c90f9e1f5c3e88f3710861fcc2c8859306d213ec05d90bca53b0e3c1db91eaa17b3ebc38d827b065e42f294ac3151a194a4e35482c6a5031b5c195871ca4ff068c05646858102154c034847f084a00741c78405096a1a140568715028a1acc0b381850641471e7fc90e5213e0c6c21291c702d2059c013801524df06a40794dcd8462373492ac5530d961c5404091330e8e49841d9925524d3029421252618d9602042a990a6936f0d4c4db52558aa601a41d983b9084a00ac04c80a9029205a40b380ef03753fd606381669b9b08942008dcc887f02042a98069055237f47f6843f096a3fd40a280aca4a7414c349523f8e7e1cba7ddc6e70c1526de37287368d2f3eec8074695936e1a5434b862f246b247c29449b79126378441689b69c33386445351f3820e13d28f5c1010055479e94b86f4a3ab1c0c6fc51d38d7213b28e7c6cf229f453c43251cd91061bd28e3c425003a467a77fcf9d05993bee3298df69d5f3bec75785891dfd46e605a888ea3670e6c01386c90dba13dc93a82bb021946962e58de0a3474af444151518d9e45428bcc6e321b145de01582c322af133436051398db64362885c4f909e90bce1ae82f322b9439686c873b2259438e08490b9899a038a85bc5591fbd42868508cb6a14f422c22d50a18ab2329a84fc3571ff11dc605d8770a12b13e4276508d8c8a171c836508797de36e45f5483d905a20f2837c01503e941a625890f8a0471d1c2de4ff98e7644b43994ff5a266116c35984b521660c827f6c4a308fe16627dcc28724d2467a37bc3d70ded3e4e15382669f1b1b248bb4f878086099a7adcf870de9228645086ee9e6b172c32986309e5707142f84e8587f60f02715c04708b5387e1db845a900b20147994e1ba2423cca70cc885201d383e3618b589c0f06040564dfd855216626fdc3b908b537e64148883201d379e0268fec9bc31c148ab4913800e244a6edd10b1f7d37563678f449ba717bc1334dd1800e25426e6cb5316ae372e3628db89a131b6c3994d079a0e16142c68d089b731c143228db89b8739cc74285891d0d36e62e391569b4f1c0c6cdc6cf2211349680a86f49a0f341c2c48d249b33062427b4d97861a347a6cac4ff24dd363e0c88f2a9b030e949294d6f809e473a2dfc18d0b7d169606785a49abb00c46ae4d3f8a96495269ec1ad22f134ee05a909e9a730a048e34d358e7a47ca699c543227109ce1398226910f119c443487d8d8621f22c9c5430b2522be2a690e4839b07344574439831a10e2202c553080934be3a491ea9a5719148dc4d29865621c2479c19320dd21ee026887a8de71b0c37945ff8e7e23ca103c5ff040d27163a19234937f1cec93049bb8612479a4dcc6351f251e5639c879492db25b40418013002a08f4055841e936f1a9429449af829a25c629c86bf064925b604b8099047a00a420f4967890a0a24056494b8e06209a49dc6b9063d24d60f38254923b06cc92c490b85760be2479c34924f523b628684f491b3077c326917e84ff09fc10b48d783be193410f917f10961ec2468c025002207d245cc6e3217122be1728214902b070c10a4801872e436a3d5d10b0ddd1e6635f82fc8f0f) (q (ReplayFast.packedGroup 6 0x260e32293730e8e100421089830d9e4114834930f0a82408c2db819709f21bbc44687f9205a0da2834cc6f1876151499a50458d9e19148a7932493071914363870518ea31042a2877d261e22142c9d3371919090689b865d26e61d1c0fc87050802321c6428beb0d9e164c4c1854f204616dc0cb84f904821bbc578888d0ff202041b49069205b0a4c981498398da1b1c61c85451bf1164e89b93730e8e1c2c323864918722bc42a785928cbb07e489b89830cba2fcc5f88be90d9e44dc5f385430c8a1b1c38290168cbb191436387051efa100432e8c73192631f42ac8543262e21dc4498c8b106a3cdc9268d2909824c1c5d9432785760c9a32ec5c70c8a3df4200902d26ea197463f86cf10d33d140f08a808cbb171c32286c70e0a150c6f0919104ea37e43638877106a20a43f9877d1f3a17cc80b869d10d2148c2ab865c90d321b43f488690f361a7434f86d30a4614a4164904526f7416c1b253758b8e191463a86cf23773d140f08a7ea32b19148dd925aa05b19143638705205a46546468c790d9e15642a192f710fe13fc27d832b1436307485e8baea05b19146358c7518de376c32993170b0246424c1d13703f240b43828f7d18da321c6428beb18ee15642a1937519024e043248af1130600a421284a326f54e0636786c725ee1c7c27f84fb0656286460d90bd17594dee205913718da150c7be8983080a004c30a83c0a6eb44dc6368401262e4e0c32488a5115a2bc43e8882f0ff24a769bd929d26cf0a4c99f502d880240b2977c6e7273140b6816864525de31cc6498c7d0ab2150c98b92f5a61e322a977c64525de46cc97a930f8d8e19143828827109e1854973925b03c2477297ac5450a8630da8d9cc3518d646cc63a52ef8c8a1b1c8439195191a30ec63c91b38a8e4cd28cac6450e0a1b44378888310c620a4992854318fd421e61a8c6b18ea31bc2a39304a05b31b46438c8518ee30e42a1938083f32d6459592ef0e8e07e4816874725f22c744df8b550b9644dc9b98b4f0802191499b8883111a218c3fc86290ca23bbc19491951682153c8439022a32b19143828545267107e6977874703f240b68d98b5283f32d645ad913725de4dcc3a381f90a9e408c2db819709f240b487c80811f7140b65959303052640b489a4ddb8c8a376c99241f98b8e2d6c89b92ef26e62d647078b4f1efa10042108423168202a4013839b0a8a4c145aa81f90dce4d9a0fcc747232a1c4c30a85b7166e13e41d281f8a5df2d6489b840125de1cec4df8b55261e4bd45a9530f8b9619149879336a5df44dc5a78b510a8610045ad855925de4e7492a8aaf0c924dd29cec4011682191c9bac60d262e2d52977cb51226e2d3c5ad855916b21b3c2a18e0f0e0a10045a986450e3e36e497788770652089415d883525e20c9a98bd3251fb24e0a97ad3711b9a45e295cc64d105146ce365938ea1cb1cec89b834326ea1cd46e6847f084128be0f381e1145d427e1cd91b29ff337349ba931722a21094014838f273a19bc11e873b1e9e154c97a86b3213e46dc25a8fc09b9b1cec89b915100d2154c38a90e51ff2427c3568355257237329bac73b06861cd497a847f0cde4dd42124fc18aa63f029cec73b0e5e1ab47a753178e764c5a8bcd17908414e6e7bc925aa733084430551b3a366143c2764f2b8ba23caa9cbc7d926f94e563259334a7274dcc48e53918d9603f29c7c5510e294dce23993729f734544034842521f2005405f927702a61acc1928321034e3ee29c6c8450fe94e2e2e381e10bc53a162a885b68b27164c2db840501020e3c13280471d094e262a99132a39f473c99253878c9221da9c2c13d044a0c929c1c6530daa1c6a9c0c6472669495689b92550b2602040f5826493130acc4c4537f83be3d129bec69f058d10fe925822d087d4dee2c9924aa6f3191c9a65377895a101249dc22512754dd6014823ca6e712c42105371a62a4c5c212536f827a0c8a9b6c1e725cd4cf62a7933ca0072bd45ab8c8319122ec464781e70db2400a9b5caf326722afa9b4c1dd15054d9e27b84ed0a1204329b2c2bb230e0cf436f830508920be29b1c1e114794d861a8919ea6bf1b7c18282f8a6bb0774543535b97662afc5d68baf0c92171c0f39356a237065c88d53598b8a4d5e3688f44a6ab0acc36c875ea6a70a5c7574fb786523eda316c7f90c5219444c786928483192436786ef1106223443187f906d20a4c34986510c5218b4353824123cd4d460f08a32a69f077c5214f3196b6324457c8c871926079c4208853109e1f644448f30a69b1c0c36792f6a697066c017534984920d8a9a3c1e725c74b8c799529783ce0acc94b86eea2530534894526f80ee059c9378168a68b13249a1c6eb020e13c29a0c4b10b794cfe0cb8368a67b12c42db4b698ca62da299dc6db0e5d4ce636c86c5202d179e96285e6a66f1b4437853358d8e4752999c4890ca21a4a998cc39265a2e72997c6c3202d4cb60f3932b85660b1a4d7c54d135d4ca62609250a64f209c4309324a633191498c53158052005498a53178156026498b53258b96194c31453238c92191c556532181920aba894d1290a714c7e17e835ca2d345a4386531d85760cf4190531ba63619343258ae6a6372c343278c58a63319243238ae2a62f0abc9815315873a0e3c45d53138be2186c1de531180a6) (ReplayFast.packedGroup 6 0x1d1c9b990230b6e3ee40cb84f908fe1f5a291c6cf0d8e405a21fc1f7191e07e489b8c711b9a154c21f8c9117de1b3c291854318f602043a39373204616dc87c819709f202ac34287d78fae1a4a291c1f703f2373464886cf0de222343fc8883105e1f440fb8b57226e07e421f8bef18e2100494e41f9a26e108c291931503ee30f42918af50c9e2d5c89b8c710a8a108c1ce839b0e0e320c0f381f9191e340c5d88ebf8d8e45a20fcc1f70a462bd45ab8c3d0c9e44dc63885450e0e07e2291d13703ee31c461e854508460e3c1ce839b084211fc239870716ae100475f8c830c3218342f88c8f1912075436886f111061f44417932b058e2ec435489b70a4632449c8855918f53afe6fe8bef0d8e192c0fc8c8f0e8244e4681869319222ec414987ab86563d4a0fcc6c70efa221499b8c89137e403c64841f783ee07e4152c6c90e823d3a0fbc1f9226e1004210842308e611fc89c8029002a184c30c87ab0c3e37f40fb82a50842108c1cd838f08fe0e743098d03015600a410c84730c3e37f411e86c70c32348489c87410e0a100475f9045212a172c36a9325262e3fe44328329063e0ac448e8ee2a12b31bc2a28c3a9dc7216428c8ee29d7f321c6208af9176a308c6468a8b074a079c1008ebea08b1b1c3828f2b264e4112843cc7715de236454050458d8e32049b68af29ff3194c9928fd923913cae3638c8726da2be23d5d137084207e4211839b073a1eaa771d08718d9366663a854518811eae681861322721d0436484010e2a4c0c2a082930c3e0a942a886c71a421c143d58d990efa3d4c7ce832b2656321c0f08a8a9b332f6c5f68beb17a64bfc5f44d218c8e191461c4d038d920aec36f86c0854b2d6c5a98b411b322d5459b9325074a4b620fcd13703f21d2415286cb1e9e19724c1cf9d2655226e795823c8ebb2d3c5ad8aaf16a22d54324875c8cbb1084211847308fe37f498a42a583f21d2489b865d11361b1c21f9393054a31cc6428af718fa24ee2a1936c854b44dc3a4843f22a201a4152847f084a00a41c78983127612d42208d030d6644ca4c1c33f05120c7c3598f4e927708f48c3893b0a8244cc7e086b31a0524ee363870522f10a9689b8749087e4e4c872870522a23df40348401054a11cc25a8441084a44cc014839d0d661ab4681833f063e0c841128449027a182c4c1893b0c921a542a18c7f18ee411463c4d03815a08f41a0831e854b44dc3a4843f272643947be84010b320a4c15281f11dc61c2c2a091331f1e3d4435986ad236642547fc831f06e20dac6818d211a1a160c0f38c76a39f2ea42a18baa9ff308942248ff90c16220c90f87aaa12b461c1128ff91106425437a51b395da150c5774ee38d8e1c1477191799bb61b4c3788883109645e43248828a2f32bc4519914f8c8a4e2a7fcc8630f7e44045788a830c9207741284ee38e0a3df42009187263a089411e8449027a07447a786ad0c1624ec4c186490d2910fe154843e913707e48728749226e10045a78e0f16b22d6c5a9864527262d442a18559262e2d5430a8b3709f64aaa32ec1f921ca44dc7be84010842108c055847308fe00a400a839d071e37f411e91870cba226c6398c85187e15146fe8af71c831b1c9b6489b88e61d2448e8401015611cc23f91870cba02646fe808303ee3904369847308fe461c055840125de37f444d4ed983ce4da2720cbad176a2e745d48bab157e079c2ac8ee31db210cc7204ddb8d8e2eb49b68abe91371b1c98c87050de2220c3e8893b1306226c998498395e22be48228af2927731b463a904518dd1eae5da8baf17522eac3aec559262d19763a48b4f16b6366448e8b510ab24c5c9778b5483f307e489b8ff922f118b614982418eba1bc20fcd137080209049c881f917ce2fcc5f485430ab218b492a860d158e2fb432493168c5b10045ed86470c1a4c5c5f641f984824e4489b81f9048218b4200860d0cba31cc6498c7d1916150c2ac9255262e192457b465d8d8e197489b840112761c2c3d58543239e31e23d5c70b0d9e31ac6379317264a16043d5493b8d8e1c1489b8f7d0802495498a8425015624ec3248829269a21dc44988a509f220d442a932518f231bc2ac924d1a5213049288bae92771b3c5778af315da15649c188a5114e20bc4318885249a3cd437784c112751976382913718ea31fc2a1925515f219243068c8d0da2405a316c40108460e741c7860d0c3617c49c881d50c5a31cc6498c7d187e322c2ac8647262d18b6363870505e6403c44187d1105e0b1c354862d0c8e226c8d9462d986a493461b42f38e0a31d463f8c41191a308c2a186470da213ec97b424183f244dc7be84010cba1d1c9b982410c8a171c3168bf317e21b3c4c1854f204616dc27c8ddb17da3d3c0d386b10d661ab435786ef1106218c8808629044a194418f86930c160a04179498397ce1b1c2008bdb0a8a4c149878bec8c5b090489b865d26e61d1c0fc862d1306153c8118f4f035a3cc618a8cdc9307324c63986c7080230fc2a291910ca64bd2316c1f90482171c32291370cba4dcc3a384011306153c81185b7032e13e479886cf0dde220c44688630c5941a632882930d253cc632e8747226e4dcc0fc82411306153c2db84f920461914798871520d2323420281ad071e18541e08a8b062a011c0f08d0ca0d30684816c3a10809))))) (q (q (q (ReplayFast.packedGroup 6 0x164a105c20b17d1275e9c580e502ca065c4eb90498d8e4a2437a9049111a1fe41b28bef17da194c5f9538b93ae1b1c944938b0dea412444187d105921a8c34f93db22124f7457a8af90ca62bca9eec64926b94f6e8d981dd278329fc2a18a80a6a744dc26491f10aea14f48b5816902ce3d949a986b90dd645d419253538d8223848cc531f86420c8c00b82c127b94c4607993da93af383c5a88b4f16ae2abc5aa89d716b54a2663e8c731926323c57b89d71915412682486cf0da23232824c6ef1102223479b87f90e3a2fcc5458af9144f0a5c1b149fb90fa31fa4f2cb5916a213ec59b420b89f62f4a09ac145029a019445d83b9076a0ecc2a986cb0bd6422c10584390afa115c052815702a6466409a830d062a1bac08386c109a604ca09ac065028a05342be80a5233204d436084db09d637cc09d89e4826b139426981351be627962da9289143d082e6e6867f0aa61b2c84588bb0bde17ac03283b9076a0ecc0fb845700ee055c0a9820b061a0c5415d86eb020e1b0409984d5090e279417493f693cb0aec0a2806527e6374478f49d78a863f32105cdcd11760ed42a986cb211607dc22b815302ae1a3433f85ef0bd605240a2806507720ecc82484f9235e04ec8cc8f1f13ae16d4086820b0dd6139c9e0420b80ee0514032848727f2082c9f949d7a512289c4fd89d726a62792944ca1709f627fa824c5530d96422c22b80771b9a183433f814500ca412494493f726221ae418f93dd27e6121c26f8df2a623052403293c1250a4c4478f5289828a019418c86c10dd60d7405180ab05164fcc78f50498aa6422c22b80770cfe051403286bf20924fdc18f93dd27e64c7c2435049828a019494480550516412498fc4d51be54a2618d86bf0d6e051403292891e3e014c051931e9177154c36593ff214e422c031807d08a64c549f583250d7a0b0445d53ff8aa605340a293ff0afa10e423b8452a7ff154c36581f72116114a9fec09b275d4fee00388c2a7f301dc8b5844d090e02b200bc065002e4f4a9fbc05508924fd68cc831ea7e7006c0e9823701594fc62a18c72a7bb4f7478f53ef80ca026c04e835d27a541262a9908b0cfe121c8248456a7db01940109254979b1b3c36986d117994fae44d80a3046e3c7a9f4cb7f0ab22d829f3c403091e20f29f2c42127c711f423f933aa7c31c1c3828b60907b150c2c7883d0a4d4f7e05087258afa1c929eec0a304794f6e9e8832127b306140b253d78c9e2d229eac5470a862d0a9e9c3210646019c8cc4f2380ca019c1914f218182477a78fd19900563ae60a492549d6b3ad4790858d1d713ad62c385851d693ade75b8f1f0b123c8a8ccc2c123314f36032806302d14f2e191832100ce1ae49e54fab8d8e3eaa97ed2fd278d48b636382c9245a1f647ce8699111a1df464b8f33279948b636382c9245a3e7464b93cf0ef94f460b28169017e06ea9e7c7070e0a329a88ac88d22294f362a38543173d4b7e96f8458a7971cfc1a18f9f06464f261448730a5570aec1a986e525560c029e3c73f06861cca9e2c6cb1b114f0e20187c0913313f444c53c18d960b042e886c0a77f4efc323864915d54efe58a864f18cd4ef6247925ea69713f49a5518f8b96194c8c791c8a7774eec323864915d14eee589864f18c94dbe112936ea77306bc1bf53b78dd6242a9dac2b1058d4a96952871ca767077416353b1827a089434a53af814e064c7cf4dcd8d963d3a3e0c5430e0a224c416882710c21564699924d027a1a9434e862f0e3e08946e642538f821fd41b183690652065c18f816b044a01ac1294eff9dfe1f029d6c7030e0e32a2910c6c70efa209c7ce87c3059609540359220a7570aec1a98320a7530aec1a9831ea74f077499553a58da64bda9d1c54318e14cee39c933aa7431b3c3698bcea73f403c9cecf4511061a9c94853938d3e4b129c5d1a30de945a60f39168a703151c2a18c48a6eb0ca41205371962a1934660533583da07ac0155331a44a45fa987c64d25e94c1e2a38543188928de0f381e1146d325e64b85450a86314a64bcc970a8e312a982c31106f94bfe2ac8d28a5eb079c75f52ef83ce078451d52ab88920c7a80bc6d3202d4a765b2854316dd49561928321050e08f28bcc6c31a4945463a4891ca1cb43942a185471899439662a854519314116247858e97eb400c5ef854517e9400e2a1854717b932566278545192928d60f38a349ff31d1c7a74fed864608946f04fb98d8644226e6c32906452a5635e831e8f6b3d0c377452381ca488a222c1dd152910fe15d834f063d07e61958f331c3622042c18f3710e107de0fb843f03f2186464741f9a26e07e421f8523262a109405581f715ea183464486cb16ae373487291331fda3244222829311362a1c8c381dd0f6a08045d84dcd83ee44dc21f860d19121b442918c711efa10045f793710e8e1cec63d8c910ab237345d88ee386563f7a6e6c2bb0fae221437784f909fe47cc50e47d78ab220c44538d330d0b3ef409e91408a4710fc0fc913703ee31c492a93910a8631ea21fc1f9054a07dc6418b570d8e44dc6388707080210fc57a81e70c9a148c3a490e52726324463d85430efa21dc7ce883525264932291c1f7190610fc57a864d16ae323c0fc913717de148c648873b137e4be4801452395ea193463887070d9e148c2a0854318f6) (ReplayFast.packedGroup 6 0x179c9ff8b5317d620ac06793f718d9033e3638705091e4d2c43b881d1126100c79d8437087601741d383a30e0a2bc44c08bad0566033a415c6c727fe29da2f3d3ff1676303c56b8b970d8e151c53641998e721b2495481988a07489c16342e18fb60b6a0ccc61f005e4ffc364889b0e720664170882b16ae140c35086a317320e9494d8b0103ce179a281c6c50d92226c281482b8d8a1c1c5ab85038efa3e7442284c5074a481457a44c595ce4cb45d142e18d8a2cf438393f71855066601793ff0d92226c0cc82e1074a1c14362939a89170e945178d2a833300bc30f81990d8a122c9b68ad289174fdc59c41998e0a1b149ff86c911360664170848f074a100c44a42e18e0a1b143be8f9d16822e749968adc83332b8c38286c527fe1b2444d86ed112620a43be87db10aa1fcc7ce910d2802100c9c28f3b1b724644158813d044a194413a832326760ca42aa8f4d0d3a131459b8b29021e1e7417081990a0620ac3cd937b1f550666414883f0b1e48dc05c848b03323f9a170c04f05c224a2594c6c52322194499d85550e0a20a43f98b2926da3eac1b2811713b92ca691b819b13fd2b8e364889b17a62b8c38286c527fe21dc3be881d1f3a2ca424783a51707100c21b4b29958a4cb45c14ae39652123c2018d810c262cc2536c77d1f3a4cac0ee8a6c94ef2e845718a770ef92e669fb8c48967b2e6456c9169167950065688b91265a2cd29c2c6c508061c1c4498db9270a3cea53bca771f3a4e9a9ffd31926354fe636292e69e7720b442a8f3aa6bb13c427984810af94a16009802526b9423e8479285071a17c29f0c16502ce4f6e01e80f2a70f1c149c353d789fa30829e5c0a9097d2fd64f58b3709fa2fd29dfc65106521e529ddc4cb25b54ec626583d3073d4eb623e8420a717132c360475d96ae100c309875ca6bb03cc98f5311808205a2978cc17142a123c9a552ab95be2e7c99581dd14e93cee2018f3b0a4e1a942aa86290ca24cea8bac54d22dd3f3e0238fcf0779445e5768c6f17ce4bcc7e6402f8c3200ba82ec32522ea0c8221ec013004a4c42122c245087926e6097911691371ce415d835325564ea497c87951372139496d429585320a5482e41358a8e2d02017c135113600ba92fc343279548b61ae8f9e998b1c0c3828cc4913705342a6861b226e226c35f853d262a452e23e841e9137226c192501596824f0c5ad4f89820e4aaa017c61b005d2ade181914a932f155439946258aaa4bc2179c19b06d100be01782f316b1169637193c685e700bc09a82f316a24f5455b89e527c2383c80a8f33163900be1798135005d07660a281551f3500be7c486250b164f743638877103a4d745d98c731842323c4cb8af7133630fc159848f0806497c21d83a7074600bc27e80cf8d8e1c343ec8fab058e07641228695019e1e142d2402f98e6162c36393dd10ee30fc6478403103a10ec0358bb305661c343ec802f032e4cac916824501ca1a5409e8162a6bb18942c593dd0d8e20a4441935d09f6487c5c9535d8d8e20a444193a51f7e4c8e3068bae9f1318942c593dd0d8e31f480b8baa936f3e2437746258c4a193c3238af48c4b30f43248adc85e704d417989e5136e4eac9d4813d0c4a15545facb41166e2d3c5ab93e716a126de1798135136d2ade99193d7156d26de5a08b4f16ae100c306875c85e704d41798bf48c4b26dc1448624913749540098029046e0ef444d531f82ca05a405f8082a093041c17f4bf5a79e325c9dd86c718e631f46478c3f08061f063e08c9327564ec49d44625913608f4009802907790bce1798625230e1b2c9ae92aa8c4b0bcc98e8135027a461c1128bf50b160aec3129049277d18962c586c70c4a4f746208c75263e3242179c6cb05e64aac9d4935d8dca0d4c15d873b25f249ec4dc84e50d812fd62c593dd186e31ac63d8bf5263f100c34a458b8b16151c2a18c348b1730dc2a28c6a85e71b1c15d813505e6162a312cda709f6302460b93c3183d162e392858b277e308c63f882909f647322c5c6cf23aa403c2eb8bf5110222142ac87d71e6e1c6c3128af50c9e30f2179c58b05e527ee60485471831162e09a858b077a010402289fa8b1704d415d86cb07261ba42c547258e0a4eb2179c13505760bcc3925115a22a1f6416386a30d3e4422179c01324aa04f430682f30b16412636786c7201e47544418881110a175c3e8882f1e6e2fd42ac87d70a4a1c6c3548625058e4d7457a4bf5986e191c63d458b85e6403c44187d10f7e46cc38593db0b160b3419480e5063e27ec112806b04a90bce1798c9093f715046cc91b317ea05ac8078197111a1fe481293c09187156456448bb80a6466c003813111851c964fd8725117527ee30681350be24c7c19489fb0b16175c85b93be8b1727ec824938b09f6162c2c3887f184541269ee86c70dea4124441888110523cdc6cc85831f794fde2b99136826b04d49f5c55327894f76383870518e137ee2a9807d1bf54d4e63f84fb18454c7e81781ef25130b0418f4f1f85661b4c16c4725829205140a680650ba2173c7bd87251e3d04d609a89d78aa61b2c89948bb8d7a174492a413591760ecc1dc8135263e0ca41da85530d9617ac306935313ae2794363938b251227ec27d85871fbe308a4fdc9fb18fe31e43298c7aa7171b1c944820b06ca1fd44428593a01e)) (q (ReplayFast.packedGroup 6 0x171c4cc8af7133a2dfc0a6854d1952151c61f8d2517660aec53b83a706420c9492a898106520d44112844903a249bc8cf840d21f622bc35b85551eda1204262860b0ca6322a692c1e70d8a4cb415986d7167a1f3c3af85550982449a654caf71c82323a3b2c765005e31dc6548765005e34949fb89289a4b2bc464186490e0a1b0c3be888516a634945d68f89143213fc37a4d258d86320c3828af10c921df47ce9369265532a63b280cf005e321224bc76f092d1d963b28c7b0b8e2dfc5778ca916a2079c6928fc726ae31e2692caef16a2079c1a9882b175532a63b280cf18f932863628d2498b31cec398489b909e35523e0c5790e5d1d969fb80cf005e1f049ee8b7f0d8a1d9444d91b31052220c99b8fc715e5226e9ee8b7f18b2150c44c93a303ce20ac5d48f89142a13fc44d91cc98b34f745bf86c518623e249d482251126215462b86510c562d5c50e81e709fe445262bc73b24f530c65bf8c31163a2ec47e3935a98631b143be8f9d26724cb47e38b548ecb4f745bf832906a61d945d893a318611d9637186c50b8e315c8d98aaf157e0acc369882926d64e943b287dd09f213ec26082db15a603d43bb4c5798ae22648e781e71055315e6188ddb163930c63629016984f4b643154b1583be24d658a86f48f834fdc9ee8b7f019e2bdc6478c7316b2079c2a186c50efa209c7ce88450f864cac6958bb307424ea43e082250802100c49a8c3f00d622f24c4c6d313112fde2a1924296ff19343228af496e708941284b498dde2c567a1921a95cb19bc7cc8ad9a77202b2067cad9019e00bc63b4ad9819e31ec1529175019e2bbc36287050c8a162c413884f186e2d440f3861f1a560e9460c4a77804a3ae251cc07d02ed260e034904a891715340a68411130246621d1c1bb27c1033e01783a319060e8c017848b0e8a033c3648a3922ea2d4c64386c718da4f0c1528c388747122c9b28745019e1b2401791750e4a29dc56c83a313062b94152938095cb1b149b2877d1f3a2ec49968af487470e8c423c54122dd0e8e32286c50efa211c9e18645054a0e8a423caed108e2ea256cd17515ca2b645ab4ae5854a4f5256cc64514ee45d43628ad927860a945a04ad995624fe40ef8a4494ef033c8ba87250d8a00bc245936514ee2b649b88ca9162a2f3c2a1916895b3191436287c50efa2ed41598ee90ebb079c3ae4a778d8a2dfc55d929d149e077c9734a399e9e4c6251ac1e11469260e7a7931a908f079c4c147c58a8631d23aed363157513163158fd90e41122e067802f14ee1c9415293ff09164c1c262875d190e15643e2884716e62c343638829112622944168d29178e0aec6c08225153a077414b8f40908f156420193c3262e1b1c3098b708f8b156462c8b450d8e20a445293830c26315a3aec6dd260e4ffc6508afd193a31145ae86c70e82187c613848f108e143c309870119360c1c7e6832b177113166028c0717c22fdc9e186c7165d122e01782a527fe033c53b87250d8a122c2a18eff104e213c3ae84c52786187c5ab87c515b228e41d281e10bd11f1630f8f3b183d13162a186c5112620b438687d90f8a2b945a48ae7098a0aec6c08a79044a36e2572c5590a861b1441488a5270630c43098ae498631b142a1936d0d8a40523aec48b0a861b140678a770e4a00bc15293ff104e213c620875d16fe2c5430f8c311e770e94902475d819e2be424580cf054a00bc9ff854314ee1b143928827109e310430f875d1846079c1d28d2a9dff00bc06782a509161b149ff8bf317b64f0c5f74db983ce0a5c1284c2ba76a0c825fdc2b10641122e53b8aed14ee033c39282a5005e4ffc5fd85470d8a209c427848b16c2079c30f8c2b074a17a2245ca77019e1c94152802f27fe122c6dc8bfb0a8e1b143a0861f1dfe143c30991ed060e445a77fc5470d8a1c949784bfb98922b7c5a1858b1c81122e3629003165a2f745fd861f104e2f54427848a9b731b148728ca916064db45b24d818ab2150c18f8325065204f438f8bf58d3a12e25ccd1830b212e5e0f39220967b34a459dcfad265518ae2e3862a9653079c77f825495c7079c12a89cb243529de06786c9029a153453b86dd23e244dc26485750ae214f45368a4b083e0aec1618015245a4c7c04b80f30106143c0b38ad7823a13ca53bc54d029a033c36486dd23e244dc26485750aaa43ec30b841114da0aec8cc807d245a26048d4816694db476c92a4a238e0a4e6a4e5c7c510a52606078807d02d1033e36487391e9e033a494c54318d9226e42586c703ce20a490d93a29133150c5a7489583be272a423ca23193a1c149a5482ba656489490d4817a58a486a3cbc797108d179e38387051939127e41385c7240110f610085f88877047c0918164874f10f492a4199893e471a067c6c911361b6c01793ff0c3e033c92f8343278e04f40a687950aaa19444dd858b03322d5c3638c3d183e28749ee848f113106662c593ff03322d4c1d38a19187231b427e93e6874f1b1c3828c0f184e3cec44941998d8a1c140cc8bf50746123c1d283a715da45a45d443a788063cec40b843687471b145ce916915b906663628c171812100c8c840cf805e4ffc364889b0332033c5b98c59161a2f1c2a383a30e0e4fdc64e43a38d8e1df47ce932b03ba2a72067c1990c3e00bc06793f7260d033e364889b0e0a) (q (ReplayFast.packedGroup 6 0x1b1436b8ebf265a2cf415987d90a321aaa6cdc02f1a7b15448b74289805e4fb42b4890f0dc61cf414490cf0aa249b497c8d3d257e12ca69ec5510a0e271469e85bb03621e1a6c0d34f155d2fde3ec9292978305149fe49cb864a089457142579396095a583c02f0e8e0534583801b24a92d862588f6b03ee11f487c4b078aa205348948321064a3e542b08565233d2c0e9f6802f029a49547ca801b015a10342b088ae932331cc2a28c3e921f0d5c0a2832091e30e944874869896212cc2b680ad00ee23c23e4c3550cde1cc23b2c56d0e6912ce39e8551224a1cba144c355063e0a2439a43a786aa4f2418f43a38966128405641d1805e068639e85510ac644a2017c1a1005e074463b40cf834200bc0e88cad0e0a2c1432480cf195e1d9465881f98d8637e20e8c02f0342320c0fc854707461acc0e881a1005e21a20fcc02f03a20e8c35981f9074e1b0c0d08765190e1f2463693c310d34e2461c47c98eca00bc0e883a30d6607e415d82c30d720ac435f83a70e0a06840a6854d226e14f42aa93fd08021f2427c84fb09fe2d4c5fb81ab203e3eaa3e4c02f03420e9c3b283a3190e44dc2aa854d23e21b3c37786bf0a9a053429e82c31102222c79b88431f5e1644194819706463e7c9f081670146376a38fc74906fd0e8e0e881a1005e0e8c525892887471d941d386c3034200bc6438af10c9247520fcd389263107461d381a1005e1d940fc82bb07461c1449481d083f31d940fc81a1005e328449441f98eca0e9c0d0802f194221a43e486eb0d861c144c884ff15e2321c6368a19270e1b3c2ac8107106a1c7c6c0832903f126463618d9b0d862ddc588911503ba2a82434c70503a307443e4c64915e107463618829114a2eb46438beb25fe31b20d0c0cf03420ac415d81d110d22dac65b8b071782079c3e4486996c20e9c3b281d118fe1b3c2e3864510d1122e9718baa83a307440d082bb0d7e1d941d38b0309fe28745ab8b7f132a2ec4648899115ea1c0c97a85412746151c0a6853d091630f2581c1a105760e9c0e8876527423ae45814edf8a9a44ca75ccbb1252e2bd26edc48b12d92c0e0e88b568f8b15646ed41d196c22c0c0e883a70b8e19140d082bb0d661d943e28af91b731b3c8368a328f8b171c32287050f8a1b3c8368a5325ea4e242c547c58f8a4bd45da4b61874e1d945b08aae96931b3c5a48a429a4b1d247cc838097ef04344ff8a2109e64c5c86e4b6196b61b3c75c4b0383421534359913303a306841d183a70c8a0aec3b28b6117ee07442a18af90ab22b1c9768abe83a307445814bf796c21d940d083a3074e191438282bb05621b140f38bf703a21f146924b6183420e8c44c8765074e191415d8b4f16b62cac58e855925d9247e314891f0a4d17569c985e28b471b9c36085258baa168a0d0c52503422d8458381e70c9a0e9c3b28cb90d9e4e7a5b0c1a10a4a1d941d38c7f0c8a171c3678a371e8914960d08b6b03422acc2928b610d9e39045234ca19b722e5a5b0c1a10eca2dba292c1a1019e2db20d0c3a716c2150c6508edf0342156457a86cf0e0e1b1432685249dbf0e9c6508b610a8619142e381a10d9e15648368a330d9e191438386c50a4b079c38f877d10ee0ca47ce883506420b1c09e86a90a493ae67208a428d0b220c440882f1e6e1a142924b498c8a077c5a44e418b8e19149bf4ddb8e9222044458f3710863ef42c88329032e4c12650cb570c8a32845b085430e0e1b1406781a113ca156441488a5270632a630a8b5499432d5c5b083a70a861c1c3228ca091431b3c450489b9136178a5b0cca914960e9c0d086cf16c22dfc6ed4b6194962d842e38ab10c9a1b3c9bf8a44995332a41d381a11b722d3c57686cf0c9a376e63885c7237536e653b814d099244dc2a6832124aa14f42ba8571069e004c00d8029083e49bc8db4ca9874e068438b8ca9172e07426aac6cf0c9a16060f3939e83a32bb438181e71a4a07448e78be70b022cf2692c64d25ea2ea2654c1a10e2e2d3c5cbc14d226e15d482e4b138c8a2d220fcc449060107462a191cf03f22f9a0d0c765005e32440d087c51e562d6a0d0c7651922171c5bf8af903420e9c0a6931d176a1b4c9bf8a8a83430e9c3b281a10f8a1b0c57c8c9126da2d6a0d0c3a70eca0534192925503a2006c009844906423e042a68a7727da2be46488b7f16262ed41a88b5b172e151c620926f27e61034251853d115e114c35b84811eda0e8430581a119192e5e361936c962705349f682cf20ba4ebc89b43a7819e00bc1d38c8495af089418d837f05263b7c1634a4b829a0c9422492551f0215349f68a4b250a06ac0b3896d20e5292e0a6832503a20c841a0854d1f224fcc206853d0d624e221d1c54d029a1d9435f86b905760b0c893853d23e215c42ba922d0146025c1d1848b083e292c00a931f0106059c0958ad6933b07dc29d4981895a116a49dc7bf0fe51316326864516250e9e36280cf0eca31f45bf8af7191e0e9c5ac84c517664c740a6893b18e513160f38c930d8a331415984c517ee31ca262c2b303ce1b140a6854d098a0c8419186b3044a2e5c2a39389187d13160a68999133a0ca41a0833f098a151c61f8f9124e202b2262c54d029a1b5c15992210e3e08942aa8970874f033c63e8b59074e31cc2a18ca8874f033c3b28cc5192631f45ac8bf1191e) (ReplayFast.packedGroup 6 0x3c14921914d0dd637cc105912524be05147c880ad1932121c2aa8a5aa4bf0c8482e82d52481490e18a830d05da4122782c07500c613e428a86eb09b60c342438df5229a02b40a281a30642059419480e51516295c78291351536410e2ac8a929e0b220c44087d11e6e488c5244a979b72478c35c82bb063a0c348a68a8b152e37cc10584ed0aaa2a2452dcfdf1c320cac52d865314b92a5e27c8a9702ca410c27b85551512050c5428653150d2a5e28a84f90b16065c09284f70aaa2a2489a81431116210c2c88a970ca62a62532c04101020ef41c8838d005203f4328868320ee46ec130854d02b608b483180a9090a29948e98a6f87261bac82e4a6589f24334186835d229a37d45458a5714c60cac6cd8f0514de2a6c2478a7a94c729942ac8a6281473dec051867ca2d3145408080ef22d2038a8a6d14d1b5108760ee821c98df31c43298c6ea483064c27a52378dd60e4a916d0490a29476e3759156a2131b0c5e69108857b0af48ed504180824102913c6eb020e4d7427980a907b94896271922189ae1b028f9c4f923e6480290dc0ff026548160808130a4033bfc64c514da29a37628edc2bf0055473623b84bea38f001c47151bb851a084a8dac9ff09fe30627c8c15302ae04cc09d810706192dbe7c88b6ea353066c2a3918ea007400c9e8518f891e165a872c10d09e9326650f93d718f931569538bb297ff44948724bfd97fe194c5fe4b8f98aa100c64c4b8d971e194c5c644eb89b613ac0994f199e321c6478251838a8e31028b4c15301ba04c28afc883111620bc4218d330b1e2f542478bdca29b086c6dd4a5794aa156452b5125a6a6324a7c4c107268613d426583dc85ff1c9c2be819105fd32d65b68b630ab23e22390c721239232942ac8cb4a22f04140ca4fc38dd63f0a88ace5124823c22872d0450dea324a822c88b1086308c620904518fd437e040923085ef041c17b50dd8dd61afc17c50cda2be1452105c20b17e12f2e36a8bca9df33c1c77e83611d653a5e77c851f1d2d42ce02280f2a0e738645f8504b8dae4a041958fa0a03f1f7c45340d981b2036c3605017813202a40dd5015835249fa801c18702c93f9e0b3812b02d13f662a685369f9b132c1cf4b3b96764a027d6c2a522de153420e4f9f84023e127c8d1e719753e265ad8e1916b13cee2ac8c72960f2a6c1008cb493af01d40b3497189a214e2343c5cd046a18f44eb8687029a15344b88323051e1cb40c990c08d0f1a1c4eb85cd046a18f4320847f00d21b2c7ae841d003a0e6c79d86610cfe1a0c332871504c601d40ad832506461ae458346878b9a08d431e8dcd0d0e492a70cce191bad3d368f38b649e77007411a82bb25d20c7c1a791b70d063afe03a82629b370cac4394b079eda0b5427b49d78d963b7c4eb82350b9a190431e847f08a201a420e801d15920c8c0a2866501592b2619f90b28943154487f445180ea0a9c131440b801a007402b83c307fd069e0e884f9005e15440d381b30e9645320d3c1d109f200bc2a881a705764fb42508747096217042db840b02a60c9492a8237003611424c1c3651591128615d802f029a260c7ca832524aa0c84250801b26c1260e0a6832524aa3afc11b8b02834f074427c802f0aa21d1c2588f4f0b8216dc35981a7160e260c82e81530817115c87c840b1ee5260e01787471e9e1acc58381a703621ab425887c90ada260c6cd81531ed53cae195887c9dff2b4c28089e09dd3307c2808a1c9d7f00bc9fe81a70b71366e19092551b360c9275cc4f3219a13b26fcd3ad03ed37862e392569bb7001c47f4ca1844a32826dcc14d0a79366e00d919e994310043174c31812e02541ae4ae38b6e17042b6911e8c5312a425e91b68b03171c31441d183a21acc122c0fd005d074612281d115c62dfc6488af50d9e16045ab4b49835a10da571c5c70c8a07441228ae315f236e45574ae3848a171c3228ca1048a2d245ad48698aaa4962312c28106b90746312824503a22d5c57a934717610746312890f27da00bc0e8890115c5189653b802e83a309149f681d1121e171c5bf8d9b005e18942a28ca10e8e24545a08f4f0d5a1f244344625848a07445bf85c727da243c6cd93dd005e1d1c37686c50c4a30c48da8f4f06aa24b435688689b372d3c5768ca183ce226a5b0c3531f8d189636291b5270e1df44138b9d106a221443084031f7e44045d78225137e18941924ae38ad21b8c2594a7786a6433a525c7030e0a32424e5c32b06c509160178551048a1acc8a349918a22402248ec569137d1aae0f39350886f141480442538686433a122c2531b3600bc144899127fe2bdc6478c3f048a12241448c7308061c143628827103612dc21b83a51841091661f8c8f051226441448c730806171c38286c50d5630841d288271bc2213c40d82451a551aae1448c7308061b142a88505098a324c8c886530c2a322a262c73d21bd0a262af913684a7366c129802f09622664017874b149606cc9f6891d0ace2f047cc8b610d260dfc03b8f6c84a70a246508cc5005e324c5f884b115ee323c262802f0aa2094c3a385c116b22d8403581531395094e64785c718e62bdc2628a77005e1544284874716b22d84035807d00ee03cc3558bb303ce266490d8ae3109221141128f3710aa094c18f92e9231e0a4c1a791b7191619a434946ab83ce)))) (q (q (ReplayFast.packedGroup 6 0x77453240eb8f3a2bdc6c38d4302fa033407c87890f0235dc54d80eb208513ae0ae86cb2266056c98e8311021e4e240af80a3152e0dac306833f042e0ca40b0854d0a8203f4031802f0cba01d403d8261062e2cfc1de801d07262b2436684eb0eb213e40938b7d19262ffc0768d41179635825becb9f17762df46b94bbb8f3a2df46c34b9fa63a3f7c5b48b9f01db05f43ce8d43019a03e43c4878101da35da5cfd13511021f6c7ef887d0e4a2f3c6b082c505b644245d58559173e191c5dd4bcf9cd639b428f8c6e8eb34c7427586cd026603d43ac912513ca0b845d982b305b61d8c4568faf16df428463e85590e3a194c6524759a63a1174366802f047e0d7c6d987591c4e2dbc6498bcb8e4a2d6c16291f71f722f3c3238ba696df11745b78b7d9e7631f23acce7b1ce639fc7418e87009e09ac3ac4b6f805e08fc1af887d1fbe2da43288b6f058a0bd452b8dc7043637925b7ce7b1ce639fc74191ad009e1d660ba80b700c21d6259fc15d0d964e24899815f02b6028c54b836b01fa00bc1308317046201ec98e831102c2153403185f10d76173c59f812701c63c7259fd31d062204cc02991ea952f1d24190837f0d7a0aa406091df0be1028e0ae86cb2266056c2a680fd2712018c01f9031038e0c9419181ef0d7e1af403a86870cba18342f780a3003a0e7c1ec8ac881470b0c0518f7b152d2a6e5848a9b03ba2db2170d125179a403c2da888105660b8254bc4bf1bf91f4e1cd841c8b6b2eac27d8b92832b2fc41958bb282bb0654938868700f61b2c07e860d00c6057410589e5152e07540f5825d0bda16d49759285032e054c82e832305620ca43e94a978d9603f40ae912509f20654938868700f6020430680630be21aec35e86b50b9e17445e591f91e3608b454b8321029a052478e4a9786523f7c2aa88af1ed23c7408482d48b6b2794105912509f21a1c03d80811c1e018c36581d503d609742f69285061a2a5c0a2814d02923e442c58c991dd2043480791d50b6a220c32387d1265627c254bc4f9064a0c8c1588329058e1f4c3ec9159111a03d408a900f0272287a0aec1950d9603f43068a9702a6057428a8f7103462cfc2f886bd0ba2497c82e4b3f832a49c454b86cb01fa054c0cb8687010218340ea825d064a0c8c1588329167e2fc45ac87d38fa60b1a59fcb6f16fa2cfc8de8bd896fb3f7c5b48555237a07dc4578bd70ab22f525b7c6f51116210c5be8b6f2306463c5a691bd17c92df637a88830fa20b1c5b44b798ab22f720aec19524e21b2c0af87150cfe054c0ae860d1be61a1c03d8063062a0c3421d82bb064a097411885f11c521aec2e780e300564b0c95d800724fd2a5e0ca927100f61b2c07e860d00c62de42f886bb0d7a173c2e88b7d1796096c8f18c6122d22a5a630c5150d7a1aec186812d024e48b418d89b901c6153478e4bcb84c20c94346815b0e292df603d8df300c60c541868b7d01de37440154b7da43604cc029802a96f30654938868700f6020436580fd0c1a018c0ea81eb04ba17b493b8515250a0c3445d80e502c2055c38a8325064619fc158832914922c9e6498b270aaa2dec45287d105962de477d8b7c96f73ebc4388bca964f33140fb88af0b162d641658fab0f9e3cdc3908df52142194c3238c6094931bd45e6888311021f4479b87db059629245b48b271f4e2dea5b4c87d1fbe15540fb88af1e022da245dc8bb240a04c401584e11b1e135c0fb839ea50b0aec8ed86eb063e1b0419484cb00564b0c95d8007257e21f493fc65312bd49de12e927f24ee37ca93fc25d02ae0c9415d830d1be549de18a830d02660aec175831ea4e31b2c07e802f0b9a17c401f81ef2062071c31e815b20ed383e3638e0ea4df23848d7525f820e3f0c8ad92438516084a8fcd173229613b233ec28f0cf9474e24083dca3970c0418651598f9e1f643ed888d201e2ecc565c6d722b1230e53181dd11862b2a869ca4f052e2aea5c4cb870ab22e227eccc7f1116210c2c5858f1882123c6114f1d9ef64f7c0154b6b8a9a2daa78dc4f900c64afc64c802b02023e4407790b89e0f3c1c78d87191e392dae268814b16d6452c29e4b6b8a9a3f6429c841f02963dea44ed32b113a45625b4cb6916d5051e0a38538a0971c442a68f05a6061082780d3e90ab2194c5af4eeb8d962a8e83b914481470b0c0519198952f00ac537c007229a238a0cac60d032929964538885226a2a2252dc14315110bc644286ef1925065636580fd032a00bc2e6916b0c8245143288663008240c433f868320ee434c6e692770a9a05840af815b077a02541c8857d05e2296c532905c94b7478c15886b9057637d48a684f701ea296c54542f187220c5418682bb219a0e4c178813294cb43349284a5b94ae412c5314195808202041de868700ea1b2c07e85ef14b6422c340868f097e47342a6816102be056c13080a9032a0e441c68a6f23c6453415886b905760c5c8e98a8b09f213dc07a8df71bea295c38c82f51e023bac2fb8aa285eb1b3c8fc9134832b0e441c68315061a0aec866928707260bd40994103828a0d440d181030329296e0208081077a0e441c68f8301fa299452d82a32396432c0b0815f02b60c9419186b905760b5418681310a2a3ae252dc04101020ef41c8838d003a01d48b580fd00c60984349822d23c61c446dc8a970726) (ReplayFast.packedGroup 6 0xc3258bcf2b0b692bee9618941257e001c43e832b12552b5e0538fe08d2f40bc275433781f215342a985410aa2033c19b84eb04fa0abc04c902f002a10743419144866f17342f88683228a18f41c7827d083a0b8604c82ae81f31b2c07e80f8831300cc69d40f98e921b2c38a833701f206ac0aa81d50e924c743cf81890d0e0aa41bd860d065207bc89289e519323ba443e869705c2194c0898a1a83df14546f9418981f206ac0aa8337038e06940d785530a9a15043a480cf03de13ac007800d031208e40568a9b8cc64c0c8a24189a63a14541b883210d7e1ae4161810d26b903760c480dd021929be341863c81f3153419b81d50e92028c36580f920521a1c0f682a903d634bc131837f06523fac19e831706360c440b180e501de047c0968a6f224a279434b8bb3257e1b5c159802b0596173c26587cf0d823cdc3738b6f10e11a5e2da82b30d2e0b2a537c33d06520cdc34381d514de324c54bc60d14922d6c1598bb494df0cf41a083290a9a1a1c19b81d50f42183463e8a6f0e4e20f2537cdfd152e29bc2be4a9795122a5c2ac8e26952f329c6528bbd0ca6080477a4a6f88ea11dc27a47a18d9e44d44408f370e3a18345b48a490566175e5d78653176103e619b80a301f244943d08c990d8648042a080cf0b9a154c2a6874909d640bc0e2804302c60c7418d837f0d06403c8ea91bf110a193c2eb84010fae30da3d0c4f90a82033c2e685530a9a07543a489e509d640bc0e280430c1a058c099813d063a0c6c07a810706fe1a0c8df8401033a2bdc5d982b315ae0b1c32787cf1896314c4168d32833b206444f40f981f2150406785cd0aa6153419b81d50e92028c707921509d6089481781c5001a010c0b1813d06360c741be837f03b20c441498683237e100423d84390f42067463a47a19c1e14543d08c7d107b3cec71347a1a26a220c41787a118d64ca429447a1a26a22143eb85d723a903e62a080cf0b9a154c2a6833703aa1d240518e0f09d60894033902f038a003402380430c1a058c09e831b063a0df41bf81d906060a4c347868308ba46fc200843901f2324c0ce8b6525c62efa0cecc411e822be207cc303021e0d7c5378c7d18e61564699883d176620d441788ab107e2dec2c88333017206743d08f4901f2370c7348f25086605e207ccc7d021e049c63985591a662ecc41a882f0dae22ac41f871b01f22dea537c70306061b3c89a8883110a1f44537848b89162d42537c7d715da2d3c3acc7591f710cde3a486cb066e1c5252dc38f00550cde051815d0a8215342a98337035606bc0aa879f034a1834067931d0b9a13ac2f8806723c608e47c1810d14b614548a28f5d262a107423e84f494b7198c3418a6f01591e7e98e83108f1f108c2e7865d871e17c219bc0a302ba1d2419b837d0702154c2a68541019e173427585f104760c6c34191bf02c64c54022931287d3004c0149312866f383c2a9854d0a82028c0ae874906be033c31183e90a2a0c4415d931d067a04f41bf868f0d0645142008f5d262a10e420e845d066e449464c920124a2403c40c84c111064754417864f0a52310a19bc5150f0231fc28a833681db03b46ac43e98c1a028c0ae854d0aa6150406784eb23c617342f883a10c461d241af83030cba0dfc3478683228a100498a83bd083a00b4022845d08fa058c09e831d07d204cc07a878f224a27943cf889f17662bdc6298a9b0566193c56b489f8d9e16d480782b311021f6c16e88399502080463c479f9d6a1e7c6d0858d1c45206680784fb110a1f5c60b479f8b0e1c642c28eba8f1f1e0463f83379d6e2ffc0bf83371c511e067008e270e3238a21f4c303021e0d7c27c812707d2324c63f86f517fe22043ed8b5b176a20640bf8781066e2a5c3cf433784f60cdc32d886f0fd91e060bf878f0f021fac13d833690330acc78f91f702fa20647088e710b123a0240cc78f0f0220e413c865a87d3043c1f48c7d0e061b3c3778883105e2eac44f88190a4e2bec621864f2211206638c8d7505a6206473e489f9fbe35a46a7881982fa227a1f4c10f06be0fa457b8b17103232d479d8ee703ba296a40cc71901f220fc40c882f0a4e30b49de8c4a962f380c2ac8b63185a2a4c62581dd091e3b4a1f4c10f06be1b3c377888b110a210c3eb83e901f21e0470c4a979c220b4c73e479f9d22162474447819b46162471240f984f61c642c8858f02e602e40ce87a30f3e1e2c6b9804d01f200143fd43e9969e21f436786ef11021f6c444880f11061f4438183e922121d6632792aa87d32b0456f8ad515fe3c7c24785f707d119762a080cf0a9a154c275823b0b9a17c47c1860d01460c6c0b18045206604b4989908f262a451439384f489d7173431e86410cc60e4698a841c82bb0aa413340ed9ae203ae0888d9e814705743a486cb22664e240af80a31a5e0e0479092708147028c306815d0d9644cc0ad931d2712057c54b833f042e0d0419481610a9a150407e836b09d6173434385f123be4104020916b077a02642cc8641071a0e442be8651062e1b0436680eb224a2794885887d01ea2ecc15982db0ec622b438e40eb8d9a0c4408780ed10fa03ac093865d1b6503b60768f67162e2a9c5c08c33198631a45e881dd091e080476140ed96b62ffc07692e1176911a62348f2681d721f40758d610cbb2bdc43e871d196a)) (q (ReplayFast.packedGroup 6 0x150436582bb0cba48dc26080cf01f20c3405183bd03da03c413291e3057615442a69227209204bc33fc31b02c519765f48be70ab21a12067c60d019d13be50784eb89fe30da1d9c6650ed21a4a1c8c6650c79033e36580fd019d06765a785451681036e2a28bda819f036c06780a3005e0e441d98eeb082a067489243b38d96429a0cec391005e173406786cb0e2a036c27c80f901460ee41d98eeb13ca01a48b9840f033a4afc64c919914e2442c7c48101020a296c11d863d1ec20c7a0cec20b201e22343fc819d02ce065c1b28ac106524f4a0ced00f111a1fe48b98069080200bc27c8439221646bc07a919914c6067440c831f23e613bc540439181b6033c05184eb029a0e4489244eb805e17340b484eb0be2071c43a44eb805e0114775931507790e4601785cd019e1b2c38a80db01f2028c27591e3113e19742f8820b13ca326433f81d50d2e45140219173072205a423e831d0636442c82480f517664564995465d814603e406780db113e00bc27585cd0d961c5419b8fcf19322bdc33f914522e60e4432e847d02d205ac885831b020e048c0ca8b64913f00bc27591e30b9a1b2c38a8b6f0be219fc34b9145008610048b9839102d205ac04c80a908fa0c7418d81bb13ca442c40c904901ea227a5b7c02f09d6173436587151f9e279433f9145080245cc1c8865d013202a423e816902d6442c18e81bb01ea041c0ce4b699b264ac46a64b3f89623d8a06dd39101b52c5e32f863c907b1b9c8ab475980ca019c19240db81b600ba277c329144d122e63e8547187d036e2458c930916033c3ac85cd257e028c3658dcd211619fc92784571bf618f41c58069082a466411d8a71005605240b4816701ae036c7b284ee8eb3033c30685cd091603e405186cb0e2a19fc31e9145107a1d6432ec5f1008a197241ed1e302d205ac21c814d063a0c6c63e883d245a3dc456dc1951bd12b064a08ddb204a471a551d18318fd296e0348a5a94e315f421c8a5783260c8232ec65d2625122e245802e8e43059c81381688917033c051848b0e42451434084568e43122c07c85cd0e42033c05186cb20ee422c31e8dfb14ad298e11d8a6294af104c03486f51ba240bc44687f90476295c531c02b0292059c88d93d294af2504563802b0292059c0b48f65204e2cfa245c0cf09164c54775448b819e1b2c2458aa28eb3010c817448b89160e442e680cf01461b2c83b863d0eb240bc02191609307151c5ed4759819e028c2f89313008a4582245c60d080203e437a888d0ff2222c42185cd019e028c04c80a90cc6106423e863d0b16478c2458bf318fe1d6434b804302d6065c57c8c41204a463c5384759911a1fe42f89313008a2a2c0b58197204a2be2245c5cd0c7a03e439080cf0146295c0ea8697008605ac0b4831d032e06ec18d90490d9e1c0c2c586f5111a1fe444187d1110a122c3eb8a6313061d6470d9025147d260e560832b1305298e36787030b162cac3ac8ac694af17c4989804502d605a418e819703760c6c824830d229a37d452b8e1b14c52a6e048809d055d25c617c90490629052e0a5897094cb132492e48c3a0ea14ea170c0ab05c11da613e82830c791c8606783378d96432a067c551066e449407c80cf02aa154c2a68711118600bc10581971536183444b86930ca219943b48c99257e06a40d18721015a0ca4791476989f2403c70c8b17111a15543fc8f892402409454084fb14d50cde3b480cf02aa03e42a885530a9a1c4419b802f032e2a6c3068c93112e1a4c3288bf10e420ca494381948e433ecc39048c39f4a09f414083228ed3154401780cf02aa154c2a8854d0a821c4407c84eb04723e9454d8391228a194430686f5111a1fe40cb91e30ed2230c0ea8a6506d20d94869832917f6479a532c6f5111a1fe470c8d9b10e60ca419082b10576479c52b90251551230e37a888d0ff2222c421819711862a2c63f90250b2e2bac2478ada918738646cd887306520c8415d830d229a295a3b4c6f511061f445f99073165621cc461832918550bfe04a93ca819f1c4419b85410aa2033c54d85530a9a028c2758391047245143408a650e220cdc2a08551019e18342a6855315360e442e685f11f0645143408769057613ac8f1823b05fe028c9db831b02c6011492f80f2967f3b3472b82471df91da62a08551019e15342a984eb04721c4419b8a9b01461da4532c69716d2010c0a281628ed303e42a0854d0aa2154c3888337019e183454d8391228a194459f84eb23c60bfc2e680a30d9617c453285151d9a395c7598f171de23c4c77e80310162086c1358768967f383c105912513ca2c5c381819515ee2ecc39082b3114a22b43e888290ff24d241634a658aa63e0c57d91e30a821544067823b00ce2cfc194831b062e058c078802b072645343668a8b14ca1c7259fd1e30aa2153459f914d15152cfe59f819515ee2d9677b8e4f048e3b2a59fc1430aaa050c59f8d9b14ae2eac7578559052e2b0259fcb2b1712230c97142ff8a821544067854d0aa61c4419b8a9b072245143408711066e15042a880cf0c1a15342a984eb23c608e407c8315167e0aec54d80a30d260bfc0818b6516d313ac0338697001a032c0564b65967e0aec2a08551019e1534306855309d6478c07c83150b9a028c36585f120920bb418d839302c603c49894b3f81f2) (q (ReplayFast.packedGroup 6 0x15442a684e3019e0a4c07f92bf014617c42e78bf10d2e324c63e8c730ab23152271c5ef019e028c17880cf0d0e028c07f8265044a15042a68e0f191630fc6398c8f0806469221ac18502c50fa66458653191d03fe07f83bd81460d9c067432d861a1c8415d832c86cf154c3658dd285e30cdc13340ff819e1b2c07e80ff0e2a03e405183670d1a098c033822d23c610ac178814d226e2e5c7f381670ae21ae4470901485e3033c3438df901fe0bc41b380a301f21b2c38a81ed03d60ef4346826323c610ac5e6822d03aa03f42f6908b0de2220c3e8843523c610ac2ad806707d24b0c2718bf287d3478c2158bcd0de2156c2d883e88ab70c6c1ae818502cd0fa603383e909c70cbc265839f07b240540b38ef9063a137c36043e98b16019c4a0832f09960e7c1ec901502ce0c7427143bd8bde0bc21b3c0cf0d961c5407c80a3061a0aec390868d04c6478c196c31b20910bc607f86cb019e1c54051868d04cd09062e883e881ff153406786871bf20bc407f80f90aa2028c12081ed03d60cb4131829323c210ac5e683bd06ce033c051826303d607b434380f90bae4b0c2ad43bd8aa2153435e85cf077a1d6478e45d7819e028c13181eb03da1a1c07c85ed0ab616c60038afb24fe4aea2adc55b00464fba2adc2a303aa1484265839f07b240548298145064a058c19182b101ca0ca45244521a33200ac0a485b0865b09040ea80ff0aa2478c2158bcd0de2220c3e8832d086b279499585b4865b03e42a880cf0d0e1c44120825901fe478c2158bcd0de2222c42185ed209608b403381eb03da0754178854d0a820cb49618bf318fe10bc349848905fe165c2c7835d032e3be445d80e502b22a5c190836105623a5c7a6442f80ce418c24180a906ba10ba196c2410aa2033c343871104b217b482580ff23c610ac116806703d607b40ea82f101f21534365832d086a1a4c17f835d0a420cbc265839f07b240542be8ef909be22ec6fa86c101ca0ac43d091e706561c645918b1f1636100c78a45218126029425f443580ce1944831848310e62bec194842f9f9a0cba196c5510e22478c2158bcd0de2222c42188830fa2412c2a6854116560cb4349848917d23f4c5f3432f805605249e9432d9282478c215806703aa15442a6865120c6120c0a1887317120ca41598df30596039445d81551f9a4f4a120c2f1019e1a1c07f80f90aa215342a080a304ca099c2f8878f00ce08c48f182930d761af435a85cf0d1e1a0c2158bcd077a3c74006802d06ce10ac5e686f10556019c392823f04822fcc63f832d1fb22f34378888d0ff2222440782930aaa0cbc1e38b5b25ee0da4217858907da3052217c42f086a394a197c48709ee041482a432d98fe3bb47288f0b222a3c3c822804f04f202d42328c4d0ab6223a120cbcd0de20a4c11f84e304820ca4195832d065e0c840a2905308ba17ac2eb8f190e323c547798e5b085214822ebc5d7028517ae7768e511e164454290c04f2371138e44284e317d22f9c3eb85590d0a148444588430b1e457c2148bda89c744545ed43bd8d7a1aec0a480ef0203040407142f18bde03fc07c8551019e028c132826723c60a4c2158bcd05e20d9e10591250b6a0cac12042f181f2154417880ff019e028c13291e308562f34378888d0ff2099c341868f05560a4c1c6838f003a1a1c2a6854106ce2fcc5ff855506d209042438197065241540a2911686cf478c2158bcd05260d9c120832b163a2e749bc8bb086cf478c2158bcd0de2220c431822517da2f6c5f38bef08063cd2178c0ff01f2154406780a30d960ef40f680f104ca099c8f1829306ce44945f98df308562f3417887f506d2065c0b18131063a138c26b85eb0d810d9e05180cf077a07b4133829304ca478c07f80f90aa21b3c1b3820b048210ac19585b486cf033c05183bd03da09948f1822d04ce03c4016800d001e1a1c2a6842301fe03e42a885411c1e08fc2f5842b05261b2c347868306cd10ae15d8fc286cf10ac6f991351116210c4408f3706ce34a45d58591032e058c098831d24490d9e44687f90aaa227c1b386c1063a4cfc0b1436789aa135c1b3442b9f0619742aa842b1e0e0b5409b465da26a222c421810f02863f7c5fe8b8d066616440cb86fb0262363c72c442ba26a15545c4889f0cba0c7418b81631e3204947468da708562de45ef465d8d16197244fc4e309be0d9e0988487202903fe07c830d0d960aec53180f901fe4b0c1868367019e028c40c869681ff03e418682bb0d96298c07f86cf019e03e4186836701462b0440cc0cf03d607b434380f9061a0aec3ac85510e22028c3658b650d76133440c8f7b250a024c83184bf113d2d9608386eb057615442a686c1244e3c74096814901c52b0615d826504ce17c434b91e305261ad402992d3048103fe06780f9061a0aec1b380a30d96250407f881914c7173c43a489f84b21a4a43ac6eb2715206615d8759266a1a5a07fc2bb029203bc07f90b88d2f0aec3ac82650be208c435d8697005605243b4c0ef20c91a5e078804886cf1a5c07c830d0aa2033c05186cb10320ef43b481ed01e24494132826723c60a4c15d904906520c6c0b1819706cd206618682bb246d1da60678697077a07b405180cf04ce0a4c13291e30d9e03e418682bb26ea412234bc0f90aa2082c5f9913501f215442a68bf3061a) (ReplayFast.packedGroup 6 0x278450e8235162d342638990088acf1b2c50c44a58c9a34220d8c4a51aea06c42b3455b8e26433c45184c51a6a0a3c6ba855a9ba706cc2dd4d23846a461a263c3c709d90b161c284c7001501be2e286d10de201bc44182c5109617922b3c7130e1e159c0564d078326467a682c4f91a0e34142c3858d1a45234e22383c2816b02d4560842d11a5370e1f88ce29b7305ec7084da78b8a480a6aec0231ab90e4635783909447191451145218da614826d1c57921b12c9e6ba8d610d5a1ac459380ac9b431c4c36586af00ce003c011806300d2024404f91f10c820f0496f84be9b0f13ec63b4d758d5a1ac40c3818309e1159e2b3926c894b3584389870f0b7617042b584a49ae731e427f8a1a9ad3039438993cc9acb1acc3ac4d618d5a1ac49604d5d8e261b2c007806908ae0f0a6a7c3bb19c50eb601b83ac9a871ba418046a5923e100c7a386a52469247e32384030a8a247a21ec6d908790876809821c8303061c0c092fc9a770e6c29984249a13079c2ea4cc384620c9265fc013212132d60f085d4865b0cb40154459890a1162652c415115d31be371857b0e6531a6242847d21dd295e0c68a5698cb13243e94c618a9614da62ac0b701763672626c1c321ed312e375810709e5310e99d90af0f2930ce2ac8dd68f97174c58b429d8f960a72615c4b11e052fd632f90ee87d319441f4873119251c6e2ac8f37105a2fd438d4bff8e7e10bc3994b75a546491a51dca9f149a079c51d4b2183ba077c5ba4aa995522c840ee8ac2955307840ef8aa897fb359408a8de497f736cc08a8d6097cb11f493e4bdf84ee1fea5eec05f00ba38ba142c7430b8108460c88f56839702e484c40e183960a1410840a795f6085c07080a702192f66026804f05b92f5e20a90fa97ab15242b18538979f0a3410b45d5979e1a6c2ea4bcfa73a1bc24c4c6c713110e7635d85390a7a0e748a54bcd8dc61cbc2b98bcb88fa10725dfc6bf0d7213c25ddc9e109fe2bba5cfd3030cc618ea5c6c41b0a6d2e2626684f29033171c42788611032178a5bec2a90e3d0ede25690532496101404083b704ce07140154b7b808e296a24fc6c5093d227636b889c96f31b5c7d0887096df32fc5b2c64b18c92c9e826847509d92c8e11c822d005d2c6e0c08065018e3fba57dcfc504292b6e033828501592b06233838707950eb61c183e307592a5e2e6863c932f0c0c94649518cc218f24a0c329132d23362e99118917f1afc19047c58dba1f144a186e3117e266427c86eb235e15544cf8ee31259230635c86b7029a441c89348bf917e1b744cc48bf8f8a006400686ed119a22fc46086eb061e03cc8cd48bf8f8a233445f855500ae014c4768940919b22fc4bd8007152e2b6c466855500ae014c56088ed12a12336466855924f12b6e375897b0dda1f140508093021e066c0dd830f1b252a5e54b88be9583015c02986e311da259254bc6b7227d298e2a38828917f22fc3e286b9014a028402b80530dd61b8c54b8a6312812a5e37580a10f8a22fc37186cd0dde220479b80070d72029402b8053152e298c4954a97814a028402b80531a522594531c8ed172e15f245fc6eb0f8a22fc04980a103761bb400c800d061e43d245fca630f8a2304450832b0dd622fa531c6ed0f8a1bac18792ad233649e20dec14d0641002623781bd00112926200863a92af18dc20f49518ab2255a3e2c0a50dc602843e291af149215f23e2c6dd13321b3427c897b0dde001c36e86e30dd629244ba87c50a1a25423e2c99f0a861f12524c6ad1dbd22f6371805700a613242b984f6917736ec2fb8dec913f0ca4447c2bb222121ce322884b10c645fc40cc62b03aa089413047cd8cc245123e4d119046a2a523d0d37321f1182630491ba8b7f11dc2df478f82223872234c55508d11c9639d87c88e43020445e45818c8a1602380c54d1b7118ae322862a8df7191492d469781663572345c0b1210116d639c85b4829715340a546858d8e4b5a045c6c7011501be362806e879b01343e640098bee0f34004465d8d8a4ae22f5c58f22f63eba153c2a7054202b22ebc5450ef916d636d872f051e34222d8c5130e0115c62b785bc8ab7031c8004521a2421bc2277c66d2245138e2b690d888b30a0c8e1442f869a0d2c05641b983720dfa215c55910e10ef603a8f9286cf018c0348458866f0194034853c865b0af48ed42f185da1b020cac6bf22b5005e03280670136027486080168203466401580ef0292133408040db81b62f9a07fc1b321d103e63298b54819f16d45d940a38c1a033c0518367065a03e407f80cf01461b2c07e868705e207b40f58195029a05a48d5802716d5065618a83370b16145418a8194865b03fc2a8851501f2150418a80cf0d0e0cdc0cac32d03290cde28a91251be50cb628a83151c1e37cc77491d50c8e13ba0cacc991be503fe1de80cf01460cdc131822d032a478c07f80f9065a10ac2ad8adb1925065605180cf066e099c2a887110d0e17bc2f680ff0a9a324c6fc8263045a07b40e291e3257e03e42d8842b085e065434982ff06ba37a219bc3370ae217b434180f9019e0964343854d1bf2154407f8c9323c207ac0f681d509c60a8c15592bf014616c421581950a42008c265839f07b202b480a814502c60c9407282b1164d14869f785208b6303e4365830d10320aec43a457181f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3417782e9021e33340998ce1189a334c0df8e270c0e13ca0dfc23f04b6335c0ab81bf1cda333a139c1bf04e503ee66a827101f51e460938cdc84e30aa456c81071c5103ee68b82710d5a1acc154823f15b238a46668ce51992043c17e8171016243cc665812d19d603ec3c888251cb611842c683e50939345e13887130d5a1acc36482a9047e345c18a830d021e0c046668cc900b602c48798ccb1ad204b47388ce90d0633bc13c8de69ce3015c35890af268509c61388d178d5a1acc15482fd1c5109c668b825b0d0609c434786c905520c540878ccd19ae33a402f80b91bcf11946f34d178d0633ba138c27104f2345a736cfe90f123fdc1394e6b808e0f0a469c6c92529101e20384989027010436588d2880f2084409840691a70e3c4694e698d960aac829905500c647fa6cbc6c91b2d396e3478ce89c9f04a47274e59825e04a472bcceb1c9f01b46654e298d920c3466e4e27a3c647841324e25862a456a70ec32503160c7a227c0c3089e473231ac6bd0c6a0c92701c6c1062e19026fdc57d118602b26edca41145e299a6ebc64f04a9370e3258ad09b7330243258828969315445a44da18aa241fa6bad0290eb200bc35e8b6696eb2dd469448c3813e026c0348065118535a603180650252059a00bc023001e005a68ac6c523210dd62a883749a13119c91c4d05a1ee058a680c06700ca42d2193c06700ca0d4c1934b6780d2019c3204b278ab237d2165c8b105952c5e0f091a3201d1ed63da86fa9567096c1408325031602b2523c70b196928de0338069214511d62b99082888b478c103863c87d30a3c31e43758a0a1312074c40f0c7501b61ba806d09f2039422280e9026d0dd627c8d6081d30fa422280e909f2039435686b108ea35d427983d506e91db64258567a5221a9c2f2447587d2111427c86ad0d6211d41ea84f2891b192c2ea447581d201b41f48445021e13e4356870f0d6235d427984f107e20fd43498dc3199a00dc066847519c212346dc447599d2155438986c906520a3c39690fd1992116c2198c3f1fbe31021f4c44507d203a403684f901ca1ab43588d611aea13cc278848108ea0dd436486cb0e1e188430386010d2613e406386c91b422c9c35981ab061a0d3c82443758e2603149e686ad0d661b2469c837520a2472a23ac4f901ca04da222c0e900da048c66e43e981d206b403643db8da6479499543d7948e2d9c0ef8ab2853f011c84e83c0827717ec2b382d6820b28dc2228b0481f31a9c16340e989f201b4072813300a604ec35686c90d620a7c1eb83db01d203e4083830d1aca2ecc08284ed0aaa0fa41948fdf06862ed21f4ca530d962eb40f086c917661ab4359870f06fe1db43988bb5201e35544418abf063e212c11a8841176103e60838b1c81d313e403680e5027604cc14f83d707b6014c35786ad0d661b2435882cf061a35941f48b59020a13b42aa847501d22d6c70c865106420c7c21c80e10c763eec07c8b5681d31c3c1bf86cb16a6290c35685790e620a9c074876c88eb1b245ac83291fbe0d0c5ad43e989f201b4072813302760a7c1eb83db08ea1ac435684f909da15543648a890d9632140f0810505660b3c6b2830d00a603d41f4832916f20d0c64943e98d621ab427c84ed0d922a2416786af0d661c3c1bf876d0e620c8418f843901c218ec7dd83e91916080468a476d8d96121414182a720b207c4687858d1a0111d615984f900da039409982cf0d9204ec18680f50da61bc444188810fa21f6c16d832926562df4037c4750d9601bc51944758d963b621edc05301ea1b2c35786ad0e1e1b24358897f18fa31dc5a88105020e13b41868bab05661b4c8fa82dd05b607ec41c83291f760dfc24282a7094a2bba1ebc29f09f201b4072813300a603d409d86cb0e1e1b241e383d7020a041c1868d6508ea31f463b8b5117561b4c159876d07b647d416d83291f351db663c88390b8a17ec16e85678ec6217a23accd11a0a11d4365870f0d92161c1fa80cf13ca18841598f99137e0dfc892832916f10f5e27c806d01ca13a4099429f89f201b407281330e1e1c4c2dd81910b82014c09d86cb0d5e1b2408384e9061a359414f86210d1e1a041bf8fbb0516440a14fc4f91a1101be0f08af080db01bc08b806d19a103a60ef8aae80db13e4037806d1ac2140427f8117022635a436586ad0d921ac466e8ccd062a0c440c180e90ace06bc60c8c7715022d440f08cd303e20a7c1ff84ed164e0f5c33785fe87af3d641dbc14d26390a7e0848b510d9631dc54081e107ae0f4c1ea8c79076e1b442e28089186d03a6364806f19ba0c541ba806d09fe045c365856718ee2a045a881e1053d01b608b86c916b203a456c806d19a10a7e66981f1008e07d401481c524960f0a036c35f0d922d643658c851512078466e8cd306da0dd4670806d02a640c4667936f19ad01b666c826d0d961b245ac8c851512078466981f1047e3324059806d053e1db256cc6c91e61159e0d98cd080df01bc3648a1e80df27ac27c85671ac201ba2adc2a715b101be4e881e100de156c50d861513fe13ec1d283e7142e283c2588ce88ab71abc359933726b22204322864d1e6e28744f09119046a1944330831f14420ca48e4406f93a207842ad8a1b0da201bc3548ffa8ab713e46b486af0c2a27fc27d8a170ab628843678d55232a) (ReplayFast.packedGroup 6 0x98a4abc47f12ad259e0338966957741047b4475d8eba293c0ef81e115750bc68cc905c857b0af41784643813e106429d853d1eda1aec32150618d7618ea22cc73108b21cca47ec73f11f9316e11a8a9684af193414b81df04ad2ba65748c5b0c9e2c3a574c64d0c962ba282ac6d50ab23eba3f8c7f106c9288e3628a229fe71b8c1c682df07b9201e34b8ff3100d3f8632580f89283192c7f0483f907e1fcc0cd8fb112821642828c3291de5412e23f841ca08b045c6a0c1151a8140761b2901d201d410e3228cb4a083474c965503b8dda0c3281ccf5d0fa613ca738c19505161e6269ac733098a39c469a502f9e6e4722812c6bd05f5406e63b864518f5404e5f6865317dd4006330847485bf15e416f4e71818e39c2702c17f1c093d9e36a8f668eef1b9c3bb4f0181ae3c026e9c18721a12dae0128b6a834f177c0d341d18bbe0742626c74b1ba511862308c4c9ff71cec887444f8b36113a6bad2191ae93fde154826095b7015456d4da38dc6368a5eec05b17b935760318d5c95cb1d2457241d98e92076234ac7070d2929c623e8a70902f191440b4fef8e8246c274bc395213d2dae0088b6a905719144154b97a7ee2e5a594c64d165103ae08980ea984f19146134e138a9a44a2704c62303ed111e020838f088e0efa702c27b20751e6635b87988f1338143c483e507c63822702ce971c0a0f9c7094feb8a9e12ac1da84529fd31d1c99e4fe78516085a7f0c6c30efa3ee4422869b24ad3f6e81b82669fb31f7c16c4fd3863a49948cc46678cce17fa7e7c34316f93f362bb90d89f8b0aa481b815c9f8701d40654fb39f721bbc35092629f57478c18f4fa791b24e348124fa3a3c625c27d0c74b0aa246047594f9b8aa23e8a7c9c6c323a9374e2a88dd29f2306b492c4e7188f239c27bcc6c50b8a192c7bc92569ef7171492b4e858e8e3a127bbc7470a9e4d027b7c35924f53abe3a48eae9ecf172c32985f89ecb1b1460d4c658d921b7463286c09ec7186c051422980be08a27acc0450781074e11d81d29ad315442e0477188ca1dc217dc2fb05fa0a2c6b44f57851608623f8c7f105b13d4e369932e9e9b0d0c787cf0f278d3d1e2b993449e831b6416c4f3b83c203e2798c57319493cae426843c90ff1b1c381882910fe4d343f9858706c91266230849881f31b1c413870d109e1f6407c4f278c9a079c42587d101f303e42f14e7d9cfa1aec5eb4119809a0462792c3070a1e47b238fcf990e3d3c7679486409e373c1c22d4f199e36059c0a6872702d63c6478e80fc9e43001c95f887d12c93c766b0850925593c6614781931e36059c0a687271e320194881868301953c6e2a685510e4d3c663968193051e12147b6919f00ca43040b392190a9a3ffa0e5c11703953c5e21780d309dd3c563018bce8cf719ec3974f138da23fea787c73f06fa0dec22c87309e0f011419c83c09e0719842ff4f01823e40cc637810c9dfb11cc20e4efb822e072c7ed91a09df3059c01e81649def010c80d4d0980c2342277ac64b0c8e33023bbc50d0eed3bce3308c598dc631625ccc55917313bc62b280fa9ddb10548614d918bb639f26c6cd8b1b22086c6c6425784ae178a775c23504c93ba632586451891127e322849e9dc71b1c7a94ed996ba291455888d916bd3b3632f88cc9d9719948554ebb8d423d1275bc473088610826f9c06908fa47026a6cdf31ace044c6a64eb5a37618f2759c74b22853abe154837a9d2f1e2470a42078d921b7c3a28fb526be0bec1bd820724413a4695a8d929d1b093c83c82c69d130524192825d02c53a1e9d38b509d073ddc9d34e818656289a73fc3a126ed1c8e11a864086df0bb41b7872306b939f620a86409cf74fc463e4e738f8a49ba738c28f238934ee05b8d3a9cdb1c440b54435831610d2734c40f21dd396e22391de9cb3431c1854e278b663dba6f3c057015a008c1ee4d699f8a084a69dc26f0ee9345e1fa917321b60e6431d4ccf8b9a17c2412c38d104932660648c98912320244484c9985064002626c3e121592bae0c7924094230e5c1ee47fb82e609b43fd49df846a07dc23e8d3a912317dc1c1846f079d21ee4489039027d20961f884928f47289c8c493b28f231cec05684ef20c243623c4ce0b07c23882303cc99236a140427d8a168aeb278c1e6c64f142109ce326864b15d509c632589de841b13fc63b41bf9e662f220cfc5c50bf505be2ba80fa828f2eec57b40fb8a9a051a069c73b18dd01c62a9845280630aa40188ad919a2396466e4031855200c41678e288063065c154823f01f609c456c8e29199a00c40988ccb05d243cc43d8ce119921e2412d825f1fee335c1398cd280630aa456c810f04e233343478ce91c5206fc07d80550d5a1acc15582a3025a0bec01886071c4e084c069802908ba14341ee40318d5a1acc13882a91c5206fc56c812d05f6043c666868f19d203ec02a82ab19ca11840698e27041a00c402190f0806303ec1548e291c4e33243478ce9017209c466681bf00aa065c11f8cd304ca00c430a8791032639a423e8ce7085a0c6c038816f199d034e0b880b900c6096c0ab8cd7199e017c0698fe9079a1e2c13a87a319de067c7b6858919d91e46389870f0d921ac42de90cc84e306fc154879115b106fe0df819705522b641388138837f03ec0cb86cb0d5a1b2435882a9062a)) (q (ReplayFast.packedGroup 6 0x3fec4a880ad06363e52199c0070665185e00386db0ad2141c30b48c98662446245ec0070e7a2b8a3e2c64d1b85158e330873b20e21cbc35b86b50a720c6c4a844b38c96191460943338ac613243718ef10965050e330856302860ccc83886b712a20c6c5ea4513800e02048c284050e422c6c0b442858a2606b41424441916e1c540038da30dc61cec3308ef30e5e1f140c98693096a11048cf90c2916f001c8fd86610e761ab435780311ff61cbc4a88b9f0d26064c14390468fa72fd431047c5800e0aac31089bf1f8e2fd43e5847d1a0d1dfe33088a28ee312c439d8f4f0102437c018930323d243e237eccb514d51be6003873b09c6440c92946f38c263072157c2af0c6703040b340a5a18602944a8461d8ba62fd46348f5d083a00a49cc45338d6e1f4c29990c48c2f34d445145ab8da24cba2d2c4150e0116560038bd702a244f420a831b1e3a18fc7b684b500e626b22c8c235152a1c8a2b9c639064904e609c87031845144635f87008897121483a44378e764002205c00720f22e3401543338a92158c35d86b50a6e18cc0a14331800e3ca209cd3f70271090e33888cc8287158c8cb41398e0e305a099d05106c503ce1aa86790e6102962ec8bca814315cc2d240578692090a02ac007135e449c118907880a71c1c7a5401b800e020489d82a30556154c8c281691c0e128c86f840f08fa07da003d0a3000d00261c18008800f001c47240198c96175a006c5551899001e6e8800d000e006c20581ab11c21f14003805700a6143409984f302b21afc7bf400d9192003420587c5021e0c44003805500a60aec19e8300801b102c00d87130e22006400680a5021e03cc95990890a9a02844cc8915021e014c006801901e6353427c8007125a3ccc44187d1274e240430d8fc4814b04e446440a1800e0294050928d0afa42aa09cc007035604e2025c21b19a900766c98df50b1237c200dc40b003600740258d511259012e00380a50142012c2be814d263a24b2025c43712590076003801b03562324025801b032e102c4bd89990de613fc4458843000e267c1a1801c80972664205897b0036001c0d588c907be1bcc27f888111163cdc421844b0dae1c5c00381ab032e25ec05280a100aa014c02585550afa16447d785950286053445b854706520cc4199879f0ee20c8474586b306f1112e205897b0036065c00381ab119213fc379888b1086459c89b8974886f001c02b805500a642ac375915d06da112a09bcf5b0b210076003873f0dc622f439989750aaa459200dc019001a006c00e80f306224acc464401d800e102c470873f0a1a358438a401b8816001c00d899711c1006e003840b00360ff46b0878d1ce5006e006801901e6001c006801b0e9244ac0fa801d11ba334c38a401d800e1d2402a82a91bfa2df400e84371b1a1c543288329026e01b42d5440b881612dc2a78505207510de02a8d471a92086c6a5440b800e06cc21b413780a633340888cca803b3f3c003c137003a408400340938a92451a003c0070816144400e813701422b646d986fd1bca1dfc049440b803a102c00392ad0c2e144400e80a100a64b2456c83770c3a086c968461d80a64b3a003c01b000e003447a81f48817001c30b801d026e014c00d861d0816411437c461d8126185c288805500a636345fe811517f6086c6b1440ba1ee187418a40938126001c347861b2012153c2054093800e185c4bd809309fe187c4cc40939286185c4bd819b0142007404981bb1b3d001e00e80070142024c47f81bb12b6367c00e92c691ff154409b801d22de0c5230bc617003a187c9fd48f58c3a185a476c3290379238e28b841c8c2f007418a81368a23144430b88f48df3014c6af81131a89185e30f91c68a2304dc3768315003b144400e86170df11bf602a821b1b8d1be66a888e08c2f2d24288c00711c6244c28881e112ba183400e82bb003a001c47189130a2207844ae86cb03aa0154029861706520c0435a87c5251e17c230bc137003a0c1c00388e312be244c28881e112ba077447f8d5112ca3c84328865318b62582288c137003a244c18392bf000e238c02b80550a221ba4306895d148e4fe44b0865f214d14463108d51014500760038d5b125614444b18913000e238c09b86fd0df21bfc4a1800700ae014c00e800d259646bc27985550c2e15a479e8965167a07540f0931312b9175e38385d691c31f1402b80530a1a2384476503b8c36102a6add06b026d144681d8137a15a232428890af1ba2015c02a80530a1a04dc07289150f8a13cc3cc892d0da6356a857d0a3133114466e88511215d04e6029850d027142be02981ad027142b60878dd100a6006400680f31a9a14148cd50ab80ae0154029879922b9429e2e9860aa147187c6e850a19b921aec89e49d7835e275a84fc6bf20f2427611d8324a13301149884f61846a452419186b30d7a0aec0c987151ec244627a6c3431e463d3209bc053026d242e8f1890aa1231b94848435b86b6034a78bcf17085e3162848c02f07af0d4c7fd4105820a0f5a703c0651c0d423e38787130b6d415e38783809c67016c0308e328a6714cc23e87d2910f415c443432d90ea0cb2840c6c120f3134483c507f835a15440b25079899e00aa69ac73d1a6911fe391847f223141ce01f81f4a0cb12f434950418bb608cc31e4f69846a) (q (ReplayFast.packedGroup 6 0x1b4c37788831096210437d88630c8a22043ed87d10e0a4bdc99682268f771c148bc47578eae2faa3adcd9701f91d5e2e386450da61d56530906d165516065178ddb03be2aaa28ec5151a3d09d62a8906a844f00e488685c70e0a1b4c159922303b626245ec838501a21d5c3aa87bb0eb614742c0910104ea089a6a4c57b1a911ed632287b49627050c61147b59626171c3da90ab83aa0e8465050a78a8e3d4a835c6e320d5362e1a88d8a98871b8c6214055a47a0152832c74720c93aee34c8eba9f371d2c7cd42858aa20a12851c54d22c10b7e37182de9ba7031c6e94b6b804e2daa719c05d1c65427e382911c840f0c141034d0980a234225ccc54317312a560318a9483b335d40ec4e8985863a2224fc705093d3aee3848eba8ff702dc3fd41b18a0a06c2352c5450d49420636393549e47420457b4e978dba3a5a4bdcf2312f5420e2e386fb108237841d081d51682328681e8ca10e41420656984fb15dd32569838c949f430e945074b97972e3e84604492b8a022882494c92918ed22e61ab8355125510be45c8579085d304e1888505182541e608982dca0e72a042a38a72a0e3053482e425f84be462a835c505188541a65d584ff13e51f961b087e48323010c0b140e38d761af435a80e30322063c39950598af6420a829c6d30da22f12656d30b195941463258c3ca09b053c826853b0d7e295a826c14f0a79411e48982591c3941161888da3088202540d7895e98b31cec63784ef18b140ee61c854518d90f461e8848681a70d5c06941b98e5a06e2810ce5118ed08361068a18826b04d45a850159756151c5ce5001804e132c75c4aeb834a2bac1bf4b7f96fe2bc43248c828de70aa43794ff1885e19f27f0d3c501453f4e06182629f971f3c3ed8f849f7f2ea42a28b9c9f43151460b4f6d8a0228624e7cf6d139d04ae095812d06f93e662a28aec9eff00fc021816a98af0d643378c569edb14045354f65832615f275ad1e31d693d6e8a581f69e9b1bb40514f4b896a128c0564f3d81ca3a2a794c64708064c9a790c65118ad317e325864518bd3a2e7458d5294c7192c5314991857626422a4c5490e2926467d5904886eb12dc1ba41b7836e264278ec8dd277105be264816e9e2f28d45224f13812a02642be4f11894e12ec0564f0f92ea02b4617c9131f850496097812505f9303e1a78351015912ce60784b3185d3c2e130907304c53bbe25480ac981f12cc3238c0e936f1b3c2a18559136d3b2e0c980ac9d17446c9504e73a41e12142ff40578606015a621c5690e7a310a72ac3531aa5394e242855a9ca3151c61c4e078e063f2a6fdc7030e0a33026f9c3470159379694090691395168e26585a28a27154c2894dd18e8e12c42a785c09033191440c4dc38102154c0b349238ab2248a6dcc74b03660dfa6cfc74b2465304e0d9921918263132006c00d1fbd36361318f7520e5362e15d818d0641358e36292028bfb0e5c2fe4d618d064cea6adc1df26b135461598f128f8b1b8c39d87c49a9b1b8c8894d4b86523652315c84910aa18aa621cc430e5d35262bc80ac97f72fec6c54ae595ca34d669a842d0852394269acf090866394a572ce551e2210c4785467b8dc615e433d49fba656488c0ea80e5230a4d9c89d4935926a2d5a45ec18f09ed1dc60c593d883731cfc2b78425037213ba3b2c3431e4625840d28b7d17811096156873f08491bf63448eee8de70d0c791873f277211066d18ae4884b2374277876486673134212856f11c1050e39d8c1b06661b245358143166e07847a7813913f63f8460441438666050c27c86db0e4a1b244aa8551211610962a888bc8667306c6108b370dfa306c6108b3706661cec326864515a6110460f43339812192c37e41438e76050c3648f4f0666050c60d8f65027227ec604864b0efa21145358d350de50cce69e81439eca306c6108d491106050c212813913f636e20a1cc1b1842352444289551eca1dc44aa8c090286175c1998c169a933ccc7df8b9316c230726a3c6c91afd34e6328843c9a6b45fc692c1e1166d001e003909e92cf001c4b34d07800e420264cc0071e99310e0038d34865b001c1964459800e1162321c0070c850af600382bc85e3001c1784c13800e3e825ffc0071e1d2ff60038fd297ab001c78e4b8d800e37ca5bdc00724cd149600385248b47001c2d1471f800e1c7a58dc0071d952b960038f1695c7001c7f84ac9800e2dea559c00719311e460038790952b001c559455b800e156a52dc0071bf506c600381b0933f001c8bb4999800e2ffa4cbc007188525ee00393f4854f001c153442f800e10ba277c00709dd0cbe003832e8203001c0804975800e40524b2c00714b5258e0038ac88747001c1d14629800e18a24b0c00715c90666003819892bf001c692495d800e46624adc00727a5076600381d89287001c8e1492d800e467a495c007236d24560038d389227001c8294901800e43f247fc007223d23d6003904c91cb001c7b648e1800e416246ec0071f3102b600380ac8057001c0154425800e1b8c3928da30e763d3c9fb85530d661abc3ac890f015a12d403b8fc108ae0e3c21283c11ff6254418d90988f8b198411a87c4919b215c21e47c5814a1cba0a1c73b09661f143308143046a446405286b50e5d1dc600383331ff21dc435986ad0d5e069c487872509c6) (ReplayFast.packedGroup 6 0xa2606d8c3d00720c7406d86ed051213144ed4289863a00e406d86d30de2220c3e8828920fe1b4c37888850d86175c0a68c70863b148401c80db04161b4c37888830fa20a2444087db16ae148c15989b50c1a32cc54c831d1f3e32e2291c5210072036c10586d30de2220c3e8828911023cdc3768995063a34d464892ff18e1148606d8c3d01b631ec06d89db0a8e1b4c99793dd27ee292a1cec54d029a0e72105cbef01b71bb406d84ab041513ae0fb84c918c1082e01c80db09d6036c10586d30de222343fc88830fa227ec5a986450de2220c431884b0b8e465485588408a371bb4255420b8416036c01c84eb84ea00ba105c6ed0416036c255c55312c9082e06d80390da609d4378888317d6218c42586ed0f6a1bec73f820a84eb142413a41db8b96194c21e40db8956036c0ed80390e8e1b4c37888811e6e221428481ad0aa247bc62185bb0aaa157c69486c318ea34842eb8c40898b1b2c6d08b490145036e06d84ab83b61bb42a88fe103b62d2401c40db83b600e498687050aa206b428487470b76157c06d8f52844f0e945e941db8072043c0ed82270da61bc444286ed0d8630dc32385d71a6a31aa113c039021e089c0ed84fb0956186c60444ab8e0a191c85341db8e0a12ac9858f53026a076c63b44ab8e0a34847a9813503b63942113c227005d0ed67888f0e844f00e41138f3311061f4438286d30dda186c7f080a30a823ee43238b4107b6488c0ea80e524220c72113c7051a423d4c09a822720410c766d180d30dc61c9418781ed03d61b2c4898975015a040403a85cf2776058c18e8262861f4844489904f015909d60d68dd0807300e45d8803904ea2872144c52316ad09d637784ff0a0200e427c8bef183e265463d82750aa232441958521032e402201cc289007227ca144c6ef0a0200e43768b8520d22e4c144830f0c92191c55f8b9d096e3dca187c93104ea2ed47c9830f0c222eba187d00f11023cdc44188630ca64c949c1887d0802146c83d92f2851300e43779069126209d45da8bad0c8a3e4c5d68b1d148e294a01cc039005e4e441448a1903b627aa144c6ef0a0200e427c86ed005e1544187828912aa310c05142898eae1bbc01c86d30de2220479b802f0aa20c3c26286490e0a4cbc2a886d30de222043ed88830fa21bbc27c8289003e310c27583b509563fac7be83fe89d713ac6cc922302262b2a262c4f91dfe24146218af92502194c3088af2861f00e437786d30a020c3c5698c1b1c82273a187c6ef0da600e43ab8b7f005e154438284f9265e0c3c3c284ab098a1bbc36986f1111a1fe444187d1034e321c5a99247022e488a3c2cb47094a13ae5a0854505122d3a187cbbb15e2069c14482c59f322b720edc6d30de2220c3e8922307b622043ed82b317b2076a01cc03913d6273401c86d30de2220c3e8922305664cac44087db17b2076c50c86cb01fa0b120edc0350de2220c43187050d86171c886919503b621e406883850f0a4682162c9eb0da61bc444687f911061f4438289fb141e191c7a98547142d00e601c86cb0dde273436986f1110a220c3e888810fb622343fc80fd09fe1b0c5a8922313f6044c2758acb0c8e175c63f93f718d500e637789cd0dda0c3c01c85010da61bc444187d1058a2cdc07e806d24450b162a8801f0da61bc44408f371106218c1628b53051209d432285c7232a3d145a78b5b074207546948ca10aaa2d0470480fd0806346a162c6d30de222343fc88810fb6220c3e88705244627ec0898d2115963d4c14482751b3100e627f86d30de222343fc88830fa21c14361820d16a2406c4be89790b8e46547a282b3244627ec7a9803903b621e407384eb0a8a0b124e6c9f90eaf1bbc27f86d314c22cac5f4908d27222faa377c75717621d5c50e89cd0da61bbc44187d10eae2d5c57a93a7150d27a654e93a7161927363ab89cd16ad276e8288c82939b273436986ef111a1fe4445884311061f443ab89fb13b64e4430d8c7b183e46a461e49db8da61bbc44187d10eae320c3dd8a86939b1d5c5f747bb83c24caa3abc7570f7627344f489db14a22e2c4fa49e98eae1eec4e687050dda27a44fa93911d6245e432389f10aa637924f4cb3113d129463248b148f771eec3ab8a5117171b2c1224a5194a21bd44418889109640445c58aa910822b0c14b82229717296451684a5147d29465288b1916622e2a3ddcd971a721bd444588430eae1bb49c88eb10f76191c5d5819b0b2e12245ce8f738aa649a47f047bb8dda1d5c6cb93910f763ac62a090151bcb3f8425692689b2f1d5c5298bad16622c7269cc757170934d62a689649663171c32281e1113528be7b981f68eaf1d5c9c886ed06261d5c30d81ee9313080459849658c363f823adc40512ca437a3abc75b16a61d6c3ab86d30dde22343fc88811e6e220c3e886ed131200bc3a38a2f09623794643921d123a09d43104a2f8da61c1498c8b4725ed262638289fb145e26245a3c289207528be3829021131334849d2475b83a21d5c11386d30dde220c425864510c61bb41899083166e290c4c485050eb5262636986ef1106218c3da89eb026a2d4436986ef1106212c43187b50df6222c421888910b6066c88285970aaa171c89b81f713122d0c8b38b4d0dc61cec30a872f1a722d1a4c4c3a1085234d48808eb100ea089497581ba844f)))) (q (q (ReplayFast.packedGroup 6 0x35b41688231045a162c2908525272a170c4db84ff141d170e624914f14e914964258c7b229e2a02290c74920520aa480788830fa2212c36786ed0356346c5be8521153a0ca41a0887d0ca21a4c78890970c4214942e18fba8a4b41b48ee85e087a306dc0ae807b077a00347fb82a90e920e3c6b682d1046208b478283d1041a31dc80788811e6e26dc63643d18e9240a415486ed0356346c5be852106520d044b18fdf10fa15543288101004e0f641e885250c412e8e391847f08392a76322864b14f21eec5d14a4f86060cf47574669949e2d6a1a3c1b30e960aa454e8d2f16fa0c441a28347061e188433484a90d25293e0db8a4f201e220c4258889055228cc5ab88190ca62d5430a8b411bc22cda4dbcc33266626da519ca33036d00367fb82a9001a36e41948287068e3f7c187855509524542557c6510f912a762a89219036612dc5be9023077a23946fe4a4f871e2d4a006c55103661bb47fb8b7d1a5e0ca418d831113720032519c2a905a123c675d8a9d265d06de4788c13036d23c60db838f11e235545198d57149d23c65578a33201e220c42588f111b232a20dbc38f190e06dc1c789791f260edc81d4b458dda18820dbc38f18b20e3c0db8c13179106de1c781b71ad6403c44187d11b42403c44187d11ad62bc46908b44836f06dc1c78c59951628ce5418a331aaa290a5e4cb77179232ac58841b7836e0e3c6438c1395f212945ad48f190963c9c47841b7871e403c441884b18b2369c6aa88f10aa21bb40db8c1291e32d044788b369b4f403c44187d1175a4e9c5a94c59a01e220c3e88af118b2293e65a8aae947b28f455084a5149d2d165a293a71741368662c8f929b3f09bc66f4d9983be07845574d978dda27946aa8f229b0f0dfc909837a9adb0534709929b0aaa1acc8a08fde9ad7408452381349aaf0e3c4bc4c598c9a31643258d569aa307846a84d578f762ab25f2c84b1fbe2f926a1c28f06fd24c620c81f68aeb23744b1837a879b0194034853a84e315d41e68270871f183430d838f1e9a24c43768d43062a242a1ebc6e507ad29263288a4892171b941a9890b2751350e1a989908a6714cc31d4d1b860606ac1c04c618d764092498c61b071e3d3449886830bfd134e2de84d30b81139e2738d4292631bb449882670d961d2468d8f6292633184498802e99430c0c6cf438f99420e3c01c8d398de634d2650cca118c200ba650cd35126232846674d358dda3d8a690c64f1f2531863768c609a3742247e74c618d9636847b1438f8dda17346678f630e760e3a498c6ed0b9a333c36587491ec64a6c3308c610c7637f498a8930871f198431d838f179932e60fb923a92630d0c4984a978cc22a5a37ec3431de510963a584250ae215bc37e4cb3831a02b2655c1dd07b53286330873b08ea3282611c0a921c924ae4958c2299434514630869305c249f2630c6811eaa451262cc64b0c9a2af25f2cc8d190e2a2c46c8af8977701d47fa44e58dca4374272830092771a0c49d4b8b9cda058c18d873096ff11e423b873487a33c441e8493b8d02032c277472b881e02b2128c2511276289a315c62b10811be6395872d0df12dbe7ba90e08cef19e433b80ac96cb151c56e425f807e097a5a3d30916dd2cc60ef8954919b171c43988cc962b0d2c1a68f111bf9073e10a80e1039e254217ec2fd1bc52c061d18f6a95eb132496d428b92ca3082144c28b18b1086610c8f5705112b9e31e863f0bb21072272c4cd09ca1ee43994ae1a292055c7754931883a2f944984ac58ad214247c449f5963618f2139c27313e90cde19b8b66957f00ac20d8bd4953b1a6c4aa45f98b8a17e219bc6bb066d2a66325870c94a3192c3268ae094974e0c3298873114927ee9848b6493eb31743278b1093e71c0c3838caa93e3192c3268ac493d31b146d349db81ba41740c78320939f0c7c70e835c939b1a647d949b5829a1534267841b0a7926c605592dc8d6f323c645865319250e7e35b86b5073d26567ff84f48e3b1b5c38e8fd9114d25f660d8d87190925e64bc864b0c9a2b724b2c965190925e6578864f187125961d28c3e879b19341e649558d8a4b9249bc7191bed24c633b87348f831b8c33b87c0920b1ae435f819311790cb65b3832c907b104c32046e78832439a27bc4f107ee13da305ca810ab229fa292c6e70a4a182a2d1c83d0b4600aa3dac9371aad1ec677f8af68f2f009c1e047858aa60eea3abc15f06fd1bbe2e885f08b77038478a8a968a4735ac4d88d6c877f011c1df41c19c1a070470b4521a03246741bf451b87761e22262c3bb19b50e266e28dbf07c2370217ecddd07c2377a105d24305f9046e3d8822281b71e5c08d40cf91fe3be201cc0db1762033c01c820b0dda1312105c039019e09d401c80db019e082c28481ad1f7e15042af87470b750a261468730819f033c144870b01b62eb458e8cb514a50c7685586fa8513082c067c51b019d082e06d8705175a2c743228f3b14a5033e06d9015019e1c1406d8b9d0c8e036c99786d12645033e06d901501b6082c38286ed0d861df444286f122f21b440678615175d082e32286471741036e14493910416036c01c8b5705120acc369838901ca1bc444187d1110a06b495089e90d8612940d38ae716024ffc2eb4289805e082e06d86d304161bc4441888d0fa21fe414489fb16ad) (ReplayFast.packedGroup 6 0x443cb4b65a4ea10725a4c09721752c167f38bcf0f29265e0288dec8d131a244cb4a639202099a51ed1e324860c7a2e8c5d103d617c251ac2bf21c527e67a5845693b31b1c5a941d38386074a4e4c6c514c5242e5b0890a912b0e8469f47e38a8629fa3bbc1e127f11cae78b8a3503be2ac225ac4fd13f1065625a89c903c22762085c10b030e06548ae420785760cf4103460b83561caa304c5d9157516065b28aee8a3b0aec1a99110896b079c44a42f7820e17fc1a487e305ee06543048c4a89471bb44f2877716a9104e0648eee8717103c6074347868e069a1b3c5df0b010c4e858845685a708cc20541ff899600aa0f7c2312511074e8dd91e10d25003e007802307820d9a0d1c73b0cc247a47fd872f03263d2a079c0370072154c07980811ed200c415190c91b122a5435e911881e71bb401b803901e612c425684a3096a074c00b855303460c4c0ff81ee83a7074c6bf41ef895a12c428e908a834712d425885530d02422c357878d0346112a0e9cef30d6622e2079c03700721bb42ef80f30e8e487418681f101fa0e2c35986af11a60ecc3bf89db139e33d40708d1303a634641698aa9147e079c51641d393620d7452b8b7a81e700dc376830d03a603cc2ba81ee81e7074c01b803901e62dfc1d88615006e005c01c85c9068e15d430543b188260ec4038460b8bbe07c43768037061a0ca46188fe7234e453451e860b1141074e2ef86ed006e00e40798017160a188401b803901e6005c5828b7f03a52c162e987cb0cbe2fd43c68b23081e25d20e9c5df03e200dc00b8039074e04042e4895d1fce074a157c6ed0bbe1882079c5530e7647a46bf912d1de61abc86b895101e60c6c157478d8aa61e321c5c7471f2206b45a4921d0aa603f40e2872b160a1acc357838b00ee295c58d4b8f8aa601f47154b7f8aa601f470f4b31816242a258ac22f24952c162a98f6b08b643a42098f58953b05241924a759e620d1a2d2cbe70a862fa21a3c5a50d760d1a3c6c72b038a0e2a257c89916a1102e2a6814b08150e9e20983b10bb24ec21b9c4af1f810dc62a9873f225a32620e2c14901de05920dcd2070e7e44b43c686b301d31cfc1a1890f074e4f1c7298730806f00dc2a980e9037229d41b98371249644ec7a7831b038a3bdc8784a75837206ac07486ed06223aba0dcc037037203a24afc33921664b7a0dcc0810aa6059c1548b7d0636492a074c1b901d200ba3a8c1e116ad0e2e1c5863d047600aa395c0f1147115d63768147094a15c64f584ff16a1112e31e863b16461caa1a3c553082a3724652814d209a112a074c0370dda1d247c78b67068e06940d581af06222c6c0748574868f1d247c78b67068e0cfc1a08f4b0ae201dc15680ca8ae30d045b38963163603a21a3c55322661acc3a48d8706420ab40a287491f1e2d9c58d80e90e3d06e690c81b3006e154c2ef84b11ba23ddc27c895f03721bd43a88882837315c42b681b9068d257e0408b7d1e3237f23a8c1d103661d2c7bb85530e2a1acc52b82750aaa48640d986ed06223acc4af832918d22f92199c75105420cca4ffc02920dd21ae22889628ea306cc47e4007829a15348938ef9000d172653a832e8a4b037408682c3064107fe3768d97224900de2ef803703fb1bcc4bd40378e921bb42ef8b05055227fc0068d8703aa0ca458a80370a4a2d6a01bc6cf201e21f47ef8883110211c442587d10fb621045438b5717622a741598f1f253e4d647a285e917b20b6c0ff81fd006e03342e4865910d6264c3a84b158dda2c1415487491b0e00342ef922b0aa206cc7bf8fc500ea2c542548962962b37f4472915093ff177c582922b05521d24376800d1b0e27fc58a86211662198c4b14b31a45637f42538962962b08d42284b058bbe25ee0f8800c8ecb193459846778d8a19340f38f3e80ff08d4775807f00f21d94031895d12f6387445c8677081e18fa1dec23505a23bac3b2806300fe25744bd89b10779170e11a87650f92444419190c90b852ade25887470cbe1a4c0188ff8952b08d44e74a75847625ea524c555214106067fb818102b916566198a492499164620a87230b221aec2ca4a33846a444423f919312c5288651a85d4941f45fc817884893ff1f2c11a81f093f71cec8f449cd8582074a299c6bb0a65250615d894092c3050c60a4941a2223edc16848dd8be6188244dc3290f9120f627d883c90ab313c3278b04907b192c4a083a513991cf67d089fe8ae31cf42b847c18bbe27ea0e9c5db03a51d962ec883c8cd31c14794461d8cbe1872321c66d12c10cce90c833288170f3420545e18132190a2e1c06517f90ef60608a9482571cfc3e040ff9f3604ac07f42538dc648fa006c00d04a639cc2ff8f030eca483a129c38f001a1cfc3768253055240a41de8d87069a0d2c2778791162a1b84310425384a600bc37e800c84a7094c00641818e7e0d0c1168b7d030224043368b7f1bf90d1e46e8598836f19c4451400d836e28cc0068669071e0d1c292ca8b1882078477a8c910b8e210444d8f4510921b4c42a8bb5076e461c19e82bb044a2adc3178a2109fe2e3a1a3c00d071e321a0dbc1b7071e1bb490c81b31fee0d1c6978b7d063615444eb89b912c63e6c23b8c4c8a430cf418843d1a0764cba006c3d1036e3fdc1de8669001a0aa43a4900f11023cdc441884b071e)) (q (ReplayFast.packedGroup 6 0xefe1598fcb2445088e310868f04450a8606b90b2831310cc24b8188844717bc8a641b987ee137c26a85fc826b0fec1df4107820e0a8409a410789164f0473d81b90b4a041c11184ae89170a9409a43b789f21bb47a385e91ae5088e0ee8297076e1bc434f93b30faa404411143b783ba1d0c4464135820e41cc1db81dd02690ede09a810703721eac839858b0e160edc80a8251857605346a983250652089412843b7820e06e43d59073052e162c38593a721361f5419487c3029a2dcc19141b9876e06e4150c107047e1f9a0dcd3c10a8206e47c68e7a837312bc08381dd047e0f6c05a91ce820f15c40838e7b091612ac3ac8928820f16040838541037205342a088c3091616040838dc313ae16fc34582a1045a492a345cb8d11ea437a2dfc541225d15c608385411f19122e08383b78a8245bc245858b076e00dc80a9021071e07541ed8134820f211c2c081070916162c2b88e551aa62a8c1948fdf0aaa449c2df88ae8bd313e47a386f70c0d15c6083858b108e122c2c085410072128e0a6868a820f211c2c0886d020e39ec5f884a317662d6453a814d22c621bc64744a3908e041c2c08bf10fda21b2083c5e9108e1604436808109561504079922b020e128c0ea913b006215c43acc70b0eb1128e38585d509462262083c70b020e12bc65a87e2820f12ac91580810a82041c0ea913b006215c6189840d02de244a083c70b0baa4d64083857089471bd47a184a28bd3211c2c0886d0bd203cc5d98bf11cf621b453a814d22c62d6465b886f9b8603944158197244607543e8913b0fe6263a2f4c8470b0221b42f487ed17e117a642385810bd221b23acc4af196a4f022f4c2bb1a0217a4116823110de35fc9d5890f006205247a58759227521be2f482350102150443781d522760aac018831303ee312452b847d125921be38585d516a117a6385903d064a07540a685d5095d128e38585e9112a24d2083c4c9020e128a436c4ab17d6321443684ab1252053472a8d531b86321c1948197203921b62558c85125229d401c47ed96b2122c73d814d22c6354c6e180e50652065c1b287f30fa20b343f4c1e1151116068d987e70b01184630880a28fcf29d401747ab93062fa23accb8f0eb50b4e133826100f60b4a3a1c2970f6e088a38fc34d18dd12ae30c84aa8d173d8489b467791a243248588b8f1191196e35e8ef3062e254232cc2310476069a2dfc9df135d146e1168262833306645bf875a82a3054455f445d8c9e1b1c3be43358d961282180c02f16fa0554899427b8e061eaa0ecc7430b72423c96a8f3903b209ec17584f484f71d0c84785b903b23ce436d827a85cf146c0a1427b89da13d4266907c84f318640a142778db21b545e841d9892647b436e8027099613c4091818305ce04320bcc4771d9505ce36289d8817323940318f18816b00bc016d187005a18dc31c8d23157207c47818749047208ec11282bb0eb24c7419e82070c460d7c16783b7028a02d422e8b9f08f611f42078473052600348a889f3147639ec05c81d902e63b9c77281791d5907667518ed51da605e62c48b6d161219dc657417384f605e443687e9066a38140b98eaa82f309ec32d86590e3217cc76e8a3d0bee3b1205cd1d702aa343489940b58e3e02c60d780ac805b1d2415d8759263a0cf40a2802d0cc63c7458d402da30e08ec15d8bf5147a0cf43a4931d02920edc6918ab903e23c0c1128759040e188c1af82cf0c761abc35a8f8f06621c5407e8301001a00b40ad815903b2055451d8ae908ba0dfc0588ec71dc23b5c7218ead009e09dc0308b0e81630a4c22e89f30b161a141af8b2101723af471e8ea31da2013c13c80b1016a3b540ba91d10ece3cfc34540b58b7e13a43108ed3016a3b3a05cc35f04f602e419a8e0502e63aac71a8ea70b7e13a43108ea91d4a02d61ef80b4817309ec22e87e70fda1fac7a4886f0cb6196438c80b91d8238ec7628ea102f216fc2168ec2817309ec22e804f0bee3b6c03080b91d5613a475240b982e61de405c80b10d1e38fa590ce771cf239d46938e6f04f601840278b0f82e602c48764ab99e06081c7b14a3b94762c3c59092ef15712c3e54f8b21161d2c064d68b011e2516c63a185b099231c349cb932e90e31b5c16c901f10e1087610093a7052e087230bc5510c2d28ce11a82a9007f3fdc7b48f0b11a227fc01f81c90582071c5ea847f14664a2a634c9ff174518b6194862d1e1531666d98c4f9b620f946d74c4d8c323d8a624c321222210e40fb476f80a20184233877489331dbc24c4c33820a066c1b3c3671bb62cbc0ee8acc982b13cc27a84c91e25304e578936916a524d62ea893497fb00dc01c47d39bde37d428f8d7c83e707c430d909317fa00bc6098c1503e6028c2f68fe10e7619841a1863b0a9a3f4477e841d05c247a20f9cc150636304c5fe802f212607cc00a8043007e3bdc85181630e2230cc77e87d2986730cc86b86929867197c3104c1597fa00bc84981f11de6028a609c1f10aa6424c7f04bfd8aa2424c7f081f090ab294442a4be59dee07ca5f0c96306412f3e8a98a749793053494d8bb58d660c92334c5450cd12e8677890708b2b220c440882f1e6e165224cc3e1093103b662e8ba106562f82075c0ed176a03ac08b8d5e976b35046a24251852e09425bdd2111535225e80b88968f2f) (q (ReplayFast.packedGroup 6 0x1d0436481a7141204e47668715140e15042e282a513fa192c4aa4207840e094647989ea840f177c0a18a0d034e2824462900f1106212c3e889eb1aaa0f6c4ee848d058e27bc11a89fd0d4e0ac470e843f0bca3d2c81641db8c32306a0d3c1a711e2243c0a18a0d0ca609420d3c1db140623c43a086c90e2a15044878143141a069c4fb8c1b0c8a1b1409c849f1052224c11288a5250227bc15d8325027a1c6c8ba8a0083b723c43a086c90e2a15044878c1b0c46024c7fc854b1a29069e48781a70552306c47889d1040e27bc4668250834f243c60d8143141a274447889dd034e081c4f781db04a3184c50341a793a2243c3d589dd183619140a18a0d0c4627dc2c589ef034e09444fe8a010a96151468a490f8c3223c647889ea91e707844e848f1941623c447981390286306c50681f98c8a07e2479ca0b0272183450386d1265e191c25589fc91e315047f08a0b1836291c4e848e58c96151c79d48c9909607842b348c38dfa00ba3acc7591eb5162e36b858a8217061408548c18ba6182244cc6b511311da615f8768917711f449848b996ce27d244ac5451129125e06384968ce719cc73446f98ade1be244cc6af18c103fe3a580fe912b191c5c147b187be1ec2321cc6f0c8522262838f9b0aa21b2484548778d863242437d39118350e4611a86b307222a52436cb07178520e63798c4c9057303c4474817820e1df2400c1071fa91fb61558d488fc7191c41447c38c8e485a0edc8d922fa076a3d7c1071f25146e151851a88973d3c357844a8f5728140ef89dc8237078414b8f2702351d763e887ba84170c541054759829e28ba380c7391a060d4c272c2bb09c9199601680368b5b03847eb82608b3b13d45df86011001152e5008a09080627f229bc2bb062513ae36a92a4881b0b845cf43cd8b5a167474243138dd625c20a7c14f0e8e0c4c3f3414f86260f340a7840c89bf2aa451f8a2d03ce2962150c75d15422c440ee8b76824304841504337947634320cac19509bd054638a86b3063d053e2a58415066e39f46c88eed0c8218fc0a8814f0d76199458d8f4b0a6e01cc580440d829a2ed412243cd8a960f3420a8313081a1c543599255046e07dc52b8b02881b14d40fb43cd8a961032189c3cd0a960c4c206c7150d621c02189c70f079a152c39d87471186020418943cd879a103429a80690a9612ac0408dc3030e244c89d8ef7206d0f362a583cd0b2213aa189c54b209a26b4189851b1e951cde0a6854d1b124eac460873b0d6600c47e68e13037a22e44798bbb0d25144628883248def08b40cc46a383aa18aa34fc2630d170c6c0b3467d8f2e04322adcc6f0ab51926116833f064517f6328862a8b7f08046dd45a59b46244a1dbc07b04c50e2e45d8df6860b2d44165c2cb060a31da165c3b71502078416582f90d92041c3a0838b0b4a31ec40b88410d522124416871527564be409e852f0bf9169616585a50a3a2bba1c5c2f91832184c63c87410d92041c63f87031ef216fa165ca810b4a2bbc17c8bab07161d143248839060a31dc5a881e105520b2c13080e11b4909fe797827f04c1192630982f887170be4309830518ee2eac540838b0fba1f443dd8b5087170c1463b8be917562d442d28aef150231e415981e110560e2c7cf8c7b065231fc32d9110871731e441c8f40860b186417c42cb98f20be42d28aef05960dfc1c08b5106520c241828bab0db220e415982d90fba1d8c3e888ad253e03941a18e8918fe1ee48e486510ca631ec30f86ff0c124462165c2cb040e0be2165cc7915022eac40a86d910720e2c50b8dbb16a20acc1db821f05961ebc7b887db20f2371a1dbc61f05f10e2e5d58839102a0be41848dba85f32a0417c8c7718fa07ec0798c370c9632d45a842f998fa12ac1c781d503f61a2c5d541b596fa3abc18881b5088107ee63e86c3020e0e2c63d870503f631fc372835327564ea409e822505f24cbc8bc88770d361a743688835213e19441db87370bfb483463542f998f6406c32386cb1afe30da0fdc5fd05760e2c63d8c7d020e403c7c988892036216c3068c790ca63d9c43e81fb06521bac4c8831505f10e2e63e85fd17d21694577897f020e147411a888f18fe0ca48078f9310fa223432887f918b618fc1b18c770526192c7b48c3700f20e2a2fecc7d0b4a2bbc69187490bfa1bcc63f45fd98f6041c7c9901b0c8e17f22dfcf4f186d16960838a810b4a31dc32681df0b7e23c463e45bf8b7e2fa43248207175519262d28c7715022d440ef864d274e1f54427861322fe31e22d2c6190b4a31fc2df8be9020e31f433e8f930c9200b463d467d8c1a19f2345c3db16a119f65408c7d175631e434593368b4b16fc5f486fd0b4916fe2df8bab0cfa31f43698a810de21a2e44187d11d0d19f654082970b7e2eac11f86190c2631dc63c883903be491484345e98d8e3a0a2dfc5e9150216fc63d83d718fe1c0c5a881dd020e19f407c861918ed19f63a0864d0c9e31dc2fecdcd186d17a62df8c7b07ae31fc2f4864d18ee186c38b80a28bd331f42df8c7b020e3e4c1eb8c7e8b7f188c2d2c23f005d128e2a684a28b170a5c2c0c32b254915c68bf88530fb20b1c35180f889bf278c4f681dd13a910be351850284a710bc12942778da209da257c4850e5a19f224bc5a72399122e030845f08523d7a219c16122dd) (ReplayFast.packedGroup 6 0x11e45ee8e4b063216242108b651ed21b7c3124589810a016c02f8473202e392471b8589060911e618d823502c6405c2104423810a45d408b816b0826105e211842101523a5a209ceeb0d0e1f249358c6882d7017402d805f275a10e411a8e2e822f021402d81c91a4e45d4030805f1c8e38cc18d82351cba104c1b0901702d638e42a089a1067e399408b88ca867f0174030805b00be1c6473384791cc216244b789a3067e26ca1b0c08500b60184719805f1c8e0c6c72e814522ea01642be8e6522de244c4d081551c9a38e41b089490ab22532209ce330d920174030805b00be1ce496a87950aaa194438a81551c72045c46788c70d4a235208bc06100b6044408b8e2d09ba398a0e4c08503920d06719815922dd07268ba8085068202a423e83351dd61a1c20b804303910d062108eeb04261a1c87b408582820d0439c86db0e2e01d4040823f0d920214046805900ba018402f873722de152c3e293e521123a54749825b1d321e441ab87e51d390d060a09175134218644c2830512ee01740308d330ab220cc41a8861115644344a289931a52452415d892e867f191c34a43359d2e108a0a0c15b22dd02860508889028109f611a886a828309f40a080a10aa206cc3a58341067e43fc15486b30d3e18a403a92590172166213ec8f7121a028419a89c1028215443a581df00ba017c38a81f11a160c6c67c4141924a02840d98b7d014236e414981b30e96016402e806100b6017c48688f703ba093c74687bd0d520ac44168321063e06f40a2827d1352104c434852a81430c14050899b12ee150c030805d0282149c69985550dba4f1c4d041418e8a1b244188833108a206c0a0898b0c3e254c7a789691ef618644c2414180220504285895282831d14364806100b63d3c4b4848f02820e943078984814316ac2a680a100ba0184017814d0c92275c899899d0d6633fc52b847d14b516ae4da8bcf029a153402c805d00c2016c02f87492266384c3598cfb19fe33c423e8be112ae030406185988b1f066c8b344a5894a0c122b1caad09462d0a252c2f701e612946048b9d09f63ccc4418b9d16821d7453944a5894a0bdc5fe81330bbe050c569858f1d9a3072252c10710790bde17b84a50b1e18542b1458f8c9600dc5fe81330d864cdc44287af15f2128c2eb8c748ac7158c25282f7191a041c1828baf0c960cac43f8b548ac70bdc01b8bf3006e1b3c252864b0c2a2fb42e280370ea9129601b80f317b60c1417b80f3026618542528ba718c64cdc44187d1169a1eec53e44a5806e03cc56e8bfd173a0cac7ef8559094630d217bc0f317fa0bdc21bc4370f890bde079813305ee2ab455e83db03c228c217bc615060a04cc579864b05ee1c1c9fb8aec85ef151c2d54133820e04cc32684a51f262d6a099c4a5020e197432691790e0e2d3c17b8b2b0c9a0c1432e86f522f21c145ab854d111a1fe444588430ac615542c7848913f60a4c099465d8eae220c083865d0e0e4fdc5a74757860a177c27d8143266e32a217bc037060a12947818b570e0a0bdc37a8883020e197217bc4f909fe27ac18182f6868b0d146f946ef842607d233cd2af1b3919be6c682608417368c1054635a06a099a2edc8f90b7e24f215fc30d19162b9453d85bf1749084e01485db042507260fa81c9042708cc109424180562574661423d81d23132109c63d20961902105c91304cd042608482bf004a1bac1058e2481d303a41ad8c571b4617bc18780e927d6084c62b85ef048208f49d4432786a61cc2109cda3086e49f43e640e98c320c9c62b860d04261b941eb86cb05760d4c12280e912e1084e10991d90ddd14963888ef6899b1a3c7e941ef83de00ba265c5c50ec9124e78889fa84a70c445ff412b82561b8c4cc82530cf235221b5c037041907fe1ea8b8903fe13ca184c1a506fd0b760278bde80230a9430f8613002245ba108c2b30db21f6c3f7908105ba17ec26080f51f91008e08389548023008c95b83091f6a1b2426582450022124c86d83dd22e61664054863b06d6149455d40118d92132c1228551118635d42a680230dba4adc3a2866f004a00440a484cd1712256c4cf84ed06d618d410886928cdf15442a687450dba4adc1848fb51d721aec337863b0d062bac08689948cdf1b7475c86bf0d7631945388c22899735d42a8854d00461d1436e8619256e0c247da86c905521bcc519802715d6132c08684f5182a3ffc8e68dfc899700940088f97133d009e24990db1bf9008e3a286dd0c324adc1848fb50d92008c0138015099640041ec89ff07320e5c8b7866f048a0aa47fb815d062e1d5a337d1730e8a1b245ea863b1c0608e4341837f277206946f345af8d9243fc69783cd8b5e0f3222cc91508b116d6656930b0c9631422cdc4ef015a1cc41408692843735dc6bd821b1af10b7e16f8a108b171bfc2b488a30d023a122a5c739012e16d4151866f0d26166c30f91cc8a230acc59e832b254e086c438449f829a1442246c84116ad09461758786840f041c41341db8aa2310a0d3c1db040e306c051825103b60c541038c1b034e28243308a970c1a45148f18a0722e60e2a128c25103b6069c504820718363c0c051425193a2076c1038c1b034e28244f783110c1a16ec2df8a0683b7076c103c251040e282c09c89eb091a2774326884701f1123612882071416))))) (q (q (q (ReplayFast.packedGroup 6 0xca40da40b596722b5453581dd07b602d45ca42438302186c0e4c243039223ac4d291fb1236410c4d3424380ae00dc5478bb9243e2d7415988830fa24ecc3798afc83931cfc0e483490c8617fa0e4c6ed208906de576813318d906060c084ab0302050c37681b7039200e20dbc6ed0c2a0f5c0e780f3061a090a0c0c181036e04e459c814315aa302c9c8838f0c9e30940ea854710ed06de30d81b700721bb430a81f1061a073c121872b05ee343407e42439772326c2df8a8e836f0d4c1eb8fc727fe06dc2f38c9b0da20f420dbca21156229dc09941818dda06040db81c9a7520aec1a986e50c2a3e8a0dbc7c5007106060a187c5067d02d653b80b482d7090c01c407f83de0cba039cb050b7d01862bb894280bf11dc659405d86861cd455988fc80b3154c255924b207a00c433b4005800a017c44186f10da2262c306805d000a017c44186f10da2262c0e481b700b218540a1405d800a017c441824e80b3001402c805f11061bd427d805b8dda07ea02cc05f1106001490f805900be220c209893e80b307240c0800500be220c99b898b0ce21b84376835f061a174c02c805d00b61cec7fd89bf0e4a1f2c23a867b20b20c6c18b892d047618747188cfd00e6168a02fc05f00c20724002807f0a3a093a03fc1c904aa075402f82d103020d7c03f84a3066a1f140c0829302d619444978581134101fe0e4818106be01fc1de42558fa2095448b932b125d0cd600286d3125d095602f80610fa20724002851d201e1bc49be8926849f403c4d041df92ba427401541db82920cc2030c1c900b2076c02f89690b220184255898480c3076c4b4805f111a1fe44bb8917105e1f44002805d00c2077c0ea82c70baa1aa4385852883bf07240028181128203ca02fc1df066a07543df818100b6017c481824f052e239a0efc7bf0302016c4c289032492239a0edc1db084e1efc0e48005130a0e3c0ea81df0d0e240a0efc05b00be375a0edc42711023cdc44287bf0302001402d805f0c96076c252892f06824a0438b865102d6240c12a81df11cd05ae0e4818106be08d43e484a302d5076e44687f9039206041af805b00be076c2518e8b12060394594891683b7001432588850d86076a1a0c0050d8626840d081db8bae25da0e4c1db000a264c8868865110a403c1a081c913410d06030805f020e372a0edc34103b631344de434183b600141a08865110a403c37889c30da210d21a0c1db0682262c4c280050dda18421a0c06100be172c79a862f1386191c255897283b7076c002818106be0cfe074803883b70cfc4c581db1106218c002818106be00e4030805f137a172c1a98f210c610cfe002818106be2d8401c41db800a06041af80390de21b445b0898a8393001437a84f900b2076a0c0c005067e10340c08443082d0606002842303020cfc4a280370392403c1a089c6884725140028665081a0cfc0028423201e270a211c6fd128906062068005128a108c19f8945000a403c22181810682249a221c005067e403c206894513860d063338340830307540f081e7000a0cfc807894511f6060446d440d867e103400244358c1a262a209c0050d9e104a211c037067e105e49c86d308271bc4002440d8c1a0d0699b898a867f251419f888310c600144c2910d0cca264a19fc341067d0d8629681f6868334e4002433f800a0cf6376939111863d8a180d3910d964c7455c833d06010cd600284ab071d07264209171221905ae4d88ae682834eac29792f881431b1454c4085846a45248888531065248bc31f407d8f8a1cec45b8f4e800b266c0508d3d22ea25dc03e8917125e02140028d47060a150c383890312d2193c2f488e6810b0c14002894522ea01f4042892f02822682042c9071266246404282b30f4623a20a0c32b00ba0184699900d08550216499832b135501f619f86c905761b7c0a0927522ea0014017816b0c7218dc11d805900560cd403e8a391dfa0214002802f02d6050431c833f0d920aec36f927522ea0cd411d8059005601f451c8b651cda103203ec34100f905060a081c8868305548b741c980c2016c69b4141828201f602e80611b060cd415d86df22ea1b2402e805b00fa05a471881630aa60c1c80b8b6480fb0cfc36482bb0dbe49d48ba8005005e05ac11d805900560c8403e834105d607221a0c05d1af90cfe19a814914690cd619a834100ba01840ab8d82866b0014017816b04760aec36f86c900b2016c93a863901b200ac01e8d31000a00bc0b5823b00b21b2415d86df24ea18e406c802b01e20cd43dc832102b21eb219ac2bb0dbe45d415281c98d9249d47ae8bcb0dfe13d20b5c2bb064a016c02f81411a59045e221916c810b1d0434983b320550016152808502d6045c8ba81c900b6018402f8e471c660c6c0a2805922de05640aa8d271c720014046c93b0f29001630f8005011a018402d857d0a1e11dc30c8e631cc20eec77d8e5e839345bc083816b00c2016c0428e6500be391c11a8e3306364b5472e917502aa26841b0833f1c7105ae8ba816b046a4eb420b416b822e45d40428bdd028a07240b58413275a0cd20b5c31902d64f8c4d841c980b6017c1838e4482d71b242108b651ed21b7c36d8624822f45d404286c9022e05ac36d93e327ca2d9411a841306322f720b5c117039245d404286c900b6017c0b58423086a) (ReplayFast.packedGroup 6 0x244a113c1b517e22fcc0b58e191fbe194444d9012836b298430c8beb01130c04042cb2b02d62fb42e28079020e02145c284a517e202245f781b517e61c0c4aa864d158e4cac3ea87cf10b61f6c53086d91f5210f41948aae836b05ac5f68b2b044e2982044c841108a191438286c500f2205a042c16b17da17140428bef0c8a02249ab8bf0811302145f786450d8a01e4083816b17da29845959301109e02244a58bf28113187c0da40858d8a01e4083816b17da29840428ac70c9a2364427894b07ae2fca042c16b17da02245f887410d92171403c8305064e2f6c32585e310923cdc15d83d7111e1c545f983290daa41540428be6864f02241528bf0811305ac5f685c50bbe1b440e48103011222045ed8f3700f20c140b58bed07ae223c0a78bf3065241545f3407994c24e445f580790603078459540799a7a2fc41938b850206220c425939117d605ac5f683010b8a251c2f185e51082192c1d08bef17b62cfc6158079081e20aa193cd3d17e24e445f5816b17da35445954301a722072469e8bf083932fac563864d02d62fb46ad8a6082d7184c5958bf103924e445f5894714c207841808ac702d62fcc80788831d9a212c4208bee82d73f1c4df86f906b205aa180c61317e207249c88beb1656355448e8bf2839307247e383530c1a2fac252861317e107261808bef0c262fc47668ac702660722180cbf316560c9c3068beb0b8e184c1808dd517e10c9e32281c88603078453041c98c1a2faa0dac1c90369089e2e286d90eba1f7442b8fa9277e10f20dac7411e4a06d46a38bda836b2f4c18284b5091e2cac5308301044e06d2180c61917d50bde2bd88bd18dd0b8e4c48b1885bb00e415f41f3952e173416e81f30be10b763e693150cc22a5c2e68a370e761b2c3718bcd077208ec4cf41b98206220c36188291f261c1c63a41ad89f60c120d0c33b0fd606e2081c10303421bc4368900f05c5040e0d082dd0dea403c2c9892b05ee06b425e84a91a0202b42b58102835b1bd40d0900f05ba24ac27c8747035a35a217bc2bb069e083c82441a185ba4e4437a84f90de21b4436686990d36138c0d0891d06ea1dfc2b48ac502863fa47b68501212a1cf462f8d6285bb0b7437a86f10da2403c376912505c7185464642dd860a041c1ad8da301d2315c37a86f10da2403c27d8b130c2a32045aa898d05ba244c78889fb150a1ddc64442dd990204cc5794005800a0b7216fc0051b3d0b360028fe2856b00143fd42af800a34ea047c005011d0a560028fe484f3001414a40f7800a03da101c005040509660028cde84af00143a6424f800a35ba121c0051fb9002e002800a845f00143a74209800a1dea0ecc0050ee507460028774837300143bc4181800a1d4a08dc0050f8d03ee5b48131143d024e0498d2514d5024e04985510e8e043c07d900f1106046c38a802d11a503ee2ef8b1281270abc0ea87470bbe06043e58bf50cbe27fc0f88ab7045e096434990651dfa2b8c04985650d6203ea0c0c10f0bbe050c08d8883201e24ac37a411b9096210460f40cb8652361a063c64d01f103062ef80c703e21cac08d87170196031c54d80b5018236a434486ff18b1030608d80c103021bfc6d941819e7213646b040c182360a4c06580c70e2e02d41ef87390db6177c27c8f390c261a0c34781f115360b8456b87952676166c22c80c1189e3fcc1ee917309d2074c1cc845505c618ec1218e5910a603943db87d9059a2d7c5228f2d163d046e06580c70bbe184c08d8b2d15621cac76c8a450e86214a08dc1b90b8a032c063872b03b219348bf88530fb2046c0e8810f24160604281858b05660ad41668bb7170e295412b88e504123e9a0e8c11b018e1cac0dc81d90c9a45fc42987d90bbe07c4065830b265a3b245c3829714a9046e0e884f91e720c1c38b80b503b2032c2c58be70236274c27e8a8c83a3031c1eb81d083b3031c57641d38e721b6c36482de8373184c5af80cb018e2fe457f811b1521032e36d81dd1931031e6a380c681931bfc66d40c7818e03242c581b88193031c0ee85ae818f031c39c86db0bbe368c915916f0a9603244ba80d3185e166a064c7170bbe48ac6d180c9012a0d6c22081d881931c5c2ef922b0c261ce436d859b12260c3c03a89fb03a627fc06586350bba06bc38081d8818f09e438b80b507be177c12a82ff049e024430980c30416031c0648b490e721b6c36488fd1ed207648ec8353057627fc2728b6e84f315a413c425587be095417f856f04f31a0499d425587be095412780c3018e0324048820b0d02133431a87950636341212ac6db0b1616c2127c4bf239a44e20dcc7170e721b6c79c81b90d024cec2cf850f064e07620dccf390e2e02d41ef85df0776368c287850703b23ce43648cdb057606e2121cee922fe090c1d28c46848734ac8bf8ca283bb1bfc00841d998ea1b6c0e7810709f21ce45a78305142a2ea45f3883f0fa21eec53f41cf80223fba0e4c6db0d92271486785070ad2228c175859d03b106d61f788c910150606384842e816b31d405a81b50286072430f86150dfa0f5c0e78180839331d405a81b50286187c64f8ca7279e0dd45498645020e3cec5b141b58c3609e4616418199162a4c18685bf177902d637681810392090c4ac8b390c1a30a436880b514d64cdc44087db06022e54159820105b2)) (q (ReplayFast.packedGroup 6 0x1608e8ceb034633340938ce919da118c0b987130d961c3c36483fb0a2a0eec3cb857f0b7a109c3dc849b10ce338440f8cd502fe00120d3c03102fe093c0e8826d1a21068e07a80310e1e1a4c36586ad0d921ac427b88b503131804310411d8d5a1ac427c811d01ea13c20b9c031031104760188173023a062605d8cd882e733dc0b9806d19e505ce06b8189216605ca0c4c11f1a3905ce01887130d961b248d593db1a3a343c22d8267062a003451d411d8e1e1c4c27c85b70d9233b466684630b0a05cc41187a5034601b466580d7023a42cc30393db19c60f7c0c48cc8823b00c408f811d20ad068e6668cdd15b2048c08f8cd1199605d40e541738b0a118c365849d09360f7c1f384271a9d012e0b9804b19a505ce0188cd8828700c436581c3028505463648e268013338c6728cd3001233520a1cf0b03e1050636586c903e20cda09cc50d189501be3658575041900c601886cb03e2334c018813900de360209cc0310d96304a022c045207d03fe66a8ce50bee33ba074c6cb0d921882051c8290e1a22940b5400f94d62cdc00787410d923d3c00786191836028c09c8f3b0c963022045c6c50e1a1f6441488a50fba1b542e2808b2502488c1958acb1faa09ec06886570caa044410140a3908e003a049c07500f6223c15d8c0f2292076c23f400f9842003c051809310de1b0c09c85df17fa040c441882902e612ca049cb37184203a40498c1a81d34e44051c141183603a4610800f183603fc0514141801e3084361813917fa040c44281070efa191460f40c5820e20a2007c1411836050c610800f006e129406286b10d660e440a88ba115a604e45c98b37182e15149874151806e03cc09c8b9115a22cd45cb930e8127291c535400f984205040a880930aa6003c5698059846a01620bbc2a31629024e61081410126054408188811e6e221460d86c30272041c569877d0c9625846068665111e3b34251832918224154605409382a2306c04981a702e62b4c07e86af0062328416884a318d105ce60d809304ea069a0a8c1031106306c7938b368283017405140c78d8e4cb47ce80c6825709f42e9847e81d303a405140a18fb20282062cc1b018703f425240b580e6018464289870c2d01ce0308c85018601e403980b506162eb40838a8316a605cc371850f0c263204100821d15e2351c21b8c391906191c38285cb0422224a061c07300c20774642407380c2321405a8613175a2a0c0308c8500e6320205ac061190a1ce4364835325f20f5c3ca8fc70aaa320c3288c810b961c549d58141027a31b448f8553187101de160909c80c31b8c39d815101fe19843978ffb032647ec39280770a9a05347e680ad00c227ec47a80c302cd01862a680610c6501de02b815101fe01f437187250e7619843978ffb032647ec09580b50aa63d3c0d1844b00ee1abc062868b12a102d609584a501fe0174371873b0cc21cbc30e9053016901f6251807c82df244c0bb415182de05420bbcebf0f2105be1a98fc71321054602b86ed062a242a05ac6c30de202d4441412b94ee04aa05ac84b0e2e25e40a888290e0e1a8463680b524ae30d20a8c19d20763c9c162412b8efe03fe02b803880bb038c0f9405780ba20e402b4071819a080a02ec33d00af1cfc38f805d01fe00bc02b86ed0e7e07f42a987151ea23e3c3568d6506e204ac1888097035e01dc3058177025a3c041a193c702a21e3447e85c909e618dc33888e1074e421403840ff80ba015c39f83431f9e065c0d5836b0dc61ccc2aa8107026e0c1202ed219036603fc0b7805d22a215b415388fc80bb03fc0b783330366486439f859f00b903fe376805712f605bc07f88a282df06cc2a892190e7e0d34212830881ff1cfc0d9816f24320e8c8a8856d0e5a1ca4056825300ee03fa02bd20f00ae06942ff81af12ce4ea202bc1b500ae17fc1a48e730e7e48540b7855a836b015c2ff83490e7e25ec2a9801f0c8505be1418d4282c305f412140e38d96038c2f68687189a1cec6c4816106c2353457a83190a7d058630c8687189a03a4071860d102a20e418680391916176c365873b095617bc2f681eb03da034c3718da31226267c392842127761e4403a826305ba0c5c340873082bf0b8c520414f964a080452640fb829e1d640fb92750dc629c2071c4ab047a186441c830d0c1a09fc071838f0c361864306939101f636ec436815f11f2028c133873b0d064164105415f9b76322c100822317362e942478df081f7038c1c7861b0c3218349c88dbb10da028c03a8fe11f06057c0b080fb1b1e00746d184be81c7186c0b7860d0c320e3c64585d1042a20e42f885cf061a176c35a9391014601d47f0807b0e76056c0b0802b01c613bc39791cd0af2166a0b7c5d1199e099c34785f10b9e183410a838f0c3220e43ac82be82d74a04694847106560acc3fc87d90ec60d8c1b2932b1f0a02dc0ba80f6818f1c1c85f408583ce031a03cca6101122fac30c805580aa2e14530808917d605ac5f68bf1061a00e42dd85be80ab0154530808901d22faa02ac1b517e2015462681c880ab01e45f98305044e15542ac8be702de07540428beb03da01520b7c079060a2fcc113855917ce15540da8bf1128e05bc1698beb24c20e3a169c16b17e62fbc0da8bf10d861c0c03c810717da4cdc94c888282df0b4c2a6816f0dce) (q (ReplayFast.packedGroup 6 0x1cc0428305006201bc3818a7f11ca0a9461a40a381263baa045c4fd001d01ce69e803080df00140188c750e720304037938f00e50216636806f8c3200c60188c7500c231ca018c7171ec631b40028c73018601bc071803080e3020428d8553057634044fc814506a20c82018c00501fa31b40188c730e06041c0fc406f800a00c43118244806300140188c730e2e03f47b181b6806300c403c80e300de48ac02c8c7080df038c638821318e61b3c11a862d111d01b602885fa806301b46398665006101b66398031006e040c441884b00ca00340ea884118e101960029388806331cc02b8f63000a31cc018938912f500c6002823f134a31cc02b8c7522664e242a0805f0062327202fc005146644ca025c00501f901160028f4e808300147fc403d8116028a018cf930c8e2b7c0718c44801302dc0ba811a800b00c4387803d0082011400284b70a0a1a4c1ff828f1aba06c2002c0450012010401e80310e261ab438786c90d62001434983fd09e63374175843b0621001600280450326002401e86150e261ac4242872d095e1c9c83a841b17ae255c5da40458d660c84004c045000a002429a803d009612dc2568efd1d6e10e400a8437022d012e00480451026001429a847d031a0194020803d00621ab438783ff0a0a10e44fd859b06e64eb2022c005001214d423e803d00621c4c365804504ce18d44ff88d1083a2b244c04045800a002429a847d00ca00f4357870f008a10e425b81b107661e82022c0050d5a0634032803d00620dd43928493005d002602f8005031a0194020803d07be1abc6728ce708ce0e1c00486230c762c6c05784bb19d2101c21684291992338c1fd81571cad00260228225007a185400280310e261b2c387800907420fe43498651090a418c030806d009627fc81884571cd501b636586c9154a309c54f4009807a1b2402080450c2a339c1ef80050e26338c036804b001233bc242868120c6114c6748061085229ea036c03d008233940188cd90d9640c40f88cc9206e08fc05990eb0862010c3b5849919961ff467483ad07fa33aa02fc6b3007a1abc30a80050c82017c257831e80bf00140c68065007a0114018870f0d2612ec02f829100da3dbc1a58e2880db00f4018870f0d2612dc00284770afa145c022804119ca339c66b8cef01fe189c2044045808200f41ef8005008a11dc25d84b719ca01bc038806d031a017c21c8adb0afa0a346738cd70a2e33bc4438ac080db00f402284ad0976001423b86af010a03a456d88b925f600a430a806d042903a600286b314ad0216037804119ca00c466c803d008a12dc002847707be1c4c673907508ce0e1c0b68193030e0f2c6708cd1100609b405b876e80e31c4c0328069013641d2037c06d007a011425d80410d5a1c3c35882f70c2a086401082891e2101b6018803d0c2a478c0a18261008a0ff425b80410d5a1ac4279813905de347c0378140808b00f4002855500621c3c349861520ce19448f1826119a61b2c3648044808300f4002855500621b2c38786c90c2a0fd434986510082419c8f18cd304c2011651d80610089010601886b30e1e1b24038804106fe0c4c7144041807a0fdc67583f519d201c4668858d0e261c3c2e0803119b23354135804f02e61a4c30a806d19c60f7c00286b3095e01043938ccd1f160f4c0b8848b19ce49cc4ab832480e300c4387803d07ea1a4c30a800509021abc038828f095e2d9c4ba8ad906da3372038c0050d5a1acc82f803d07ee33ac018870f0d9238a41bd8e4f062101b61f8803c808b3864150404189d2001201ec04100e200f4666814700da332c08f8cdc807b00c466c8071008213e407a868119de09bc026800508ee1ab401e857f0b4e157c2588cd1207202dc08a817119ce11ac166403d808201b4665800f01ea01146718cc70d961b2408389e512fa06b44b280851e4600f404080310d963f6a01ec031007a3e1a022c04109f21b2c35686b100da13cc0228cca80e3010400780310e1e1a4c67483e507ce33944128ce28083337467580050d920474672800f0082338c1f08ce90b3e1374666868119de11bc0188cd904de14540878151025a33440388cca808333ac002804109ba3332020c0e90d960eec675811d19ca01040d1829f1992109c028803119b200142aa86cb0e1e1b24669826700961a5c51d876700c2180c1508cef200a2284367846f020e041415a9104808317cc36583bb00623364002870f089a0104409869319d20f0467384850cd6180c0b9845f13fe335466980f702da05c44808cd083471b2c1dd8427053e33240188cd919a6099c403826b04d209bc66a8cd719de197c224411d89b2001635686b1023a13c427c811d19da001424486cb0d9222d41e383f3001e068c25885090776338c66e828b0622040c96683ec83470fcc66686c90a2a337408783f302fa01340188cd902a204b46688ccb1c221e2c3408cef08e20aba08ecced000a1b2408e814719d613840d183fd0a29068e672846d00a200c466c86cb0d9212dc25885b307763344671817507061a0467782af100623741e7414780623364364806d1996035c9ed91ab1992099c6698247028e1ec425b800e823b3374093811f1cad001666e81a3199a047467584e119ca01446748ced08c605cc3648127000a338c230880306220bac17781a719c1) (ReplayFast.packedGroup 6 0x40c441882f0212047c11c8d01005a1bb407e8107026e478c29b40fd801a00e40798103110620bc08480fd023e08ec15d81ca81d3040c44687f9001a3f7c07440fd807200dc01686ed0d7604cc0a480fc826700e400680f30206220c4178109023e176411c823b1a020aec015810702660c8409bc32906a200c478881b916fe09cc85b8854826703cc01c800d006e040c441882f0212047c8f182bb005a1bb418d8312823f040c44687f9001a00e401682bb00b60c7c1948af1144e01e2084cd01057600b4251823501264524018843f25d23da409e81491226198c820863f0332100464a8527190e156418240fd8ed20422079cf4d006e2d12074c0fd180d03165bf83b10b9100de062860d001a185401b40c5857600e406282350f9600e2062c03901d2174c0b686e9023613040798305023e19cc2e98b670dd2046c04b820f018a303c273411f8072153c32f874709624014269811f1f4903ce01c85d300620184081860d001a165464340e98072174c0b686e90236130402580e90c1a018401881030072174c0ce88550b2a09ca074c0390ba605b40b980390ba62e8a065c0f102c503162e98675041e3eea01cc061189a00e2044c8ed006100e60258061001a00bc04480c50072030c3a482a90a9a00c464380390dda032c85b40c580c200bc04480c502060aec4408f3701e603a40188d530a9a05341949155133903ce00681070206220c6fd86c319821f8c62e40e9910a00343eb8c83080630e2044c02f01120316032803905760832044c0610b6a0034658900f110637ec36180c480b70224020857f005e03a469a805a81d3017402d408981c6016e0068a828083012c182400d801a03a200fc5410286041a00dc39d02d9003602586ed0206220c425800d03aa210475d805b003607ec4e4806112d6310461e888f065242dc0fc8030801b012c0308107001a3e4c00f8cb51515007e0308b5a801b016c00d8061001a484400f80410c8a192c28b823f02660224079856316ad04ce0fc8a7881e7040c44687f91e7a2c5a020c6450c9607e4633401f80b6006c9088103110a177c3618031033a0064322805b014630f2006c01b001a1d2408188831096006c2ef81d51082007c325804103920672020c103110607544258841003e3aec37689c903f5007e00d86651879006e02d80f300360aec020820c803704cc00d80f30206220c0ea876d07424af4072805b02ee144a00dc01f00b6177c09b8553010244ec00d81391e3504de02d81370aa640f400d8139046603bc078875a826f44ec02d401f826603cc08188831096016c00f801b03aa12b420283a10acd007e02d813301e6040c441801f01ca03bc07892bd03aa40f425686590eb5007e09980f3020622343fc888300b6154c04082bb003e039495e81d515c244ec0bf81371b8505fe2a98149029a257a00fc553003e0204081888d0ff246140b48137028a0524040924b0c6a1bda09bc1970526047c1b480788267012c02d813701e60c140bf889f026505fe5ad805b026e1474079413781e6040c44188631096016c5ab848d0c8a171c18e41338206220479b887d1f7a42dc328821c80b7177c02d811980ca25ea02dc04b020e012c252805b009604cc12389e1049e094c018804b094a040c44687f91116210c3b082cf00f213fc8988d9505e6066c2c780bb04da04dc08c817f0aae0682129c04b094a091c2ef87e71aa629444f88d4b04e1093e02584a50206220c09982470d863e4c4148707006239546a989e71616352c5674247809601842ef86ed094a04cc017810703f6040c15d8af9110a3e4c4bc8347006242dc3eb832908022fd44c8424589ea0fd42dc416b978a2dc4601816b197908f6018870707a1067603080310206221436185d7037240ec0ce8a4714e5089e0c2891514c5088e00784d9092e336a10eca490061086628783df1a8e095417342138cfe098a108c1d5001a32143f48b58841b0014038420b8e06150c2ac892311261a7441684b883fb1b1c44941f9829a153411a84a3064611442f0896283e73c34784851f1d3507b66d783e31b6503ee3c483ff001d001600280fa83d7001433741dd800a41da0edc0050b8507460028d888397001419641c9800a15220e1c005253506fe0028d06836f001415e41b5800a0bea0d8c0050f05029e00280a6835b001484441a7800a09120d1c00515f5063600290a482e7001443a416d800a299206cc00501b1055e0028a6c82a300146bf4147800a0dda0a1c00521fd0506002839682730014858411f800a0de208ec0050725046e00286c0822f1aac60940ff894600c2074c04b0949015e33088b2806f00dc007805701d103f65888a271541015e03c8b53021e018407e8057110222343ed8bad00c2321c40282b30da62f643fc8e1b1b360cac45082f5139611c41378175016e08ac0e840fd800a03f40d640f7816e046a074c037001e3db45a980e91432018402b888d0ff222043ed88830fa201e45d68acb248e044491140e980c2321a061c005226502be0028ede80af44d40df4037800a4e244bd8037015e015a059c14d0061015e02b8c86815f003c06081ad0166030489a88811e6e02bc16540c1800a1282059c03716a502be0028749055226dc94d8030810b336c007407381263da2018c031169d00f638186c7007901be00287148063)))) (q (q (ReplayFast.packedGroup 6 0xd4402c90c080cb00c44e789b10c4a0c3435e83191eca24144ae838d276206e40f9406180c2273c3128319032632e2030cc0f1176127a02fc03f0036098490883570b49006e01f801b06ae0d54071922b0dc6368c0b7401b808e00fc02583290036038c00f8061000e017c325816a80c3128c0d1405f81d204643e581cb020e007c0fe8f3705f2415407f401b81c600fc00d814d1792071c29281f480370ca4025804701c606f4018801b00b304f47078305041603a200dc03f00360c9402c807b0321016e1618a9c80b3038c16081f4808f00fc025801b01c6370c925804524560c643488058807f006c18d8dc3007e096c149823500721c1418d801b0652007c07181bd02ce150408c8ee300f100fe023803100c200fc18d801b0a9a017c0b34047846a0184071804b007e003c118801b0a2e05cc0038039044a011c133806b00b603140a140618636006c6e1405f846a038c18b823106360a1c033804b003e0e7439b854d16d601d403d899d048206fc1dd819314b611f4240839e80b7171c32284030f860e941e2403f81c608c400d803f008f09740fa8043042500fe30a91e30396007c11a803901c6001c322828700ce012c194826700ea00fc083804706a20c346dd814f229a016c030803d0205011e08386150396038c00380391e220c3c02381dd017215540fb83d5090d011e388854d0d2600c4328881911520be482a80e8807f0d5c02f401b803e061400d803f0c4a0a8c15580e32456368c056403f809600fc0c2801b05460aac68080ad06a6007c0a381970652038c02380070d0a047c01c817f0c8a200201fc18500360a8c1558d01015a0d4c00f814705260ca4025803f008f0aec680823516361f2c820914908fe028c31f8a3d02921ad42398ac908f6049407d403f81c6001c00f803902fe19140838ee300a9006e00d801f062a006c01f826704c60c6c0398f6900720d3c91480e3000e06140d48129025e25d405790a302d240dc03880310e22011c04c84891e2206e403240998d26120c07d403f80e60d3c01f835300360bac176801f2452038c0c280751202024c0a9807b010206ec01c90c1025e08c40ff8107000e06e45114073803e0c3400dc0a12452026401f8185003e01cc0dd9017017e089c1318f6903aa089401c801b0e76038c34985fd000d006e7b48263062e48a400f8c3101c601640b580cd00363c4a066c1f70dd62b94023811d078501ce9148185003e06a44ba805f136201cc01f8099245206140d4805f01c6007c4ba89b10576016401c8107015e0334457803101c20f5485e40e183720eec784840302d503360038555090202e4262800e817318540e58a4b01c21ddc08140af971a382202cc059000a437a050c0e301410266071809901430a1c28d8261076e054c86a4099830a038c9148f111e9606e41dd8dea80bf48a41aa86e30f2100fe3a383cd00dd007e0608749008a007c02f8489055200fc68d8d87107206e40578031000e40a43108065025600e2032c6fb10a2207444a816a80bf0aa43a4803f03560e0400f8d1b1b0e16b441c8045077602bc087800f0d263f0c02f80b90c4204b4093865f0c021ed42918f0505fa0e240e080cd18aa09ac234816080bf1a4c0c480fa807f1d2400f86070a2a01bc41c80450f0a06e4705401f803e00e411a801f0072030c81482a9107200fa00fc0650c2a007c1548dfd094e12ec02f90290e92258c6c3405fa05217fc1a28b7d1072188c1548749035a098c112819d0131007e154874900be02841c0801f0a41026600382110c55007e02f828f2052007c04a80990769007e31186150142017c154874907020c0c41c80070ca2072c439885720523fc433682770bf2007c0a740a18e920aa43288839000e06b4131815d044a1a8a02fceaf16fa1d2403781ab02aa1e7a00fc839041e40a40248a4f0212017c00f80390e0a20e400380a10f75083e032816a841b070c01840c58eee0312003c0071909053e003814e83f7001c50f41cb800e322a0e4c007147506f60038b468373001c14541a3800e27ca0d0c0070f81067600386b68333001c574417f800e33120bbc007279d05ce0038c9682db001c600416b800e30fa0a5c0071749050e0038b4a826f001c5f14133800e314a08fc007166504660038b588213001c5d94103800e2a9a07ec00715ed03ce0038bc281db001c65d40e9800e324a070c007170103160038a7a80c3001c534405b800e297a024c007151100e60038c8e806f052c018402d8576046a003c0611a6a001a006c0e1042a3f9c9444007805a001c01b805b001a1bb408c830d0072478c6dd85931102223479b816b04022eb201cc02d007204643768007061a07c401b805b00921afc35c81a32299012618f8fe7229900e60168119007203cc00b8007005a2b5c312804904724c8406282930dda003401b9053061a37a4346859301da070c446823d0ff209cc3278beb13962b0a024c007005a2b5c3128039063e1af4537402d800e00e411a802d05460aa415589cf002e128c02c86bd0e4622e47ae8145120a0c8a016c2352452492c16883b703f21bba003c04b0206220c4178d01057600e401680f3006e016c00686ed0212047c8f1823b047203f42a6814d037a2f94194835101d21554205853b000e426420c90d712020124813914c81fb00e4006803701e6) (ReplayFast.packedGroup 6 0x388204cc00700f20cac58e40978a1e0012048c08b0609023602283ba8107141c002407d8aa601de8b7800480eb001430c8a8280230ca44478a52800f001400886ff000d01ce309800480bb271400240478aaa1564019c065005500765728d931bd634c46b3801d006605c4598402787ba0212003c005054a001403886130c3200443a283bb00e6011c0d281af044636a40f889ff035a0aa4757805d004e05541318007010a0a1c57187d2808f001430c8d2f008d01ce0028073021e186403883bb007e00443a281d500ea0a8403b837d0702485414082ad000e01f46fa8559020a154409c915080fb13640bc808480ef001430c803f03aa01d41508071077600443a281b3044604146fa8559041901d6002874500e901ce002861900e20eec03980cd1bd501d669781ad02b901ce4dd800480e3187c002406b98c608045d34069a412001202fc64b00be27a2033c2010e39014e0c980a0809337ac05a8dec8073276c06f810c805702cc018401f85661b5c3f8400780ca030a002c03f000a03f400f87070092012c7b1802b020e001c26581ca805700fc074800501fa007c38381a700963d8c5fa8107060a001c34284010ab2193408c81e70e1a2fdc029401f816600fc032801f00d2024404d809d013e005c04080c114b5007e032806f007e01d4060801f00d601dc01c80710d7e019c190832500560a1c067407180ca01c401c8077000a00c404985a10b5202340b381651df2020c197802b1862035c0e281b71d2207ea038c6bb0d7a15cc049406b800a01ac35d86bd0d6a055a035c06500d6018c049406b80ea007c060806500de00fc002806b00622f042d481671df201c4192809912ba025c039808280e325b47ca8073125a256a035c075003e019400286bf00d60c947c09255083e08dc32c8f9511fe001c0b38e5b0be1007e0328071003d01d6032806f007e0014017809500ea01f40408093090a418204acb23064a0c8c35e83e880eb0194002802f007201dc03a81651df20cbc4ae802b064a00dc03380d7038a064c04981fb0c72036426d836f1d2101d603280750102061c83a4075800a00bc03a897500ca00e403b80a9012a02b4197802b186243040338639005902b6002802f21323bdc6678315039236a2054c0ad171a061445f803080eb0694058403980d601d40494005807e012c002401f80c600c200dc037006201ac1204005800a038c00380a90072171c00f806501661b140d0801b06421afc083809308023fb2054c01f0166032200fc0a9003e032611a801b0645007e00280c9015203a407180070072068400f801b250e04640698403026e00f40a540d38b8e1b147f640a9827a00140b580e3000e192c00280c9003e006c0748703015200e43e4888f02321944069871b03f902a607180070c9600140648703015220b40fe81188153100c699830481330c9419181932319020605980650131001602287410036154c0ed81ef007e1d2400b80810a3602a400281f70eb20b0c21c80150eb623d46e140a9807e01143a480170102146c2a984ab13f21c8491880a9028a12b40b48dc312ea3c1a069c0ed02da00f407940cd8e7a2862065c47311c503262a18545026500b6375802c818f0f7c24a40c587be0eaa05fc3df0795003e1f5800e81770fb400740b98792003a05ac3e1001d02be248800e814b0ea400740a387c6003a050c5170af900c629c8030813314ec01840938a7a00c2046c415006101f620c803080eb106c0184073882200c2038c561006101ae267803080cf134401840658a9a00c2031c4c90061015e05d805680331b1400c406180c6024a02ecf8d003d016e091825080b302d4643405788ca0b7a02acc4d007f017430f800f0db6186402a835f007e012c03081510e4a0eec02b922b00b20c2c6d180d3061e05bc4ff88d1235609741ee8cdb0d02225c5c5405980c2015c02e861924561b6c39281510c3e003c12a8059267644e402d868312ea3f0a02cc06100b2015c02e86db0c3248ac39280751a910166030805d0c32187c0078057007e016400a91d304310166030805d0c32015c91586db0e4a1fb47ed405780ba1b6c3928151007e2c1430c805506be012c39d81f1005e19848fd8ef300ae196c0e889cd22ea14cc08d80a50bb20c6c02c806713f640ac7d2806480cf017436d87250c3e113c47a80658196040202cc03f00ba187c025802f0cb6074c36d80570c3205441dd8b05001e01541af830b039e0324347805880c3019402e8619245645bc39d93ab06a64be46c5815502b6023202ec05506be012c39d81510dc6017407181c3003601f400381770e6200e40de86510d062064707820680bb1cec0258151005e019402e80070332070c01883050232042406380fc80ab018402a804b003e230a030c0610de601e2032c04b2121018630c81f10c3e003c01f804b02a2230c017865b06ce0eec0e98da90dfe07b46d6405f874a003a02dc73b0e5e1ccc1ab84ee80b307c46e98d93229a36a461989d0807f3f1c1a1860d1f8e00fc309801a807f00fc30981c9008f07c46d4403f8c263f1c1a9830c8037011c02c843700b2006c90881f9007e016400d8261054609949088047003e016c051807b17aa273c3128f5d1209016600f803f0036098413282a305564844023804b0652038c0de805f00c200c46fc807b00ca)) (q (ReplayFast.packedGroup 6 0x17d4102800d15961c0c15986c710b21304911832b049200ec5ba8fd50aaa150428c802a807705c4803822b055d007e36a86570caa000402785f5040a003456585f706560acc36387030fea229c1b283631a5205d414c8279055e18143fe801f0efa1174124824b058e1f543e7880f0ebe0354121878f1f62045412c808f0176130c062803b0529007e0ba82b30d8e160c00f92230f9e1d7c28c808e803f0444166400d86560acc36387030fba1d8c3ef87d110f222b43fa932b24460344694836506c607940ba8299049209e414a8829106e130c2c1855c800f0cac15987a30d8e0b3c3818f85003e21c43ee87df02ea1f443fa932b06c60a6412488290b06005c477810f0599000615982cf0ca6195432b85f30e2e1944000820100820cac2888f9f077e007c3ee87df01ca065c0ba87d10fea4cac1b181d503ae0a4c14d805500b60034130822d000e030c6de405b85262c3448481d904521e6c82d8025042a36f46db831b0435010602a82cf0e2e027c0548041006b1f2488c82350006036c35d86bd0d6a411c0f5400385a21f2488c823501c21af470e40018002015405040018566195c36a832b006a01340008003010e2f6444e87df03d21fd43d4829d06c500d6058832b05661b1c32a86570daa1c0c0048f85159617d410285f701ea01242aa80430fe61fd43e88879101a0b2499584c101a200d40f484f10f4e13e405a8257070a003a021c36500860d8a024cb75254e010e0b880f680131d8c3ef88ad0fea3ebc1b2800906c500de2e282b306561b5400f82d910e205d43ee87e10fbe1f4442d87f50f7617ec1b1805101ed001e071800680630734003402d85de001a002c005000d00a61748006804f0b94003402180b6001a00ec2eb000d005e049800780ba01cc0348017004e00a400b805500d202d4059800703e2265c6f68deb010a1a0434780211bee376400e8d9308de02dc13784dd09ae37d40f5817523c608244488dba800f00a402a8069012e001c01681951b5100b602a8069012e02d46f58085019a1a3c01640078052015403480b5006237ac0428da923ba1a3c010914d1b26478c1308006806300a402a8069016a02146d4868f0042364c003802d8362099a014c055015a01a405a808c803b005c44c801d0059009e27084d501660aec0da402180d2025c00b810b0191007600b8e7123b21e6200bc069016a01a404b8069002e00740418021021a01f417f4021803a02c4347801700d201cc053808309ba015401f88d1229a2a2c1828b27006d0076034801709c2005c0348df101ba137426b80550092048400e8df100921e140b18031088e1f4a00ec1830cf9005e0398069016a01f400b8055077647746f5401780ba01f402a8021015a01a401389ff11a201dc09a801d002e02149418692802f019402a91fd007e01745a482ff21b6032c340809d0716005c19780430052125c0aa87d2805304c45b48a1a803b01a402a813504be1a3c034808522e613641ee8097019e46ac5b4801c804f01f402a83bb00ba01f402a8021229a1a3c34180df007e021401380d301b637a41ec807f00d2021426c91731b7601ec572806b126e37d2013c06909b245cc1ee8399010218ec0d38913028a1f4a010c217042a02ac5a48029197e009a00bc0290042004c00b4025804a00840098331047618f2076c03f1515001e0038c3281d3001c0af40e3800e3962070c0070c49037e0038b7a81b7001c4d840d9800e0d9a06bc0071ba5034e00382e0819f001c80b40c9800e3ff2061c00705a903060038910800b0c1c00240b58a160012059c6df000902c636e8004815b1d0400240a9800e3012050c00714cd01e60038078813f001c4a7409d800e0d7204cc007148102560038b2e8127001c185405b8dfe0012029c007155501060038acc80730a14002401b80360012017c0050e8218645d6864b008a2e7200dc06522dd005e2e481ee802b02640038df1002a1c5c175818f0072049c618805b136224b407a8329008215fc58e8e211b3a161c7118b7900a60ac40598324802b00540598005000e01042bf801b002a37c4017830713d6005c049402f800e001409e83290afe041c38b89b1163a02cc36b855900a610ac2f588a509f220bc36e84f1098212e200ac007003601042bf801513d600bc049806500c6400c01840938afe1c5c2ac80531c4500be0038017a02e19e200ac005000e006c020857f0e2e37c40878307136200542ac80530151005600380050e2e0c1c00b89b10afe01943b889b920ba1afc0188093015a00547d6401b800a001c020857f0e2e37c404f9033013a27ac183812d0142025407780f1002e019405680810062006c1cd81df005d02b600280071362064c83a86dd00c613cc1ca82f0812b001c00280410ab2027c38b8df1013a27ac18389b118620254056892c812b001404f87171be202744f5830700821564050857f08660252056c0a1013e37c404e9033032602a6747879d1d3d025604a81931c450256003835d0c4a0254131802e814300140038717013e37c404e89eb060e26c4020857f031602cc2ac80a11c45027600380410afe041c04580e50139027e020809f0152022e038808a8153001c04f80e5008215fc083809d80f2066c04e409f800a37c44f58307013302646ff407f8b9201fa04ec0db0b2d026e0028df10dfe) (q (ReplayFast.packedGroup 5 0x6346d64009804217cc328800500120034038805503e2005400c8195001e002a00cc00d001201c402a80190ca217cc00a81f1000a02b4010800b005200b42228dab17f61a4c38c80d71b69006600c8117148500666cc8c12802b0aec05680b11a2e050434980d307b9003e012802d11823ad2006c651001201c401085f3111e446400e8608801301c43298b57000a02b4381800913a20154514804b144a23940228a1280130034004800e801b17cc004800d004e3eaa006c021002a17dc0068dc6802b00243298b57000a02b401080010caa195c2f98651001a1e0470a84e923a635c419c817b01d6356406b80e7008a026c0c080af1879003e0108e01001b012c04840098002194c00e8008801736942fb8dae801301c40568021000a2874037804b012235c443d8d8502aa056407540078ea22f1a000c0070002194c5ab865100aa025406082cf0be61c5c04c80e911ae00d402940078002001c5218e8104020a5c3fa87b30441001e00086530ca2001c167871716ae015449080351569001e00086530ca2001c2ef82cf0e2e2d5c46f80351455001e2e2832b0daa0804003804d00a204ea003c00704020cac00582d701ea1b142e2800905720adc10080210656195432b86d5001a17ec42f885d10b621343fc881111520d8c1b28d290536065c0ba82030aaa082408a819b1076157400c8057060a091405d400d81ea02c401083c709ea13cc2aa806316ea4a9c69481710536229445381d9105e1ecc10f879b03c604fc684852a80171b142e2800700120ae415b8201016200841958001059e194c32a86570daa17cc3ee87e10ec61f7c425885b115a1fd40cf8d2906c60d941e38555053605d41048229101213b4031801920aa015c00a800b01720a540f180a50bc9002e05f83f9070636fc7978dce80131b5438188790fba3e7a003c5c50162008419586550cae1b5426086a9000e08047cf88710fc2155442d84c7033d001e354832b0daa001c16d87e10012216c027806c800f13040588021009a03d480580488003195432b86d50e061b1c15980010b8a001c01080b100f20cac01b804f0402002456580f50092010c2aa87f310f21304278400780024cb432681e726610006000800700aa08fc15980d901420b1c10088b0800f015400082b30d8e195432b86d50e06001c02785f5040a17dc0068acb003e3e7440688592656488c0f2802b254e003c088800a801f05f406a879280170cac1b187f7254e05f42aa932b03ca035426092230d8e1c0c0898047006614642618fd5052a08bc005864f049a02f441087ff075e031c007402b80021b5432b8655000e007c7ce932b009e) (ReplayFast.packedGroup 4 0x5500e6000401f8c8d0e0632040038a8503c2000c07c864b00fa30ea000c07900aa00240028007001a002c0088001001e2eb2008c00b00b1002600580550022012c02c86d500020c140cd808b0011004602a800b1431003e159832b00cd003603a800b800e177c03e801103c2002c4bc800c801701e400780010022002c03e80130c8a192c0178c3d111e01847b48329052613aa009c00700220784006401180fa01e400780010daa001c3638a730c96004c355801b0cd215145438e07007a0042009c07900022cec52982bb0c9600042b88a0f0a8a0222007c0ad008a001c07681e1007e3104325800d8096041c2b8400b80020804195800a80132e6400d4007800e0022005d2810e3a229c3538f2a801301545a94007807e2d6c0398b5500e21c0c056800300be01145a04003815a150403740018ca2194c00080090006015400b85f30e062eb45d88a53005e2c742e28d1700720784011400380aa001c00581d50012000432987170ca2000c52e400780aa002c00480010ca6003400340038006137a006c00b03aa0024000871709be1944001400b8016194c00080090e2e2ec402a91fd03e2194401a400b801201c4058802100aa17cc6d9800b1b5e085401880a30026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35211 : (runProg 6 (evenMask 217) (s35211,get4 s35211 0) p35211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h42 h64 h68 h78 h84 h90 h93 h106 h107 h116 h118 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4841,Z926,Z926⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R u116 Z2645 116),(R (R Z6852 u4 4) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u78 Z293 78),Z3858,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1163 71),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R (R Z5774 u42 42) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7140,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4214 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨Z2262,Z6294,Z2262,Z2262⟩,⟨Z3120,(R Z7734 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4565 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),(R Z5417 u90 90),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2455,(R (R Z6772 u4 4) u68 68),Z2455,Z2455⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z4867 u42 42) u106 106),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1921,(R (R Z5670 u42 42) u106 106),Z1921,Z1921⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6874 u4 4) u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R Z5182 u84 84),Z1210,Z1210⟩,⟨Z2058,Z5827,Z2058,Z2058⟩,⟨(R u57 Z2942 57),Z7398,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z576,(R Z4292 u90 90),Z576,Z576⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5321 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2313,(R Z6558 u28 28),Z2313,Z2313⟩,⟨(R Z3235 u64 64),Z7788,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z783,(R (R Z4587 u42 42) u106 106),Z783,Z783⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨Z2486,(R (R Z6790 u4 4) u68 68),Z2486,Z2486⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5075 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1952,(R (R Z5716 u42 42) u106 106),Z1952,Z1952⟩,⟨(R (R Z2770 u118 118) u125 125),Z6956,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3998,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5214,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7495,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),Z4422,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u93 Z1582 93),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2348,(R (R Z6731 u4 4) u68 68),Z2348,Z2348⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z5490,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2506,(R (R Z6811 u4 4) u68 68),Z2506,Z2506⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5117 u42 42) u84 84) u106 106),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2853 120),Z7022,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4138 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z5261,Z1367,Z1367⟩,⟨(R u107 Z2224 107),(R (R Z5994 u4 4) u68 68),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3055 121),Z7556,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4498,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1614,(R Z5393 u90 90),Z1614,Z1614⟩,⟨Z2429,(R (R Z6750 u4 4) u68 68),Z2429,Z2429⟩,Z3337⟩,⟨⟨Z879,(R (R Z4774 u42 42) u106 106),Z879,Z879⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨(R Z2581 u52 52),(R (R Z6833 u4 4) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z4845,Z943,Z943⟩,⟨Z1897,(R (R Z5653 u42 42) u106 106),Z1897,Z1897⟩,⟨Z2658,(R (R Z6858 u4 4) u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R (R Z5779 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u120 Z2914 120),Z7201,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u107 Z535 107),Z4229,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1439,Z5296,Z1439,Z1439⟩,⟨(R u107 Z2275 107),Z6338,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 Z3181 62),(R Z7742 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4570 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5436,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,(R (R Z6778 u4 4) u68 68),Z2463,Z2463⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3706,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z4890,Z1046,Z1046⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨Z2740,(R (R Z6880 u4 4) u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z331 71),Z3884,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R Z5193 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2064 120),Z5834,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2947 57),Z7406,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z584,Z4321,Z584,Z584⟩,⟨Z1553,(R Z5341 u90 90),Z1553,Z1553⟩,⟨Z2320,(R (R Z6716 u4 4) u68 68),Z2320,Z2320⟩,⟨Z3254,Z7820,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z795 78),Z4643,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1728,(R (R Z5465 u42 42) u106 106),Z1728,Z1728⟩,⟨Z2490,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2490,Z2490⟩,Z3491⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3775,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1089,(R (R Z5083 u84 84) u90 90),Z1089,Z1089⟩,⟨Z1959,Z5728,Z1959,Z1959⟩,⟨(R u62 Z2781 62),Z6977,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4010 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5239,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5954 u4 4) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4439,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1586,(R Z5369 u90 90),Z1586,Z1586⟩,⟨(R u126 Z2377 126),(R (R Z6735 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u65 Z847 65),(R Z4751 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5498,Z1768,Z1768⟩,⟨(R u57 Z2515 57),(R (R Z6815 u4 4) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3820,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5125 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5752,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2857 120),Z7031,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z454,(R Z4159 u84 84),Z454,Z454⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨(R u107 Z2233 107),(R (R Z6010 u4 4) u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3059 121),(R Z7578 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4515 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5398 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R (R Z6755 u4 4) u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3373⟩,⟨⟨Z887,(R Z4784 u90 90),Z887,Z887⟩,⟨(R Z1839 u52 52),(R (R Z5610 u42 42) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2586 u52 52),(R (R (R Z6839 u4 4) u28 28) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z4853,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,Z5658,Z1902,Z1902⟩,⟨(R u116 Z2695 116),(R (R Z6863 u4 4) u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3868,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,(R Z5167 u84 84),Z1177,Z1177⟩,⟨Z2043,(R (R Z5785 u42 42) u106 106),Z2043,Z2043⟩,⟨(R u120 Z2924 120),Z7286,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z547,(R Z4264 u90 90),Z547,Z547⟩,⟨(R (R Z1444 u84 84) u90 90),Z5302,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2286,Z6406,Z2286,Z2286⟩,⟨(R u126 Z3202 126),(R Z7754 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4574 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5443,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2477 u64 64),(R (R Z6782 u4 4) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R Z5062 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1931,Z5704,Z1931,Z1931⟩,⟨Z2745,(R Z6922 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z336 7),(R Z3903 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5200 u90 90),Z1235,Z1235⟩,⟨(R u120 Z2070 120),Z5842,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2952 121),(R Z7447 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z593 u68 68),(R (R Z4332 u42 42) u106 106),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1571,(R Z5347 u90 90),Z1571,Z1571⟩,⟨Z2330,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2330,Z2330⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z799 78),Z4658,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1739,(R (R Z5469 u42 42) u106 106),Z1739,Z1739⟩,⟨Z2497,(R (R Z6801 u4 4) u68 68),Z2497,Z2497⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5089 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,Z5734,Z1968,Z1968⟩,⟨Z2825,(R Z6993 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),Z4022,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1355,Z5247,Z1355,Z1355⟩,⟨(R u121 Z2128 121),(R (R Z5970 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7533,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4474 u42 42) u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1591 93),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6740 u4 4) u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3321⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4758 u42 42) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,Z5508,Z1792,Z1792⟩,⟨(R u121 Z2542 121),(R (R Z6822 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩⟩,⟨⟨⟨Z270,Z3824,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5137 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R (R Z5764 u42 42) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z7073,Z2862,Z2862⟩⟩,⟨⟨(R u78 Z477 78),(R Z4166 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1377,(R (R Z5271 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u107 Z2238 107),Z6038,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7593 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5403 u90 90),Z1640,Z1640⟩,⟨(R u107 Z2438 107),(R (R Z6760 u4 4) u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3382⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4802,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R (R Z5615 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2611 u118 118),(R (R (R Z6843 u4 4) u28 28) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z4862 u42 42) u106 106),Z969,Z969⟩,⟨Z1911,(R (R Z5665 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6868 u4 4) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3876,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,(R Z5174 u84 84),Z1196,Z1196⟩,⟨(R Z2053 u56 56),Z5822,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2938 57),Z7347,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4283 u90 90),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u93 Z1485 93),(R Z5314 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2296,(R Z6534 u28 28),Z2296,Z2296⟩,⟨Z3231,(R Z7762 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z768,(R (R Z4582 u42 42) u106 106),Z768,Z768⟩,⟨(R u65 Z1701 65),Z5450,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,(R (R Z6786 u4 4) u68 68),Z2481,Z2481⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1064 93),(R Z5069 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1946,(R (R Z5711 u42 42) u106 106),Z1946,Z1946⟩,⟨Z2764,Z6940,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),Z3947,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R Z5206 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2074,Z5849,Z2074,Z2074⟩,⟨(R u121 Z2957 121),Z7458,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z597 u68 68),Z4347,(R Z597 u68 68),(R Z597 u68 68)⟩,⟨Z1578,(R Z5355 u90 90),Z1578,Z1578⟩,⟨(R Z2344 u125 125),(R (R Z6726 u4 4) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3291 126)⟩,⟨⟨Z804,Z4670,Z804,Z804⟩,⟨Z1757,Z5482,Z1757,Z1757⟩,⟨Z2502,(R (R Z6807 u4 4) u68 68),Z2502,Z2502⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3787,Z194,Z194⟩,⟨Z1103,(R Z5096 u84 84),Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z5739,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2848 u56 56),(R Z6998 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4046,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5254,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2220 107),(R (R Z5986 u4 4) u68 68),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3033 57),Z7543,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4484,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1597,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1597,Z1597⟩,⟨Z2404,(R (R Z6744 u4 4) u68 68),Z2404,Z2404⟩,Z3326⟩,⟨⟨Z869,(R Z4768 u90 90),Z869,Z869⟩,⟨(R u107 Z1802 107),Z5597,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2550 121),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩⟩,⟨⟨⟨Z289,Z3835,Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5144 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R (R Z5769 u42 42) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,Z7089,Z2866,Z2866⟩⟩,⟨⟨(R Z515 u43 43),(R Z4184 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,(R (R Z5276 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R u116 Z3106 116),(R Z7691 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4561 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,(R Z5410 u90 90),Z1652,Z1652⟩,⟨(R u107 Z2444 107),(R (R Z6766 u4 4) u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3388⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4828 u42 42) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),Z5627,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2635 u52 52),(R (R Z6848 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,Z4842,Z928,Z928⟩,⟨Z1879,Z5638,Z1879,Z1879⟩,⟨(R u116 Z2646 116),(R (R Z6853 u4 4) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z296,Z3859,Z296,Z296⟩,⟨(R u71 Z1165 71),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R Z5775 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7159,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z525,(R (R Z4215 u42 42) u106 106),Z525,Z525⟩,⟨Z1426,Z5291,Z1426,Z1426⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6310 u28 28),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4566 u42 42) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,(R (R Z6773 u4 4) u68 68),Z2458,Z2458⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z4877,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1922,(R (R Z5671 u42 42) u106 106),Z1922,Z1922⟩,⟨Z2719,(R (R Z6875 u4 4) u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5185 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),Z5828,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2944 57),Z7402,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z578,(R Z4294 u90 90),Z578,Z578⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5323 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2316,Z6678,Z2316,Z2316⟩,⟨Z3244,Z7791,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z785 78),Z4623,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1713,Z5460,Z1713,Z1713⟩,⟨Z2487,(R (R Z6792 u4 4) u68 68),Z2487,Z2487⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z1079,Z1079⟩,⟨Z1954,Z5725,Z1954,Z1954⟩,⟨(R Z2771 u125 125),Z6958,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4002,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5216,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2100 57),Z5868,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7496,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4430 u42 42) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1583 93),(R Z5365 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 Z2351 62),(R (R Z6732 u4 4) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z840 65),Z4691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z5492,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,(R (R Z6812 u4 4) u68 68),Z2507,Z2507⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5119 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z5746,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2854 120),Z7023,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z436,(R Z4142 u84 84),Z436,Z436⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R u107 Z2225 107),(R (R Z5998 u4 4) u68 68),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7558,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4506,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5395 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R (R Z6751 u4 4) u68 68),Z2430,Z2430⟩,Z3339⟩,⟨⟨Z880,Z4778,Z880,Z880⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨(R Z2582 u52 52),(R (R Z6834 u4 4) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,Z4847,Z954,Z954⟩,⟨Z1898,Z5655,Z1898,Z1898⟩,⟨Z2665,(R (R Z6859 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2032,(R (R Z5781 u42 42) u106 106),Z2032,Z2032⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7238 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u107 Z538 107),Z4230,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5297,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),Z6354,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 Z3191 62),(R Z7743 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4571 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5437,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2467,(R (R Z6779 u4 4) u68 68),Z2467,Z2467⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u29 29),(R (R Z5057 u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1927,Z5683,Z1927,Z1927⟩,⟨Z2741,(R (R Z6882 u4 4) u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5195 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2067,Z5837,Z2067,Z2067⟩,⟨(R u57 Z2948 57),Z7408,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z585,Z4322,Z585,Z585⟩,⟨Z1560,(R (R (R Z5342 u42 42) u90 90) u106 106),Z1560,Z1560⟩,⟨Z2321,(R (R Z6718 u4 4) u68 68),Z2321,Z2321⟩,⟨Z3256,Z7834,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z796 78),Z4647,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1733 u42 42),(R (R Z5466 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2491,(R (R Z6797 u4 4) u68 68),Z2491,Z2491⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z1092,(R (R Z5084 u84 84) u90 90),Z1092,Z1092⟩,⟨Z1961,Z5730,Z1961,Z1961⟩,⟨(R u62 Z2789 62),Z6979,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4011 u42 42) u106 106),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1312 u28 28),Z5240,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5958 u4 4) u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4442,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1588,(R Z5371 u90 90),Z1588,Z1588⟩,⟨(R u126 Z2382 126),(R (R Z6737 u4 4) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z849 65),(R (R Z4752 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5501,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2518 57),(R (R Z6817 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R Z5761 u42 42) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2858 120),Z7037,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4160 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1373,Z5267,Z1373,Z1373⟩,⟨(R u107 Z2234 107),(R (R Z6014 u4 4) u68 68),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7588 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4516 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1637,(R Z5399 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2434 107),(R (R Z6756 u4 4) u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3375⟩,⟨⟨Z897,(R (R (R Z4789 u42 42) u90 90) u106 106),Z897,Z897⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5611 u42 42) u106 106),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u116 Z2589 116),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z4855,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,Z5659,Z1903,Z1903⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6864 u4 4) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z3873,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨Z2048,(R (R Z5788 u42 42) u106 106),Z2048,Z2048⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7301,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z550,(R Z4266 u90 90),Z550,Z550⟩,⟨(R Z1445 u84 84),Z5308,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2287,(R Z6410 u28 28),Z2287,Z2287⟩,⟨(R u126 Z3205 126),(R Z7755 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4575 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5444 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2478 u64 64),(R (R (R Z6783 u4 4) u28 28) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R (R Z5063 u42 42) u84 84) u106 106),Z1056,Z1056⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨Z2757,Z6926,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z3915,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5201 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z5843,Z2071,Z2071⟩,⟨(R u121 Z2953 121),(R Z7449 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z594 u68 68),Z4339,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1572,(R Z5350 u90 90),Z1572,Z1572⟩,⟨Z2332,(R (R Z6723 u4 4) u68 68),Z2332,Z2332⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z800 78),Z4659,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1744,(R (R Z5471 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2498,(R (R Z6802 u4 4) u68 68),Z2498,Z2498⟩,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5092 u42 42) u84 84) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1971 u118 118),Z5736,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4030,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5248 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u107 Z2216 107),(R (R Z5974 u4 4) u68 68),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3022 57),Z7534,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4475 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1592 93),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6741 u4 4) u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3322⟩,⟨⟨Z859,(R Z4760 u84 84),Z859,Z859⟩,⟨(R u107 Z1793 107),(R (R Z5588 u42 42) u106 106),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2544 121),(R (R Z6823 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩⟩,⟨⟨⟨Z286,Z3825,Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R (R Z5766 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7078,Z2863,Z2863⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4170 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1384,(R (R Z5272 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z6150,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4551,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1642,(R Z5404 u90 90),Z1642,Z1642⟩,⟨(R u107 Z2439 107),(R (R Z6761 u4 4) u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3384⟩,⟨⟨(R Z913 u84 84),(R (R Z4803 u42 42) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R (R Z5616 u42 42) u106 106),Z1849,Z1849⟩,⟨Z2613,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2613,Z2613⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z4863 u42 42) u106 106),Z971,Z971⟩,⟨Z1914,(R (R Z5666 u42 42) u106 106),Z1914,Z1914⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6869 u4 4) u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3877,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1199,(R Z5176 u84 84),Z1199,Z1199⟩,⟨(R Z2054 u56 56),Z5823,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2939 57),(R Z7354 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4284 u90 90),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u93 Z1487 93),(R Z5316 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2297,(R Z6546 u28 28),Z2297,Z2297⟩,⟨(R Z3232 u64 64),(R Z7763 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z777,(R (R Z4583 u42 42) u106 106),Z777,Z777⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R (R Z6787 u4 4) u68 68),Z2482,Z2482⟩,Z3443⟩⟩,⟨⟨⟨(R Z61 u4 4),Z3757,(R Z61 u4 4),(R Z61 u4 4)⟩,⟨(R u93 Z1067 93),(R Z5071 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1948,(R (R Z5712 u42 42) u106 106),Z1948,Z1948⟩,⟨(R (R Z2766 u118 118) u125 125),Z6946,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5207 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u120 Z2075 120),Z5852,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2961 121),Z7482,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u68 68),Z4350,(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R Z1579 u29 29),(R Z5357 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2345 u125 125),(R (R Z6727 u4 4) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z809,Z4674,Z809,Z809⟩,⟨(R Z1759 u106 106),Z5484,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2503,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2503,Z2503⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5097 u84 84),Z1105,Z1105⟩,⟨(R Z1976 u118 118),Z5741,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2849 u56 56),(R Z7000 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4123 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5257,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2221 107),(R (R (R Z5989 u4 4) u28 28) u68 68),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3045 121),Z7546,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4486,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1598,(R (R (R Z5381 u42 42) u90 90) u106 106),Z1598,Z1598⟩,⟨Z2405,(R (R Z6745 u4 4) u68 68),Z2405,Z2405⟩,Z3327⟩,⟨⟨Z873,Z4769,Z873,Z873⟩,⟨(R u107 Z1808 107),(R (R Z5598 u42 42) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2551 121),(R (R Z6830 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3837,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),(R Z5146 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z5770 u42 42) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z7103,Z2868,Z2868⟩⟩,⟨⟨(R Z518 u43 43),(R Z4187 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨Z2259,Z6246,Z2259,Z2259⟩,⟨(R u116 Z3114 116),(R Z7692 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4562 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),(R Z5411 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u107 Z2446 107),(R (R Z6768 u4 4) u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3390⟩,⟨⟨Z917,Z4836,Z917,Z917⟩,⟨(R u116 Z1858 116),Z5628,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2637 u52 52),(R (R Z6849 u4 4) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z4843,Z932,Z932⟩,⟨Z1893,Z5639,Z1893,Z1893⟩,⟨(R u116 Z2647 116),(R (R Z6856 u4 4) u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z5777 u42 42) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2912 120),Z7163,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4216 u42 42) u106 106),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨(R u107 Z2273 107),Z6330,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7736 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4567 u42 42) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R (R Z5433 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,(R (R Z6775 u4 4) u68 68),Z2459,Z2459⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z4885,Z1023,Z1023⟩,⟨Z1923,Z5680,Z1923,Z1923⟩,⟨Z2722,(R (R Z6877 u4 4) u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z329 71),Z3882,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R Z5188 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2061,Z5830,Z2061,Z2061⟩,⟨(R u57 Z2945 57),Z7404,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z579,(R Z4307 u90 90),Z579,Z579⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5325 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2318,Z6690,Z2318,Z2318⟩,⟨Z3246,Z7812,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z787 78),Z4628,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1724,Z5462,Z1724,Z1724⟩,⟨Z2488,(R (R Z6793 u4 4) u68 68),Z2488,Z2488⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5080 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1955,Z5726,Z1955,Z1955⟩,⟨(R u62 Z2777 62),(R Z6972 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4004,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,Z5236,Z1296,Z1296⟩,⟨(R u57 Z2102 57),Z5871,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7498,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4431 u42 42) u106 106),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1584,(R Z5367 u90 90),Z1584,Z1584⟩,⟨(R u62 Z2356 62),(R (R Z6733 u4 4) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z5494,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2509 57),(R (R Z6813 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5120 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z5748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2855 120),Z7024,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z440,(R (R (R Z4150 u42 42) u84 84) u106 106),Z440,Z440⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R u107 Z2228 107),(R (R Z6002 u4 4) u68 68),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3057 121),Z7560,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4510,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5396 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R (R Z6753 u4 4) u68 68),Z2431,Z2431⟩,Z3341⟩,⟨⟨Z881,Z4782,Z881,Z881⟩,⟨Z1823,Z5607,Z1823,Z1823⟩,⟨(R Z2584 u52 52),(R (R Z6835 u4 4) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z4848,Z958,Z958⟩,⟨Z1899,Z5656,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6860 u4 4) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z3864,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5165 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R (R Z5782 u42 42) u106 106),Z2035,Z2035⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7251 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z540,Z4247,Z540,Z540⟩,⟨(R (R Z1442 u84 84) u90 90),Z5299,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2277 107),(R Z6362 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7745 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4572 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5438,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z6780 u4 4) u68 68),Z2472,Z2472⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u93 Z1051 93),(R Z5058 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨Z2743,Z6911,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z333 71),Z3886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z5197 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2068 120),Z5839,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2949 121),Z7410,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z588,(R (R Z4330 u42 42) u106 106),Z588,Z588⟩,⟨Z1562,(R Z5344 u90 90),Z1562,Z1562⟩,⟨Z2323,(R (R Z6719 u4 4) u68 68),Z2323,Z2323⟩,Z3257⟩,⟨⟨(R u78 Z797 78),Z4650,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1734 u42 42),(R (R Z5467 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2493,(R (R Z6798 u4 4) u68 68),Z2493,Z2493⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R Z5086 u84 84) u90 90),Z1095,Z1095⟩,⟨Z1963,Z5731,Z1963,Z1963⟩,⟨(R u62 Z2790 62),Z6986,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5241,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5962 u4 4) u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,(R Z7527 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4443,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1589,(R Z5372 u90 90),Z1589,Z1589⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3317⟩,⟨⟨(R u65 Z851 65),(R Z4753 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R u121 Z2538 121),(R (R Z6818 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3822,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5132 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2859 120),Z7047,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4162 u84 84),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1374,(R (R Z5269 u42 42) u106 106),Z1374,Z1374⟩,⟨(R u107 Z2236 107),(R (R Z6018 u4 4) u68 68),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3071,(R Z7589 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z705,Z4526,Z705,Z705⟩,⟨Z1638,(R Z5401 u90 90),Z1638,Z1638⟩,⟨Z2435,(R (R Z6757 u4 4) u68 68),Z2435,Z2435⟩,Z3378⟩,⟨⟨Z909,(R Z4793 u90 90),Z909,Z909⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5612 u42 42) u106 106),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u116 Z2590 116),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z4860 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,Z5662,Z1905,Z1905⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6865 u4 4) u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z3874,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,(R Z5172 u84 84),Z1184,Z1184⟩,⟨(R Z2051 u56 56),Z5817,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2935 57),Z7337,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z553,(R (R (R Z4274 u42 42) u90 90) u106 106),Z553,Z553⟩,⟨(R (R Z1446 u84 84) u90 90),Z5309,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2294 u106 106),Z6446,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7758 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z754,(R (R Z4576 u42 42) u106 106),Z754,Z754⟩,⟨(R u65 Z1698 65),Z5446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),(R (R Z6784 u4 4) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1058 93),(R Z5065 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1943,(R (R Z5709 u42 42) u106 106),Z1943,Z1943⟩,⟨Z2758,Z6932,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),Z3931,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R Z5202 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2072 120),Z5845,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2955 121),Z7456,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z595,Z4342,Z595,Z595⟩,⟨(R Z1574 u29 29),(R Z5352 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2336,(R (R Z6724 u4 4) u68 68),Z2336,Z2336⟩,(R Z3261 u125 125)⟩,⟨⟨Z801,Z4660,Z801,Z801⟩,⟨Z1750,(R (R Z5472 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2499,(R (R Z6803 u4 4) u68 68),Z2499,Z2499⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5094 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1973 u118 118),Z5737,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2842,(R Z6996 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z402 1),Z4035,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,Z5250,Z1361,Z1361⟩,⟨(R u107 Z2217 107),(R (R Z5978 u4 4) u68 68),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3029 57),Z7536,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4476 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u93 Z1594 93),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2401,(R (R Z6742 u4 4) u68 68),Z2401,Z2401⟩,Z3323⟩,⟨⟨Z864,(R Z4762 u84 84),Z864,Z864⟩,⟨(R u107 Z1796 107),Z5590,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2547 121),(R (R Z6824 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3830,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),(R Z5140 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R (R Z5767 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z7082,Z2864,Z2864⟩⟩,⟨⟨Z493,(R Z4182 u84 84),Z493,Z493⟩,⟨Z1386,(R (R Z5273 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u107 Z2240 107),(R Z6194 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7629,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4558 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5406 u90 90),Z1649,Z1649⟩,⟨(R u107 Z2440 107),(R (R Z6763 u4 4) u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3385⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4807,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z5625,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2626,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2626,Z2626⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4864 u42 42) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R (R Z5667 u42 42) u106 106),Z1919,Z1919⟩,⟨(R u116 Z2706 116),(R (R Z6871 u4 4) u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3878,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R Z5179 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z5824,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2940 57),Z7364,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z573,(R Z4286 u90 90),Z573,Z573⟩,⟨(R u93 Z1490 93),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2300,(R Z6550 u28 28),Z2300,Z2300⟩,⟨(R Z3233 u64 64),(R Z7765 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4584 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5454 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R (R Z6788 u4 4) u68 68),Z2484,Z2484⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5072 u84 84),Z1072,Z1072⟩,⟨Z1949,(R (R Z5713 u42 42) u106 106),Z1949,Z1949⟩,⟨(R (R Z2767 u118 118) u125 125),Z6950,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z360 u4 4),(R Z3978 u84 84),(R Z360 u4 4),(R Z360 u4 4)⟩,⟨(R u121 Z1276 121),Z5211,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2076 120),Z5856,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2962 121),Z7492,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨(R u93 Z1580 93),(R Z5359 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2346 u125 125),(R (R Z6728 u4 4) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u1 Z814 1),Z4679,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5486,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2504,(R (R Z6809 u4 4) u68 68),Z2504,Z2504⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3791,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5098 u84 84),Z1108,Z1108⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨(R Z2850 u56 56),Z7003,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4126 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z5258 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2222 107),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7549,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4490,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1604,(R Z5391 u90 90),Z1604,Z1604⟩,⟨(R Z2423 u43 43),(R (R Z6747 u4 4) u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3333⟩,⟨⟨Z875,Z4772,Z875,Z875⟩,⟨Z1814,Z5600,Z1814,Z1814⟩,⟨Z2556,(R (R Z6831 u4 4) u68 68),Z2556,Z2556⟩,Z3574⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3841,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1158 71),(R Z5147 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R (R Z5772 u42 42) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,Z7106,Z2877,Z2877⟩⟩,⟨⟨(R Z519 u43 43),(R Z4190 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,Z5286,Z1391,Z1391⟩,⟨Z2260,(R Z6254 u28 28),Z2260,Z2260⟩,⟨(R u116 Z3115 116),(R Z7693 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4563 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u94 94),(R Z5413 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2451,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2451,Z2451⟩,Z3397⟩,⟨⟨Z919,Z4838,Z919,Z919⟩,⟨(R u116 Z1861 116),Z5633,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2642 116),(R (R Z6850 u4 4) u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z4844,Z940,Z940⟩,⟨Z1894,Z5642,Z1894,Z1894⟩,⟨(R u116 Z2649 116),(R (R Z6857 u4 4) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3861,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,(R (R Z5778 u42 42) u106 106),Z2024,Z2024⟩,⟨(R u120 Z2913 120),Z7167,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u107 Z529 107),Z4223,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1430,Z5294,Z1430,Z1430⟩,⟨(R u107 Z2274 107),Z6334,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4568 u42 42) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5435,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R (R Z6776 u4 4) u68 68),Z2461,Z2461⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),Z4887,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨Z2735,(R (R Z6878 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5192 u84 84),Z1222,Z1222⟩,⟨(R u120 Z2062 120),Z5833,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2946 57),Z7405,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z582,(R Z4311 u90 90),Z582,Z582⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5326 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2319,(R (R Z6713 u4 4) u68 68),Z2319,Z2319⟩,⟨Z3247,Z7818,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z788 78),Z4636,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1725,Z5463,Z1725,Z1725⟩,⟨Z2489,(R (R Z6795 u4 4) u68 68),Z2489,Z2489⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5081 u84 84) u90 90),Z1088,Z1088⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,⟨(R u62 Z2780 62),Z6976,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4007,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5237 u42 42) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2105 u42 42) u43 43),(R (R Z5875 u4 4) u68 68),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7500,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4432 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1585,(R Z5368 u90 90),Z1585,Z1585⟩,⟨(R u62 Z2362 62),(R (R Z6734 u4 4) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R (R Z6814 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5121 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z5749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2856 120),Z7026,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z443,(R (R (R Z4151 u42 42) u84 84) u106 106),Z443,Z443⟩,⟨Z1370,Z5264,Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R (R Z6006 u4 4) u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7565,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4514 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5397 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2432 107),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3372⟩,⟨⟨Z882,Z4783,Z882,Z882⟩,⟨Z1829,(R (R Z5609 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2585,(R (R Z6838 u4 4) u68 68),Z2585,Z2585⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R Z4849 u42 42) u106 106),Z961,Z961⟩,⟨Z1900,Z5657,Z1900,Z1900⟩,⟨(R u116 Z2694 116),(R (R Z6862 u4 4) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5166 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R (R Z5784 u42 42) u106 106),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7284,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z546,(R Z4254 u90 90),Z546,Z546⟩,⟨(R Z1443 u90 90),Z5301,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2278 107),Z6382,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3200 126),(R Z7747 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4573 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5439,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2475 u64 64),(R (R Z6781 u4 4) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z5060 u84 84),Z1053,Z1053⟩,⟨Z1930,Z5694,Z1930,Z1930⟩,⟨Z2744,Z6920,Z2744,Z2744⟩⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,⟨(R Z1229 u84 84),(R (R (R Z5198 u42 42) u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2069,Z5841,Z2069,Z2069⟩,⟨(R u121 Z2951 121),(R Z7434 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z591,(R (R Z4331 u42 42) u106 106),Z591,Z591⟩,⟨Z1563,(R Z5346 u90 90),Z1563,Z1563⟩,⟨Z2325,(R (R Z6720 u4 4) u68 68),Z2325,Z2325⟩,(R Z3258 u125 125)⟩,⟨⟨(R u78 Z798 78),Z4654,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1737 u42 42),(R (R Z5468 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2495,(R (R Z6799 u4 4) u68 68),Z2495,Z2495⟩,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨(R u62 Z2792 62),(R Z6992 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R (R Z5966 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z7532,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4448,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1590 93),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2388 126),(R (R Z6739 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3319⟩,⟨⟨(R u65 Z853 65),(R Z4756 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),Z5505,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2541 121),(R (R Z6821 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3823,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R Z5763 u42 42) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2860 120),Z7068,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4165 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1375,(R (R Z5270 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u107 Z2237 107),(R (R Z6026 u4 4) u68 68),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7591 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4527,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1639,(R Z5402 u90 90),Z1639,Z1639⟩,⟨Z2437,(R (R Z6759 u4 4) u68 68),Z2437,Z2437⟩,Z3380⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4801,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5613 u42 42) u106 106),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u116 Z2602 116),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R (R Z4861 u42 42) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1909,(R (R Z5664 u42 42) u106 106),Z1909,Z1909⟩,⟨(R u116 Z2700 116),(R (R Z6866 u4 4) u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R Z5173 u84 84),Z1193,Z1193⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R u57 Z2936 57),(R Z7343 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z559,(R (R (R Z4275 u42 42) u90 90) u106 106),Z559,Z559⟩,⟨(R u93 Z1484 93),Z5312,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2295,Z6490,Z2295,Z2295⟩,⟨Z3211,(R Z7759 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z758,(R (R Z4581 u42 42) u106 106),Z758,Z758⟩,⟨(R u65 Z1700 65),Z5448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),(R (R Z6785 u4 4) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1060 93),(R Z5066 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1945,(R (R Z5710 u42 42) u106 106),Z1945,Z1945⟩,⟨Z2761,Z6934,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3935 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R Z5204 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2073 120),Z5848,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2956 121),Z7457,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z596 u68 68),Z4346,(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R Z1577 u29 29),(R (R (R Z5353 u42 42) u90 90) u106 106),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2342 u125 125),(R (R Z6725 u4 4) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨Z803,Z4666,Z803,Z803⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨Z2501,(R (R Z6806 u4 4) u68 68),Z2501,Z2501⟩,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5095 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u118 118),Z5738,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2843,(R Z6997 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z415 65),Z4042,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),Z5252,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2219 107),(R (R Z5982 u4 4) u68 68),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3031 57),Z7538,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4482,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1595 93),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2403,(R (R Z6743 u4 4) u68 68),Z2403,Z2403⟩,Z3325⟩,⟨⟨Z866,(R Z4766 u84 84),Z866,Z866⟩,⟨(R u107 Z1799 107),Z5591,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2548 121),(R (R Z6826 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3833,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R (R Z5768 u42 42) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2865,Z7086,Z2865,Z2865⟩⟩,⟨⟨Z514,(R Z4183 u84 84),Z514,Z514⟩,⟨Z1388,(R (R Z5275 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z6214,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u116 Z3105 116),(R Z7688 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4559 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,(R Z5407 u90 90),Z1651,Z1651⟩,⟨Z2441,(R (R Z6765 u4 4) u68 68),Z2441,Z2441⟩,Z3386⟩,⟨⟨(R Z915 u90 90),Z4826,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1852 116),Z5626,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2632,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2632,Z2632⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z4866 u42 42) u106 106),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1920,(R (R Z5668 u42 42) u106 106),Z1920,Z1920⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6873 u4 4) u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z3879,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R Z5181 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2057,Z5826,Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z7389,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z575,(R Z4290 u90 90),Z575,Z575⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5319 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2310,(R Z6554 u28 28),Z2310,Z2310⟩,⟨(R Z3234 u64 64),Z7787,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4586 u42 42) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,Z5456,Z1706,Z1706⟩,⟨Z2485,(R (R Z6789 u4 4) u68 68),Z2485,Z2485⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5073 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1951,(R (R Z5715 u42 42) u106 106),Z1951,Z1951⟩,⟨(R (R Z2769 u118 118) u125 125),Z6954,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R Z5212 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z5858,Z2078,Z2078⟩,⟨(R u121 Z2963 121),Z7493,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4367,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1581 93),(R Z5362 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2347 u125 125),(R (R Z6730 u4 4) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z817 1),Z4686,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5487,Z1761,Z1761⟩,⟨Z2505,(R (R Z6810 u4 4) u68 68),Z2505,Z2505⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3792,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5100 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2852 120),Z7010,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4128 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5260,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2223 107),(R (R (R Z5991 u4 4) u28 28) u68 68),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3048 121),Z7554,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4494,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1606,(R Z5392 u90 90),Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R (R Z6749 u4 4) u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3334⟩,⟨⟨Z877,Z4773,Z877,Z877⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨Z2560,(R (R Z6832 u4 4) u68 68),Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R u71 Z1161 71),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z5773 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7124,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z522,Z4206,Z522,Z522⟩,⟨Z1392,Z5287,Z1392,Z1392⟩,⟨Z2261,Z6270,Z2261,Z2261⟩,⟨(R u116 Z3117 116),(R Z7694 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4564 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u94 94),(R Z5414 u90 90),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2454,(R (R Z6771 u4 4) u68 68),Z2454,Z2454⟩,Z3412⟩,⟨⟨Z922,(R (R Z4839 u42 42) u106 106),Z922,Z922⟩,⟨(R Z1866 u68 68),Z5634,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 Z2643 116),(R (R Z6851 u4 4) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35211 ok35211)
