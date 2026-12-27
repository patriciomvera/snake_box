import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s23205 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14362435670) (lf 90117) (lf 90117)) (node (lf 1333122666856742920) (lf 8412679173491640680512) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1843401) (lf 855766399552307222) (lf 1843401) (lf 1843401)) (lf 16712130775)) (node (node (lf 24740957921293) (lf 963886874261880856) (lf 24740957921293) (lf 24740957921293)) (node (lf 12349489316) (lf 9150593983432754987092) (lf 12349489316) (lf 12349489316)) (node (lf 48934106505241) (lf 747687705076613156) (lf 48934106505241) (lf 48934106505241)) (lf 3244315)) (node (node (lf 47832447000599) (lf 8412634117704157593628) (lf 47832447000599) (lf 47832447000599)) (node (lf 141300197695649) (lf 828750301493461000) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926440472734) (lf 972885284000301124) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440993)) (node (node (lf 14966841503) (lf 7822338321638029361206) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8191029985643268849676) (lf 48933166964805) (lf 48933166964805)) (lf 1108012517094375590) (lf 10469212171))) (node (node (node (lf 1335435) (lf 15301959780) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 8412634141893413404744) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308438262711230546) (lf 828753601236353050) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905708208312)) (node (node (lf 1302673) (lf 15301640216) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 1035951066443415642) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 999889284209819684) (lf 119311441764553) (lf 119311441764553)) (lf 3522861)) (node (node (lf 1261056276323049480) (lf 125354795368476) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 14161600707) (lf 6494001586253917896712) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 8191246189211708604484) (lf 15101304993) (lf 15101304993)) (lf 3391859)) (node (node (lf 1008894837821505680) (lf 123157516910646) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564270217) (lf 828753600296828940) (lf 14564270217) (lf 14564270217)) (lf 15973761194) (lf 1008906381149601846))) (node (node (node (lf 13221601413) (lf 918828887084204056) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 9150620998433449492552) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 7969732118148251156512) (lf 52232775720983) (lf 52232775720983)) (lf 2105569)) (node (node (lf 2214731785) (lf 7084369465202851627036) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124557991190806554) (lf 101166210834470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 1071957877524906022) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195205)) (node (node (lf 10478164998020239958042) (lf 9150449846254446313516) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125907840311491) (lf 7969786148149640167432) (lf 125907840311491) (lf 125907840311491)) (lf 1859747) (lf 3506557)) (node (node (lf 8338730055520019054755) (lf 14227767354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738501) (lf 7453376395475658784780) (lf 14832738501) (lf 14832738501)) (lf 2105583) (lf 1035933476472012864))) (node (node (node (lf 79791760533807327459983364) (lf 900825483422728216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460911) (lf 8412724216084984234060) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 101165808025632) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 1269907) (lf 864776896402423836) (lf 1269907) (lf 1269907)) (node (lf 105565935550638) (lf 7453160220494521352200) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101304989) (lf 7231979454286396899370) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 6375612447) (lf 11543461932) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 7453367386077380771848) (lf 56630687899719) (lf 56630687899719)) (lf 61029942616135) (lf 123154631229464)) (node (node (lf 819750800901554310) (lf 8412616123096857378880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 738672809240461334) (lf 16040714443) (lf 16040714443)) (lf 2023635) (lf 13691347020)))) (node (node (node (node (lf 286739) (lf 136348502523994) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 12885639232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 891795196571336726) (lf 1728595) (lf 1728595)) (lf 16577650871)) (node (node (lf 81000834017446539126980612) (lf 1117009263874179096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 125358553464916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 828759099465662500) (lf 53332287332377) (lf 53332287332377)) (lf 3440925)) (node (node (lf 118209782210711) (lf 954848888949997596) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231053472) (lf 8191075019440519381000) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457348696) (lf 108864000032838) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375461)) (node (node (lf 53328528777241) (lf 954863182601158710) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 6493947545257412608012) (lf 48933166964745) (lf 48933166964745)) (lf 57731273498697) (lf 11543085067))) (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 7896161336625625464904) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 8191102050933888303130) (lf 119311307530437) (lf 119311307530437)) (lf 1007725)) (node (node (lf 1433739) (lf 774704901707366428) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 15435874394) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 8191120071929467584550) (lf 136903762043081) (lf 136903762043081)) (lf 3522871)) (node (node (lf 50031738724379) (lf 100067101294636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 7305658325498614562824) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 1071964470836527172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424633)) (node (node (lf 1008911880453062800) (lf 136351656640566) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 6494019602851450667020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7315693645) (lf 1035927979182309430))) (node (node (node (lf 1105927) (lf 1116987273641295896) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 954875277229064268) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 828753601639006240) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 10805715085) (lf 8486322014807327686684) (lf 10805715085) (lf 10805715085)) (node (lf 4362575917) (lf 6051162634893771505672) (lf 4362575917) (lf 4362575917)) (node (lf 6510321755) (lf 855775195645329446) (lf 6510321755) (lf 6510321755)) (lf 3227975)) (node (node (lf 10805813403) (lf 8486403088396713525292) (lf 10805813403) (lf 10805813403)) (node (lf 125908377215173) (lf 891813890416492552) (lf 125908377215173) (lf 125908377215173)) (lf 107598678076773038304280644) (lf 85770966892568)) (node (node (lf 125905692565667) (lf 125351037190202) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 8781650055176219508748) (lf 990904631520952460) (lf 990904631520952460)) (lf 17181819056) (lf 12886040640))) (node (node (node (lf 109960357789828) (lf 1035933474257109016) (lf 109960357789828) (lf 109960357789828)) (node (lf 864788446912544912) (lf 8486529206778466173004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076770979996205891734) (lf 882793494874718240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 6125012661583527231496) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008927826794610844) (lf 855780693203468336) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490133)) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 8781532959386884407304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 108203214782563847118798886) (lf 136348502523928)) (node (node (lf 8486322024707295297670) (lf 7822338327135587500096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214409) (lf 7969741119849947774998) (lf 13893214409) (lf 13893214409)) (lf 1728691) (lf 1026937272601968724)))) (node (node (node (node (lf 1138821) (lf 1035951068658057312) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 828750302701420570) (lf 14430150867) (lf 14430150867)) (lf 1693419988264583272)) (node (node (lf 7526974222789667537028) (lf 1035945568885194776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 8412724221582542372950) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 855785095276511268) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 963870386419851398) (lf 117658213859356) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033730115) (lf 6493992579054663139336) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 118759604682840) (lf 15101321437) (lf 15101321437)) (lf 3506533)) (node (node (lf 87045020344130017658339344) (lf 8412679167994082541622) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 7305604284502109274124) (lf 57729259970569) (lf 57729259970569)) (lf 7047274569) (lf 918834388602028086))) (node (node (node (lf 2483134469) (lf 16643981323) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 116561655005256) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916741) (lf 909828290133966874) (lf 14295916741) (lf 14295916741)) (lf 892989)) (node (node (lf 1695879) (lf 7822194192156302082076) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 792724800862027814) (lf 136904298930377) (lf 136904298930377)) (lf 3309887)) (node (node (lf 711654513434574986) (lf 1026915279751823404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 6494019600652427411464) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 8781650087062056714310) (lf 15504023779) (lf 15504023779)) (lf 3539321)) (node (node (lf 11476967587) (lf 1116998268757737530) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 765688909446594572) (lf 1679437) (lf 1679437)) (lf 1648378493358686254) (lf 12214255627))) (node (node (node (lf 1122439) (lf 1026920777309929496) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 9150539935839179931724) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 828759099197227040) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 11879456905) (lf 954848888547131420) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 8190984947447971807240) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 8191246172719034187814) (lf 6510321749) (lf 6510321749)) (lf 3457353)) (node (node (lf 10805813389) (lf 8265060173910305767468) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182341) (lf 101164197412872) (lf 125908377182341) (lf 125908377182341)) (lf 107598678076773038304034852) (lf 105562176487448)) (node (node (lf 15369281669) (lf 1035953265466703930) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 7010456384819777716246) (lf 7449731143) (lf 7449731143)) (lf 974931) (lf 1008916277022687304))) (node (node (node (lf 221195) (lf 1008916274136809496) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 136353133035596) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 972865487422292000) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 1286291) (lf 900805693421453340) (lf 1286291) (lf 1286291)) (node (lf 1441187619047702560) (lf 7010456377123196321800) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 105784551419033653416149022) (lf 972874283515314224) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342681)) (node (node (lf 10805829783) (lf 864791188308705334) (lf 10805829783) (lf 10805829783)) (node (lf 127008023044291) (lf 8781541966586139164680) (lf 127008023044291) (lf 127008023044291)) (lf 127008828350631) (lf 819740903148535836)) (node (node (lf 3288653833) (lf 8486421113790339317824) (lf 3288653833) (lf 3288653833)) (node (lf 1695945) (lf 7969786155846221561878) (lf 1695945) (lf 1695945)) (lf 958549) (lf 14227767307)))) (node (node (node (node (lf 1138823) (lf 15033524320) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 136352327729216) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134419) (lf 6493992588950267789338) (lf 14430134419) (lf 14430134419)) (lf 141303956054201)) (node (node (lf 647185) (lf 1026943867054456856) (lf 647185) (lf 647185)) (node (lf 135802102669463) (lf 125358687682646) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048137830297584173128) (lf 855774096133701668) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3195179)) (node (node (lf 48930482233353) (lf 8486511165991677591580) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 7969732104954111623176) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 891817186803892286) (lf 123710025179297) (lf 123710025179297)) (lf 3285391)) (node (node (lf 123708011454623) (lf 1026920777310224438) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564270279) (lf 828750301761896460) (lf 14564270279) (lf 14564270279)) (lf 8121032777) (lf 954863185889493046))) (node (node (node (lf 11074084997) (lf 1026906483658555416) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 123158724870216) (lf 4228259887) (lf 4228259887)) (node (lf 14832804037) (lf 8191210137324945391642) (lf 14832804037) (lf 14832804037)) (lf 2097372)) (node (node (lf 7600842271574581133446) (lf 8486276978811053899804) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 94905178124558541550665770) (lf 136354743648356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962530504) (lf 909828290939273254) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3440961)) (node (node (lf 1286173) (lf 7379562415175108132908) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 8191120055436793167880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892579) (lf 3391869)) (node (node (lf 12013854883) (lf 112156226453562) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601103884) (lf 101164465848332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1958095) (lf 475147))) (node (node (node (lf 1122313) (lf 116553870163992) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1008918473160212556) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 891813892027105312) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 1450129) (lf 10469457948) (lf 1450129) (lf 1450129)) (node (lf 96111964126363120197550110) (lf 828744803935240200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820701) (lf 999890383721447462) (lf 6241820701) (lf 6241820701)) (lf 3293515)) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 7969849198544423469064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 125909249589412) (lf 116557561364504)) (node (node (lf 6912663591) (lf 7527172407557188288576) (lf 6912663591) (lf 6912663591)) (node (lf 1827023) (lf 8191075027137100775446) (lf 1827023) (lf 1827023)) (lf 811059) (lf 954875280517398604))) (node (node (node (lf 1269899) (lf 1008918473160097816) (lf 1269899) (lf 1269899)) (node (lf 12416606373) (lf 1008922871206723668) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348809) (lf 6494001601647080685604) (lf 53332287348809) (lf 53332287348809)) (lf 3490073)) (node (node (lf 1745053) (lf 109961632350236) (lf 1745053) (lf 1745053)) (node (lf 106115691323553) (lf 6051252706886319079432) (lf 106115691323553) (lf 106115691323553)) (node (lf 123160269340878) (lf 999903583229689918) (lf 123160269340878) (lf 123160269340878)) (lf 3277151)) (node (node (lf 12819095707) (lf 7822284278442500816950) (lf 12819095707) (lf 12819095707)) (node (lf 8486466154191170060422) (lf 999873891047030792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 135805189808295) (lf 85770967400476)) (node (node (lf 7046832165) (lf 8486457142587358347328) (lf 7046832165) (lf 7046832165)) (node (lf 13758963857) (lf 999900282413105174) (lf 13758963857) (lf 13758963857)) (lf 8121147447) (lf 1035945571368353878))))) (node (node (node (node (node (lf 155653) (lf 123154631229530) (lf 155653) (lf 155653)) (node (lf 1333122667527831560) (lf 117660629778496) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1646737) (lf 7305793441184017317910) (lf 1646737) (lf 1646737)) (lf 16712130743)) (node (node (lf 42334217805837) (lf 1008922871206674456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 6494019616045590200356) (lf 66526426882073) (lf 66526426882073)) (lf 3277083)) (node (node (lf 84023517438318590189256710) (lf 8486421093999130017820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197630113) (lf 7010483398720960593928) (lf 141300197630113) (lf 141300197630113)) (node (lf 122609909481630) (lf 999906881764573252) (lf 122609909481630) (lf 122609909481630)) (lf 3490145)) (node (node (lf 8191210140627843104918) (lf 8412634131997808754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 6051225687487578062860) (lf 57729259987013) (lf 57729259987013)) (lf 1108016365720617126) (lf 10470121500))) (node (node (node (lf 1597579) (lf 1117019160485757030) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 8486421118188385828936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486623812) (lf 7010510430214329516058) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 140754200232120)) (node (node (lf 1433745) (lf 15435874328) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 15033172058) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 828755801064947750) (lf 136903762043093) (lf 136903762043093)) (lf 3178801)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (node (lf 17248821465) (lf 891820485338775620) (lf 17248821465) (lf 17248821465)) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 8486529194683838267446) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972888033719779464) (lf 7453232280287582666764) (lf 972888033719779464) (lf 972888033719779464)) (lf 15973564586) (lf 1008906381418037302))) (node (node (node (lf 1351813) (lf 954857684640038936) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 8191093047033168429088) (lf 48934106488855) (lf 48934106488855)) (lf 2105537)) (node (node (lf 3288473609) (lf 7822239228152575868956) (lf 3288473609) (lf 3288473609)) (node (lf 4362575931) (lf 91267720347686) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961242) (lf 7305766428382346068006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 105564659515436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 792708308187611144) (lf 125908377182403) (lf 125908377182403)) (lf 1876069) (lf 3539325)) (node (node (lf 1351717) (lf 1026938369496236090) (lf 1351717) (lf 1351717)) (node (lf 13758931085) (lf 8191246158425383026700) (lf 13758931085) (lf 13758931085)) (lf 17248936113) (lf 1116998269764829248))) (node (node (node (lf 79174032212100) (lf 954868679756480536) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751766673) (lf 8486511192379956658252) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 855771897110446112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 1466515) (lf 8265006121918684200988) (lf 1466515) (lf 1466515)) (node (lf 105565935550622) (lf 7969669054559328321544) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 972870984980430890) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 2080595991) (lf 8412724198492798189612) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7969876220142187741192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61029942616103) (lf 125353386082328)) (node (node (lf 1035923583015338118) (lf 8486403099391829803072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 828753600967917590) (lf 14966972615) (lf 14966972615)) (lf 2023603) (lf 963886877550231636)))) (node (node (node (node (lf 548883) (lf 1106010) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 8412724209487914467392) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 8191327228716233981974) (lf 5839167571) (lf 5839167571)) (lf 1117028512710705334)) (node (node (lf 112710479126669) (lf 14227767320) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 126458065109076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 7010555471708161441828) (lf 66526426865737) (lf 66526426865737)) (lf 3490077)) (node (node (lf 819742003734659206) (lf 8412670146501176623132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027619828400288) (lf 720650714149552136) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517664) (lf 1071965575314260038) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391845)) (node (node (lf 53330676293661) (lf 8486457137089800208438) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 828747003226963980) (lf 57729259986953) (lf 57729259986953)) (lf 7047274597) (lf 11543863340))) (node (node (node (lf 7158066364012550996100) (lf 15436177510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 8265096218100487585864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564368595) (lf 828755800259641370) (lf 14564368595) (lf 14564368595)) (lf 1007709)) (node (node (lf 1695883) (lf 7084324429206577840156) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 16643981402) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 765703203097755686) (lf 123709622493385) (lf 123709622493385)) (lf 3359035)) (node (node (lf 85231410240267290920763402) (lf 864785690750566444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530236715075) (lf 7969741112153366380552) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859683) (lf 8191327255104513048646) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 2885984291) (lf 900825483422728250) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 828755799320117260) (lf 13893214411) (lf 13893214411)) (lf 7315693613) (lf 1116992772206690358))) (node (node (node (lf 73735) (lf 11543085080) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 8265096220299510841420) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 7969741125347505913888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (node (lf 4362575901) (lf 6272523563778688778248) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 7305793449980110340134) (lf 6241869909) (lf 6241869909)) (lf 3260743)) (node (node (lf 10537361549) (lf 9150485875051465343020) (lf 10537361549) (lf 10537361549)) (node (lf 125907571875973) (lf 909828288926007304) (lf 125907571875973) (lf 125907571875973)) (lf 107598678076773038304280612) (lf 85771235328024)) (node (node (lf 15369281699) (lf 737338) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 6051225692985136201750) (lf 5302214727) (lf 5302214727)) (lf 974965) (lf 963880280480464968))) (node (node (node (lf 109960827576454) (lf 12885426200) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 9150611993433217990732) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 7969885240535582031904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 6272586614173472079880) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 882802290967740464) (lf 1826911) (lf 1826911)) (lf 3539285)) (node (node (lf 6375596055) (lf 125355869110316) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 7969885227341442498568) (lf 118210990497987) (lf 118210990497987)) (lf 108203214755541699262988326) (lf 1105944)) (node (node (lf 3288653861) (lf 7896125303430559924288) (lf 3288653861) (lf 3288653861)) (node (lf 15101190349) (lf 8191102048734865047574) (lf 15101190349) (lf 15101190349)) (lf 135255098540210) (lf 1035944471588290644)))) (node (node (node (node (lf 1204357) (lf 1035951068926492768) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8486529200181396406336) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 8191075029336124031002) (lf 14295916739) (lf 14295916739)) (lf 1693419988264583256)) (node (node (lf 7527046280383705464964) (lf 1117010363385823256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 9150593984532266614870) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287234073) (lf 101166076461092) (lf 53332287234073) (lf 53332287234073)) (lf 3277089)) (node (node (lf 18143619768329) (lf 1026906483659063324) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 828752500516749320) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 122058139566174) (lf 123710025212065) (lf 123710025212065)) (lf 3539301)) (node (node (lf 87046200935750735069642768) (lf 8486466144289054965814) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745161) (lf 7453178237092054122508) (lf 57730333745161) (lf 57730333745161)) (lf 66527500738633) (lf 918834384642424843))) (node (node (node (lf 4630618117) (lf 16644137080) (lf 4630618117) (lf 4630618117)) (node (lf 96768634421388) (lf 8265105225299742343240) (lf 96768634421388) (lf 96768634421388)) (node (lf 121510599237829) (lf 999900282681540634) (lf 121510599237829) (lf 121510599237829)) (lf 761917)) (node (node (lf 1433759) (lf 774704903854850076) (lf 1433759) (lf 1433759)) (node (lf 34638576115755) (lf 136354475212896) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843240136) (lf 855785095410728998) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3350935)) (node (node (lf 86871888846986) (lf 1035922479140782124) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 7010528434717234380808) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 999917871512141912) (lf 1876195) (lf 1876195)) (lf 3187075)) (node (node (lf 12013838499) (lf 12885426234) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7010555458514021908492) (lf 42336231399437) (lf 42336231399437)) (lf 201218077605934) (lf 12214951990))) (node (node (node (lf 1237127) (lf 1035927976698888216) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 116561923440716) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 792721502327144480) (lf 135804653084887) (lf 135804653084887)) (lf 3211529)) (node (node (lf 1187977) (lf 1026906483658801180) (lf 1187977) (lf 1187977)) (node (lf 35738356244527) (lf 5682272789415183171592) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 891803992664358950) (lf 6510321741) (lf 6510321741)) (lf 3162443)) (node (node (lf 14832378013) (lf 8486421102795223040044) (lf 14832378013) (lf 14832378013)) (node (lf 8412670172896167502018) (lf 7231979435594699227144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 125909316706469) (lf 109960223064088)) (node (node (lf 1026915284114751620) (lf 15301640250) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 8191048005539336503318) (lf 7449862223) (lf 7449862223)) (lf 1007715) (lf 1035937874786959432))) (node (node (node (lf 352267) (lf 1117002666804314136) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 8265105231896812109908) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 8781623044573571514400) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 14295474323) (lf 8265042150715703230492) (lf 14295474323) (lf 14295474323)) (node (lf 1441187618913386528) (lf 7305604282303086018568) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913148743045081579550) (lf 882809992917844030) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359067)) (node (node (lf 12819112095) (lf 1116992771199549494) (lf 12819112095) (lf 12819112095)) (node (lf 127008023109831) (lf 8191264170624869285896) (lf 127008023109831) (lf 127008023109831)) (lf 135805726941383) (lf 819740903416971292)) (node (node (lf 7046832167) (lf 112163071557696) (lf 7046832167) (lf 7046832167)) (node (lf 1843407) (lf 855785094336987158) (lf 1843407) (lf 1843407)) (lf 2023543) (lf 117657073041494)))) (node (node (node (node (lf 1204359) (lf 1035953267949748324) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 7822338331533634011208) (lf 26941055082509) (lf 26941055082509)) (node (lf 963886882651390098) (lf 7010501423015074758682) (lf 963886882651390098) (lf 963886882651390098)) (lf 140754200477912)) (node (node (lf 81605370723245044590002182) (lf 1035951066443415576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 882795693897973796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309867)) (node (node (lf 1261056276323049494) (lf 9150593952646429409308) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 14161584323) (lf 8191093033839028895752) (lf 14161584323) (lf 14161584323)) (node (lf 17248821471) (lf 972881980096708670) (lf 17248821471) (lf 17248821471)) (lf 3309935)) (node (node (lf 106113677893777) (lf 12214550582) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512009) (lf 6272631652368769122316) (lf 13490512009) (lf 13490512009)) (lf 16040681643) (lf 963870384875814966))) (node (node (node (lf 13221568645) (lf 1035913683047514136) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 8486529204579442917448) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217476) (lf 972862188887408666) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105593)) (node (node (lf 1140957193) (lf 9150359765465805717532) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665754) (lf 136354877866086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 972878685722574886) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522881)) (node (node (lf 18143888236557) (lf 8265006130714777223212) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 828759097586614280) (lf 117111478853827) (lf 117111478853827)) (lf 15504007363) (lf 3416479)) (node (node (lf 15235080355) (lf 13690830906) (lf 15235080355) (lf 15235080355)) (node (lf 13758980293) (lf 7231979437793722482700) (lf 13758980293) (lf 13758980293)) (lf 1958063) (lf 1138746))) (node (node (node (lf 1677795333) (lf 123151745237016) (lf 1677795333) (lf 1677795333)) (node (lf 4362477613) (lf 1026932871938129996) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415255) (lf 909828290536620064) (lf 135804250415255) (lf 135804250415255)) (lf 3178765)) (node (node (lf 1204243) (lf 7379562406379015110684) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 7010438362724686807048) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241755165) (lf 7010555475006696325162) (lf 6241755165) (lf 6241755165)) (lf 3342667)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 8191210127429340741640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 125909249589412) (lf 117656804573208)) (node (node (lf 100617059360931) (lf 7822320312737077985344) (lf 100617059360931) (lf 100617059360931)) (node (lf 1958095) (lf 720658410730946582) (lf 1958095) (lf 1958095)) (lf 679987) (lf 112156226453515))) (node (node (node (lf 1400971) (lf 1026932871938015256) (lf 1400971) (lf 1400971)) (node (lf 1515699) (lf 14227816532) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 828753601907441700) (lf 66526963769431) (lf 66526963769431)) (lf 3522841)) (node (node (lf 1745029) (lf 7822338307344378200092) (lf 1745029) (lf 1745029)) (node (lf 141300197744801) (lf 6125039683181291503624) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926440472734) (lf 104465953521726) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163)) (node (node (lf 14966579355) (lf 8412580088802280210486) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489772093574) (lf 1071931485487693832) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1108016365720846534) (lf 85771235835932)) (node (node (lf 7046733833) (lf 9150539929242110165056) (lf 7046733833) (lf 7046733833)) (node (lf 1843405) (lf 101165136936982) (lf 1843405) (lf 1843405)) (lf 7986798647) (lf 1117010364392734806))))) (node (node (node (node (node (lf 548869) (lf 125351037190155) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1008911876090445888) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 882787997316579350) (lf 1843345) (lf 1843345)) (lf 16577781975)) (node (node (lf 80999653353768227677749252) (lf 1026937269984591896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 8486529211176512684116) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 7010528450110397169700) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 84023517546408279781031942) (lf 9150503880653881835548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620231119024) (lf 7231844327605877866504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 972886383511928902) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 1318945) (lf 112162400469046) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 6125012663782550487052) (lf 40136939708425) (lf 40136939708425)) (lf 9076870067985174806694) (lf 94567328596012))) (node (node (node (lf 1335443) (lf 1117019160754192486) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 9150503904843137646664) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879364) (lf 7305658335394219212826) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007707)) (node (node (lf 1695889) (lf 16643981336) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1035953265466703962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 7010528451209908797478) (lf 123709622509769) (lf 123709622509769)) (lf 3359031)) (node (node (lf 32437673631771) (lf 136349911810076) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161633475) (lf 7010510420318724866056) (lf 14161633475) (lf 14161633475)) (node (lf 15101272225) (lf 8191327254005001420868) (lf 15101272225) (lf 15101272225)) (lf 3375481)) (node (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 8191102043237306908684) (lf 1663051) (lf 1663051)) (lf 15168258218) (lf 1026920779927552054))) (node (node (node (lf 1613957) (lf 1008900880973791256) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 738678306798600224) (lf 52232641470535) (lf 52232641470535)) (lf 17248821441)) (node (node (lf 3288604689) (lf 819740900128636956) (lf 3288604689) (lf 3288604689)) (node (lf 4094124077) (lf 5534653800828964536328) (lf 4094124077) (lf 4094124077)) (node (lf 104576584816600607743361050) (lf 7453340380972290916390) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162439)) (node (node (lf 10478164998020038606860) (lf 7527172396562072010796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747322053) (lf 855785093397463048) (lf 117111747322053) (lf 117111747322053)) (lf 59930162520133) (lf 3383707)) (node (node (lf 6778363941) (lf 1117010363385823290) (lf 6778363941) (lf 6778363941)) (node (lf 14832738445) (lf 8781559983183671934988) (lf 14832738445) (lf 14832738445)) (lf 1958065) (lf 12886007872))) (node (node (node (lf 900799099506311300) (lf 963875879145439256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460909) (lf 9150593979034708475980) (lf 12953460909) (lf 12953460909)) (node (lf 8191327264458147414166) (lf 7305793446681575456800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 1728659) (lf 8412580074508629049372) (lf 1728659) (lf 1728659)) (node (lf 105565935485086) (lf 8191029983444245594120) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832803997) (lf 855785096081817648) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 8191237149027105013768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273252903) (lf 126452897726488)) (node (node (lf 1035927981061849222) (lf 9150485886046581620800) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 7010510428015306260502) (lf 16040714439) (lf 16040714439)) (lf 1859795) (lf 116557561413716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 8486511185782886891584) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 972859989864153110) (lf 6107603027) (lf 6107603027)) (lf 2039929)) (node (node (lf 112711552966797) (lf 1008923970718318616) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 136353669906516) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 7969786163542802956324) (lf 48933972287513) (lf 48933972287513)) (lf 3522845)) (node (node (lf 963857191810515078) (lf 8486457122796149047324) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 6125057697579801018376) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 111063023288394) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 53328528744465) (lf 9150539923744552026166) (lf 53328528744465) (lf 53328528744465)) (node (lf 57730333745221) (lf 7010456379322219577356) (lf 57730333745221) (lf 57730333745221)) (lf 66527500755017) (lf 100064886734902))) (node (node (node (lf 872488965) (lf 16643981319) (lf 872488965) (lf 872488965)) (node (lf 96768634470564) (lf 8412670170690432434248) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510330785989) (lf 765696606027989018) (lf 121510330785989) (lf 121510330785989)) (lf 1007677)) (node (node (lf 1302663) (lf 7379472334386467536924) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 8486529217773582450784) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 828759099599880230) (lf 136904298930389) (lf 136904298930389)) (lf 3391803)) (node (node (lf 85232590957989897477251082) (lf 900814488306401324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 8191102041038283653128) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 972886378143219782) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 6644097059) (lf 954868679756480570) (lf 6644097059) (lf 6644097059)) (node (lf 13758980291) (lf 7010528436916257636364) (lf 13758980291) (lf 13758980291)) (lf 7315497005) (lf 12214255623))) (node (node (node (lf 188423) (lf 954863182198259736) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 8412670172889455689804) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 8191102054232423186464) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3514795)) (node (node (lf 1187981) (lf 864776894657544220) (lf 1187981) (lf 1187981)) (node (lf 4094009373) (lf 6493884492663606050824) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 882796793409601574) (lf 6241869901) (lf 6241869901)) (lf 3293511)) (node (node (lf 14832345243) (lf 109962706092076) (lf 14832345243) (lf 14832345243)) (node (lf 125908377247941) (lf 972878683709308936) (lf 125908377247941) (lf 125908377247941)) (lf 107598678058756990325784612) (lf 94567328481304)) (node (node (lf 11611185285) (lf 1026943867054456890) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 6125012669280108625942) (lf 6375989323) (lf 6375989323)) (lf 1007735) (lf 109960491647048))) (node (node (node (lf 1138699) (lf 954873077803057176) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 891800694129475616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 12013756563) (lf 7527172387765978988572) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 6493947543058389352456) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 7969885249331675054128) (lf 53332690034775) (lf 53332690034775)) (lf 3359063)) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 8191246156226359771144) (lf 127007083520195) (lf 127007083520195)) (lf 131407143526599) (lf 196619)) (node (node (lf 2617548809) (lf 8265060184905422045248) (lf 2617548809) (lf 2617548809)) (node (lf 1695949) (lf 828755799991205910) (lf 1695949) (lf 1695949)) (lf 991349) (lf 1117009264881107028)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 125357211287616) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 6125057707475405668378) (lf 14295916691) (lf 14295916691)) (lf 1693419988130267224)) (node (node (lf 7527046286980976582794) (lf 14362001432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 7231979450987862016036) (lf 66526963769369) (lf 66526963769369)) (lf 3457321)) (node (node (lf 48930482233367) (lf 10469720092) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644359235) (lf 7010501413119470108680) (lf 6644359235) (lf 6644359235)) (node (lf 15101321433) (lf 7305793463174249873470) (lf 15101321433) (lf 15101321433)) (lf 3457383)) (node (node (lf 87046201075363972919820304) (lf 9150548930943806783542) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101532535098123534404) (lf 8191048000041778364428) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 8121032805) (lf 918834388870463542))) (node (node (node (lf 9463472261) (lf 774704900767711256) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 14832836821) (lf 101165405372442) (lf 14832836821) (lf 14832836821)) (lf 14020074998952721350716)) (node (node (lf 1695903) (lf 8264916049926136627228) (lf 1695903) (lf 1695903)) (node (lf 34638576115739) (lf 9150621013826612281444) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008925627905638600) (lf 882806693175001126) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3375425)) (node (node (lf 85772310036618) (lf 1116987273641410604) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926090784102505085681668) (lf 7305676339897124077576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1071975465952804952) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 15235063971) (lf 13422362682) (lf 15235063971) (lf 15235063971)) (node (lf 12249124504285601153092) (lf 792710507210866700) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1648378493358686254) (lf 9328869434))) (node (node (node (lf 1368199) (lf 1116992771199516696) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 8265105227498765598796) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 855785095008075808) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 11879587985) (lf 1035913683047759900) (lf 11879587985) (lf 11879587985)) (node (lf 35738356244511) (lf 6051207670890045292552) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321693) (lf 8191327237512327004198) (lf 6510321693) (lf 6510321693)) (lf 3195211)) (node (node (lf 14832345229) (lf 9150503889449974857772) (lf 14832345229) (lf 14832345229)) (node (lf 7822338331541218279556) (lf 7305766411889671651336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369781444) (lf 109960491499544)) (node (node (lf 1368103) (lf 15435874362) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 828750302432985110) (lf 1695947) (lf 1695947)) (lf 1007699) (lf 13422878792))) (node (node (node (lf 614411) (lf 13422362648) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 9150548947436481200212) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 999887085186564128) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 1745043) (lf 8412616103305648078876) (lf 1745043) (lf 1745043)) (node (lf 106115691389105) (lf 7453178234893030866952) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 891817192172601406) (lf 123710025162959) (lf 123710025162959)) (lf 3391835)) (node (node (lf 14966595743) (lf 12214288438) (lf 14966595743) (lf 14966595743)) (node (lf 7896134315035445444742) (lf 8191327221019652587528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 135805726941351) (lf 900805696441352220)) (node (node (lf 7046750217) (lf 7896161332227578953792) (lf 7046750217) (lf 7046750217)) (node (lf 15101173961) (lf 891813891356016662) (lf 15101173961) (lf 15101173961)) (lf 8121147495) (lf 1008923973335646294)))) (node (node (node (node (lf 1597575) (lf 1117018061242564708) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 918844281186779208) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 738675008263716890) (lf 1744981) (lf 1744981)) (lf 140754200477880)) (node (node (lf 1187979) (lf 1117015860944044056) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 136353804124246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048106303450790821912) (lf 8191327236412815376420) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3391789)) (node (node (lf 1261056275853262856) (lf 123155772080156) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15235326147) (lf 738665112659066888) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 999903577860980798) (lf 15101321377) (lf 15101321377)) (lf 3482023)) (node (node (lf 123708011454621) (lf 8412724203990356328502) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270277) (lf 7010501415318493364236) (lf 14564270277) (lf 14564270277)) (lf 15235375275) (lf 100064618561590))) (node (node (node (lf 1155205) (lf 10469212184) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 9150611991234194735176) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 6125057710773940551712) (lf 1761367) (lf 1761367)) (lf 17249018081)) (node (node (lf 2214731789) (lf 94568469331996) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550600218) (lf 720652914447876108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454554312) (lf 999900283486847014) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3547567)) (node (node (lf 51129505521677) (lf 8412580083304722071596) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571876035) (lf 7010555456314998652936) (lf 125907571876035) (lf 125907571876035)) (lf 15504007331) (lf 3441021)) (node (node (lf 12013887651) (lf 116554273030202) (lf 12013887651) (lf 12013887651)) (node (lf 14832738507) (lf 7453340366678639755276) (lf 14832738507) (lf 14832738507)) (lf 16040911055) (lf 963875882433953856))) (node (node (node (lf 1677860873) (lf 136347495383064) (lf 1677860873) (lf 1677860873)) (node (lf 11215908654132681342992) (lf 1035940071327088716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976631495) (lf 972878685319921696) (lf 122609976631495) (lf 122609976631495)) (lf 3195149)) (node (node (lf 1812127763) (lf 7822284264148849655836) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 7231799291609604079624) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 792726999885283370) (lf 15101305045) (lf 15101305045)) (lf 3391821)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167501956) (lf 855758702970912776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15369535652) (lf 9060433944)) (node (node (lf 127005875298467) (lf 7896107289032050409536) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 6272631657866327261206) (lf 13893198023) (lf 13893198023)) (lf 111830139851395718072385586) (lf 1008918476045942860))) (node (node (node (lf 1663115) (lf 1117004865827602456) (lf 1663115) (lf 1663115)) (node (lf 1466533) (lf 8412724220483030745172) (lf 1466533) (lf 1466533)) (node (lf 53332287348761) (lf 7969741127546529169444) (lf 53332287348761) (lf 53332287348761)) (lf 3162395)) (node (node (lf 116558702723204) (lf 7896125283639350624284) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115288670369) (lf 6272613635771236352008) (lf 106115288670369) (lf 106115288670369)) (node (lf 123160269340830) (lf 891820490707484740) (lf 123160269340830) (lf 123160269340830)) (lf 3375457)) (node (node (lf 12819095703) (lf 105565330604086) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489704943750) (lf 5682272791614206427148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1108016365720846502) (lf 1026906486276390940)) (node (node (lf 7046832137) (lf 116561118134336) (lf 7046832137) (lf 7046832137)) (node (lf 15101173905) (lf 7305766419586253045782) (lf 15101173905) (lf 15101173905)) (lf 7986667575) (lf 14362402902))))) (node (node (node (node (node (lf 548875) (lf 125353654517850) (lf 548875) (lf 548875)) (node (lf 32438613270563) (lf 1026926274868363328) (lf 32438613270563) (lf 32438613270563)) (node (lf 1008919579920498832) (lf 7969885235038023893014) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16577781943)) (node (node (lf 81000833945388945089052676) (lf 1035944469373550616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 9150611997831264501844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 765702103586127908) (lf 66526963769429) (lf 66526963769429)) (lf 3391773)) (node (node (lf 118209782145171) (lf 112160655638556) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231119008) (lf 7305631303900850290696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690018337) (lf 999907981276201030) (lf 53332690018337) (lf 53332690018337)) (lf 3539297)) (node (node (lf 35736342732825) (lf 7896161326730020814902) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745223) (lf 6272586616372495335436) (lf 57730333745223) (lf 57730333745223)) (lf 66527500755045) (lf 1026915282369413164))) (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 112163608428616) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230532) (lf 7453232287984164061210) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1007675)) (node (node (lf 1302667) (lf 6715389547731715719196) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 15301640282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 7453250308979743342630) (lf 136904298930391) (lf 136904298930391)) (lf 3408183)) (node (node (lf 32437539397651) (lf 819749694074175532) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 7231871349203642138632) (lf 15235375299) (lf 15235375299)) (node (lf 17248821409) (lf 972885278631592004) (lf 17248821409) (lf 17248821409)) (lf 3408249)) (node (node (lf 1008911880453079184) (lf 126456051843126) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99739700883462732043010058) (lf 747674510937079820) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857051963562) (lf 1035927978913873974))) (node (node (node (lf 13221798021) (lf 1026915279751708696) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 7896161338824648720460) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907527) (lf 6494001599448057430048) (lf 65427317907527) (lf 65427317907527)) (lf 3195139)) (node (node (lf 9731940489) (lf 8412535038512355262492) (lf 9731940489) (lf 9731940489)) (node (lf 4094124061) (lf 5682227753418909384712) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 8191210143922015158310) (lf 1810525) (lf 1810525)) (lf 3211591)) (node (node (lf 10478164998020239958028) (lf 8412616112101741101100) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907840344261) (lf 882806691161735176) (lf 125907840344261) (lf 125907840344261)) (lf 57731139018789) (lf 126452897726475)) (node (node (lf 11611185315) (lf 14362001466) (lf 11611185315) (lf 11611185315)) (node (lf 121509793800333) (lf 972854492306014220) (lf 121509793800333) (lf 121509793800333)) (lf 2105521) (lf 12885426187))) (node (node (node (lf 900799099506311300) (lf 1026926274868150296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460881) (lf 123158993305676) (lf 12953460881) (lf 12953460881)) (node (lf 9076798002144061571222) (lf 7969876233336327274528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 10403111059) (lf 8486367050803601473564) (lf 10403111059) (lf 10403111059)) (node (lf 864796144030826654) (lf 675614717875765256) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 101166881767472) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 882780300735184904) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61029808136231) (lf 126453166161944)) (node (node (lf 1035927981531652230) (lf 109964048269376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 7305658333195195957270) (lf 16040845519) (lf 16040845519)) (lf 1859763) (lf 1008922874092453972)))) (node (node (node (node (lf 1106053) (lf 1138778) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 9150593972437638709312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 999881587628425238) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164312)) (node (node (lf 6346382602072256233604) (lf 1026938369496236056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 14362034262) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 792723701350400036) (lf 66526426865689) (lf 66526426865689)) (lf 3178785)) (node (node (lf 963870385950048390) (lf 116558702215196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294659) (lf 6272631650169745866760) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098144) (lf 999917876880851032) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457381)) (node (node (lf 53330676293657) (lf 116560447045686) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 7231817308207136849932) (lf 48933166948361) (lf 48933166948361)) (lf 8121032807) (lf 864791193073483830))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 9150539933640156676168) (lf 96768634470540) (lf 96768634470540)) (node (lf 14832804051) (lf 882806692369694746) (lf 14832804051) (lf 14832804051)) (lf 893021)) (node (node (lf 1433735) (lf 7527046286976412385308) (lf 1433735) (lf 1433735)) (node (lf 16711688377) (lf 125359358771296) (lf 16711688377) (lf 16711688377)) (node (lf 136903762026697) (lf 7969786164642314584102) (lf 136903762026697) (lf 136903762026697)) (lf 3522875)) (node (node (lf 85232590957989897410068490) (lf 954857684640153644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 747672311913824264) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 999907975907491910) (lf 6778806339) (lf 6778806339)) (lf 3506553)) (node (node (lf 11208532131) (lf 1026926274868150330) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 8191120057635816423436) (lf 927853687049044106) (lf 927853687049044106)) (lf 1957999) (lf 12214919222))) (node (node (node (lf 581639) (lf 963870381587218456) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8486457149184428113996) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 747685506053357600) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 10805715081) (lf 900805692213379100) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 7453115184498247565320) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 7969885243834116915238) (lf 6241869853) (lf 6241869853)) (lf 3342663)) (node (node (lf 121506572230797) (lf 918828888023990316) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 999900281473581064) (lf 125907840311429) (lf 125907840311429)) (lf 107598678076771388835266596) (lf 100064886702104)) (node (node (lf 15369347237) (lf 15033172026) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 828747003898052630) (lf 6375989319) (lf 6375989319)) (lf 974947) (lf 1008916276754251848))) (node (node (node (lf 106507) (lf 963880277192015896) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 126457528238156) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 8191327234213792120864) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 14161240211) (lf 7822320292945868685340) (lf 14161240211) (lf 14161240211)) (node (lf 1441187619047702576) (lf 828747002958528520) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034767) (lf 891809490222497840) (lf 53332690034767) (lf 53332690034767)) (lf 3178841)) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 127008023060679) (lf 891787499989942280) (lf 127008023060679) (lf 127008023060679)) (lf 131407143526567) (lf 1138712)) (node (node (lf 7046750245) (lf 8412634137495366893632) (lf 7046750245) (lf 7046750245)) (node (lf 15101190345) (lf 8191120063133374562326) (lf 15101190345) (lf 15101190345)) (lf 958565) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 15033171979) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 126456722931776) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 6272631660065350516762) (lf 14430134467) (lf 14430134467)) (lf 136905775325369)) (node (node (lf 7527046286980775231620) (lf 737304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 8486529212276024311894) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 7969849213937586257956) (lf 66526426767385) (lf 66526426767385)) (lf 3522857)) (node (node (lf 48929945346057) (lf 8412724189696705167388) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 7453223270889304653832) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490649) (lf 882809987549134910) (lf 141302345490649) (lf 141302345490649)) (lf 3162479)) (node (node (lf 106113677910173) (lf 117659958689846) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490512069) (lf 8781343810401557757964) (lf 13490512069) (lf 13490512069)) (lf 7047258185) (lf 954863185621057590))) (node (node (node (lf 1122437) (lf 963856087935844376) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 13422510152) (lf 3288719403) (lf 3288719403)) (node (lf 14564368581) (lf 7453340374375221149722) (lf 14564368581) (lf 14564368581)) (lf 2105565)) (node (node (lf 1695919) (lf 8412490002516081475612) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570708) (lf 891813892429758502) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408193)) (node (node (lf 86871821664394) (lf 11543199788) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 7453250292487068925960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 1071978764487688286) (lf 15369789603) (lf 15369789603)) (lf 3375485)) (node (node (lf 11476983971) (lf 954875276826345530) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 909828289194442764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958119) (lf 1105978))) (node (node (node (lf 1630343) (lf 12214255640) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 117661435084876) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 882806692772347936) (lf 135804250415303) (lf 135804250415303)) (lf 3260681)) (node (node (lf 1319057) (lf 1116978477548388380) (lf 1319057) (lf 1319057)) (node (lf 34638576148527) (lf 6272568599774962565128) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 972868785957175334) (lf 6241820749) (lf 6241820749)) (lf 3260747)) (node (node (lf 990879889489084556) (lf 112161729380396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 7453340364479616499720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369781412) (lf 112159514787864)) (node (node (lf 3691372583) (lf 16643981370) (lf 3691372583) (lf 3691372583)) (node (lf 1695943) (lf 7010483406417541988374) (lf 1695943) (lf 1695943)) (lf 811091) (lf 13422362635))) (node (node (node (lf 1155211) (lf 954875276826345496) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 6272640672762163413028) (lf 48934106603545) (lf 48934106603545)) (lf 3424537)) (node (node (lf 1286277) (lf 9150485866255372320796) (lf 1286277) (lf 1286277)) (node (lf 106115691389089) (lf 8191047997842755108872) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162911) (lf 972881985465417790) (lf 123710025162911) (lf 123710025162911)) (lf 3440987)) (node (node (lf 10671579287) (lf 7379562420672666271798) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 972852293282758664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143297191) (lf 963856091224653852)) (node (node (lf 3288637449) (lf 8265096213702441074752) (lf 3288637449) (lf 3288637449)) (node (lf 1679561) (lf 972878684648833046) (lf 1679561) (lf 1679561)) (lf 8121147479) (lf 1035945571099918422)))) (node (node (node (node (lf 1204363) (lf 15301640203) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 8265060189303468556360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 6272640667264605274138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410315055288)) (node (node (lf 1187975) (lf 15033171992) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 1026943867054456922) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 972867686445547556) (lf 123709622509781) (lf 123709622509781)) (lf 3457325)) (node (node (lf 10330573015638421454856) (lf 8486529180390187106332) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13624729795) (lf 6272640657369000624136) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 7969885260326791331908) (lf 15101305049) (lf 15101305049)) (lf 3359091)) (node (node (lf 864779649745649808) (lf 8486511180285328752694) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490495625) (lf 738667311682322444) (lf 13490495625) (lf 13490495625)) (lf 15973761226) (lf 100064886997046))) (node (node (node (lf 11074117765) (lf 864785690750451736) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 6272631663363885400096) (lf 52232775721031) (lf 52232775721031)) (lf 17249018049)) (node (node (lf 3288473613) (lf 819740897981153308) (lf 3288473613) (lf 3288473613)) (node (lf 94905178115550791936065562) (lf 747674512212148236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 101166210678822) (lf 52232909840411) (lf 52232909840411)) (lf 3178821)) (node (node (lf 10478020867438799962124) (lf 8486367059599694495788) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117111747289283) (lf 7231916385199915925512) (lf 117111747289283) (lf 117111747289283)) (lf 1859779) (lf 3473789)) (node (node (lf 15235113123) (lf 1008922871206674490) (lf 15235113123) (lf 15235113123)) (node (lf 13758980237) (lf 855760901994168332) (lf 13758980237) (lf 13758980237)) (lf 16040911023) (lf 105562445135936))) (node (node (node (lf 4899151881) (lf 475160) (lf 4899151881) (lf 4899151881)) (node (lf 106114751783085) (lf 13690945612) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 999900283084193824) (lf 118211661586583) (lf 118211661586583)) (lf 3244301)) (node (node (lf 1237139) (lf 7896071240443822080028) (lf 1237139) (lf 1237139)) (node (lf 864796144030826654) (lf 7305586267904576503816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 101166479114282) (lf 15101305037) (lf 15101305037)) (lf 3539277)) (node (node (lf 4228128799) (lf 117659287601196) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 123154362794008)) (node (node (lf 127005875364007) (lf 8265042170506912530496) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 7969732112650693017622) (lf 14966972619) (lf 14966972619)) (lf 2023651) (lf 1026932874555457612))) (node (node (node (lf 1155085) (lf 13690830872) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 8486511196778003169364) (lf 1515685) (lf 1515685)) (node (lf 66526426882121) (lf 8191102056431446442020) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 1237015) (lf 918820091930968092) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 6493974564656153624584) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269275294) (lf 909834889216999492) (lf 123160269275294) (lf 123160269275294)) (lf 3408225)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 6051207673089068548108) (lf 1646665) (lf 1646665)) (lf 1071983720075411622) (lf 1116978478555529244)) (node (node (lf 1333122667527847972) (lf 8265105220901695832128) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1679505) (lf 8191210135125922136086) (lf 1679505) (lf 1679505)) (lf 16712130791) (lf 14362001419))))))
set_option maxRecDepth 524288 in
private def p23205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc638e870e8bbb1d142ee46b38d661bc2361c6b30d851bee37d871a8df31c6437c46938e321a4a360c7350d8118d63a186348e7b1d0431a47398e7218d239bc7370c691c7e39f86348c931cf431a45dd8e3e1772006c6490019384e02a8e129c4718947114d9580f636521d7c07d075d025e03b8096812701dc04941e180aa07820f4c05503d1079602a81e483c701540f141e780aa079a107c07b041d352e03d8d4a86ef015c1bb410b80a6042a088c053022101ae028806a812301dc048408f80ee023a04ac0770129043e029810e821b014c086406780a2019a098c079026104d603c813486f3015c1bc437b80ae0dea1bac05706e939362ff8db29aef0c7c6bb4d3d80aa34f2725c1190325392629f802a9c8f19146a24e0d81be014c706810a9adb14746b64e458a4a068a28cc1750a320682721c51d03450df602b837c8d631bec3584e418c6e0c1236dc6b30db519f6399867c9bc301446f04e3f835e074a6ecc36f08d1199e0648dd88137199c04d4df7806a01446fb4d658072359271ec0d907ae02e271dc0d91bd30f6405c40899bd2022271cc2b70f7538de0298de09c6b1464234478d8d8a1942391c6bd0d760bca331c09b0d92198a36ac6c70d931cd436a466580f6091405c466180be225a002c09b0cc2199439987230ca21b24030800506c519a6142878c8b6b026c33486fb0e3616d2719cde9010919ae335809a9c6310dc25e4e2f8096044c08144f3897e13ca716c66101351c8639d87210bb938ae28284f89c530b4442f4dd3809600bc1c880608d0319c43404dc782de371a323c00d0136374c3234dcd80a605c46e6469b8df61a6a22ac0df00a605fc22a810c8d9f1acc3674de99bd2026a6eac2b7013637540954e279c2a0bca712c04b0176021403086558caa197a104c2b70411388e264840f09da130a710c4ed155d370602a8dc09c3f05e412482e49c3b01cc1044e1b8d2a1cb270cc2c904b60bca356c73b0d59033e02880ce9c1301447044e17819608a41344ded80ee032c1148dec9c2b1ca435c4e13848e0782708c6111c1f18d4393873b0e711a5638e86949c1b02840568de08c2717b4206848f0996184a326c64d0dd137061238dc09b1b363428546f58e761bd235ac18f0a1d1aae35587450d691ca639587289c1719a404d46e38e761b8a704c0d11bc1381e0bc82e89c0b161c6a4413782ee04da6e2c0c91b89380e01c80629c030f6c05c4dff87ce13fa031c05100c5033e0678de09bfb014401b806381a6018a6fdc6910cab1c8c32a4df980a637326fbc0c700c537d63a286aa9be7035c29281a69be302d41744def81c20b8a032c03700c9197639a865c9b93152c2ee8dc90e1137b601f808e8d331cd434c4deb833a0c2a6f4c6610e66196a325c6cf0136192c3354de78cca026a6f2c7230d91378e189844906d1378601b80629bbf01f41ea80b88ce31c8c3384dc580ee05446e2466d8e6619b2341c7190d0537761cb83569bb71b143474dd982a2067a6ebc0431b0d19fe39a867e8d8b1ccc3624dd58cfe374e39a86629ba305cc12482f905c904ce03c81329b9f02841344dcd81be042a6e5c66d0e6619426e4c7450e3d371e03c8149026504de03c80e7026d371601e808e9b8701541298dc1835e0782034c05100d136fe02a8253035e078a6acc03b1ab10b8e03c813685c30b8c05982e09b7b02d41724345868a1aa6271843a8c9f193c3544dbb837206ec2f5408b89ce022a309c4210dd2184c326c64d0e5d36e626a81890a151ad635a82f0828304a40a04d9f9b3e1aaa6dbc6030556187a6dac6030c7e0ab430f4db38c76186a6d8c1b3005536be0d8803f03a50a2617882891b5b1ad4352c7450d4936ae05b85009b53062c1784da78bda184a6d2c10105111a2634486e58e561b92379c6f30e8a1a1233cc64d0cf1368e02181d29b431d143794d9f8e8a1c926cec0d504d1366e37086ed8e8a1bb26ccc26704c202e2045c19b0116055a6cbc5fd08fa04042254d95849e083a6c9c4ad0c7a186a6c8c60f1b1f14246c6c7290e561c026c5c5f108e6102c20f4d898026009c1aa4d8780a203440314d858c6e13740d181a102e60c12235c31f08d5360e31e86229b03028405284fe9aff029405a81a09afb015c1bb860506e9019602880cf00c919ce38c86729af702ac058802a9af317bc2a881b58c6a1c34395873c836706cc0da85ea9aef015c1ee83749aeb180427c4d7380ae186c2ff860106f935c6072841a9adf177c2f284669adb0f646b5c17509f535a631f86229acf17fc3104d65819e358e02880628353037c07e41a3835202840d14d618962188a235c07d07ba0eba232c46b0bc211926afc5270a4218e228dc51b0a2218e2289c175033e068432285130c71355e03e83191aad13f61eb8057072e0c5c1bb44f989fa02d427c4d5d82ea14746adc3d909fd356602880d3073e01926abc3bb07aa0eba6aac417083217a46a882809aa718d417787390e761ada6a8c1d1039600aa6a7c5f9092a184a6a6c4e70c71352e0db820e9a9317b4308854b1a8f1c9c385c73b0e15087e10f869f8c6a1a7c38e873e9a8b137c31c4d438992130a6a0c5ed0b32124430a4d3f8bda17e430944158826105401542b98c4e09b416882c3057134f60db824d03d134ee264862509da103c2604d3983b207fa307c5ed0c1d) (q (ReplayFast.packedGroup 6 0x74c2db8b7d056e2efc2c7859510352efe5df821719312df610880210022074c05481e100ee01e45be87a50b2a071460e4b7d96fa085c5e58c1a96fb2df45c2828517192e0e75186370152029c5c18c3e97bb3a3c3244b8380ee0bdc5c182b7173609fc5ce4bb383da07ac5984b9b842e084c5d94b8997ba2e6c3b94b83971209fc5c14b8980ee01e410b821317112e765ce8215191530fe1748308973701dc03d8b9b027630fa180c07700f20c043cac4e1033a055a180c0a90156029c00c80790f2a1d5c273808b060218e23eec4d10fb91e563ca85ad058a189c2f680f90fb21f743b087a3091e3a6432447dd8bda121c39e86490dd23a7a3ecc5ed0eb21e643f38e0f1a9d1e5626b84d301f21f9a3abc2c50c4e17b43ab87950fba353c39487df0c92134407c87d88fbf01f403d85ab0fbd2f766428bdd050a31da78ec4891b4b10342104d9b8bfa369260cc40b08ee1082225c4d90bfa040423b844b1b36108260ac01f002203f25c1c07700f601e45c18c17042a30625e5cc15050a2f2a78dc71f0de2152278cc1cf04611f7e71e87de8d4f1ab4353464f8c9e1cc278bc07d00f616ac71e87a485130b0c2fc826d05a20a2278ac64d08413c4e300861e9e23007c053810a8dcb1b943244f0f9d86107a786c70b0e2a174c2a5442d849a06dc0f1430381aa3c2c0d78e130c0e091c0e982690a62155417c826f060617ac150842d02a606a2785c2471e093c260de81bf0bd53c1e37a86ff0a153c160d781e28dab0f2c18983690daa0ea2781c0d505fa09a2780c1fd197d3bfe0bc81309dfb05cc05c4efb81aa3be60ba80b89def09141128ef58362083a779c0271dd2105407e4eef80a63bba778c0471ca12f165e283628d671acc32c4eef80ae11921d3c4bf074d04ae0b180dd02553bb61248268849f01ec12780b89dd7094c0f040ed81da0b8a340c16302561a040814e1d808e00aa0d5c1ab042e3872774c53b1dcf181c2f54ee587a215841b24ecb87ba3b2a771c4d10a121bfc38086e30e52109c21083830ba2183a770c0cb01253b7e0a986389dbb092417449ad91a20b2c4d64edb8a5a152a76cc40b08e210826e4c52d1b913b5e26e86389dab13747464ed389ba10ea768c6031d9f18ec30e4ecd887617942aa4ecb863e0dda1aec63b0c710d4e1a9801706b93b2606680929d8f0c641aa4ec58c36177c2ab4ec38dd21cf2760c63d0c713afe264850a9d7b1b8c38585490bae107a75dc1cf0aad3ae6304846c9d6f18241504eb58bca155c2aa804706360d52759c34d0ab53ac632086389d5f14cc2cf4ead8c8a0674183468b8d161cf2755c3490aa93aa629b802a9d4f1ba43978da68dcb1b942104ea5849e0b92751c6430c713a8637f87010dc63a7e39484210ba2369a74ec5370a6a00aa749c4d51d253a6e24384209873132c61c4e159c2a0bc274cc7291a7d1b7e36f86a104413a5e707860e9d2b12bc6d94e9380e201bc748c2cb0316050a37bce230dee3a3e3948da69d1b191431c4c39881a1312045c4e7011602e403b815697ff01040484bd197a2058c5ff4bd19d1a2f440b58c389d1b05a40b2816d17a52ffe0b3816517fd3a2e32e86c69d1305d406b8de88d6314e42cf42d984720bb470586b105b1022605f83b300660222743c02f070a0d945e2c78d00c12f065e28567178100d601a80909d0b05dc0854e83829204c2740c17105f2069a73fc5230c710e861d0806a9c93060428045738a8239222b6c56d0ae617aa73ec4e50c7139ee19183210bd539e60a8803d1cf13756039823d1ba939e61e28d5f0606068a73bcd5f03450c0e18186389ceb0f5c1bb4e7387320dea738c2ff0c7139be13782809cdb190c1834e6b80c2195632a80869cd314740d34e6782fe042a732c0111ac5398e2998554811f00f40474e618166067a72fc5c70c71397605b84069cb703546af84069cb3138c31c4e3b8492060471d4e578a7216921a2c4a108220d1272ac30f06c5394e02383549ca31cec1ac4e4f89ae18d271ec5330b4938be1eb8374801b040c339800c9c5b0f5c2034e258146028417243c5819a05541e280909bc700a41ab468f8366074a0cac68f0329361618b8376962f09fc58b4d438072358a3a2c17d1bf11d0e0da854e8e8303341e180928e7f18d435d82f08e770c7418d85ea8e7318ec311473581ae101a152c10d0c120a7a14ec29d0bc60a92044c06f0111082603982088e670f346f1472b80de389238ec4e51b091c6e02b8e3c8e330574717406180960182260c625098115362f7854c8a9f17bc2a7412b80e204aa097c071025d0d960278364810b01bc0424363809e0d8a1b4c04f06d10d9e0278366825b01c40964105809a0412081c04d02050e9e03a83a6810f01bc04344238be2108a213c5f1084d10962f88424884317c421043a980ea0ea2308c5ed0c21131631284c48987189426147178c4a350a160c62705810afe31382be857b189c15e42bb8c4e0aea30ac5ed0c29107e2f8841e8aa317bc2a845498bde15222a5c5ef0a9519de39586768e1b1cac38647158e761ce236ec73b0db91a7639d869c8d0f1cec34347058e6638b2369c7330e2d1af639986d28d771af435d46af8d7a1aba350c6bd0d411a5e35e86968d1b1af4346467b8d7a19ea381c7050e051ba638286e88d171c14345470f8e3a1c52368c71d0da1) (ReplayFast.packedGroup 6 0x2c404f8053070a0e2c1c48f371e72349c20384bd09c63cf679a8c691e77044c3b54f359d463cd279cc38907160dfc17b80b1015a027c718840707823ce46388ea3034d3ce61c482f706fe38c41c580b1013e101c1e0805519ae014c1c28f3702261d942b387631a693cde6068e3118091d8e2e086388b071da42c987628aff160c2ef857e9e6b02b404f81a69e67015c02a8cb703ea3422798c6051e3d1d2607c87489e5f124424987689e5b10f42804f2b8c960da2793c1d917c50cde0178061066e1b043294edf84ca0c2a743c331168d0ab630182ad04311f3e0f681f10f9e0bf46464cd18816107a607c60305563c825ecc30f1d0d1fd60f581ed16810bde69b82f68f9f014c0288bdf1632044c62047cb80aa014c0288b2b17d2044c62547538ea61f3c3fa84930f951f3e23e84810f9d1d4e3af875308f21d6a3dec05700a61dce208846885ef1dcc5ec82f70f7a015466a81f51a652f663b982f717b21ef40298055181e2faa5ecc2f708861dcc3de805500ae33440fa8d2e8f7b015c029805116ea2b942218b6c85ef014c3b9805708ca3c9c02887f51e562f645ba82f70f7a1d6c056809f00a2063c0d38b0885ef014c0288ae5055a1d6c3cd81151dbe0bdc5844bd98ee63c9c795805300ae11945ec82ad0f36076472687f697b3014c3b9805708ca1fd43de8f2d0eb602b404f8053031e069c5ec4f2d80a61dcc02b84650f7a1fd4056809f034e1d6c0c7811718dd3cae029805708ca01540288cd5165a2fac08b875a9e4f1dcc69b805300ae119402a8d0f1a0e2fe465e84431b6617fc3018f238fee07643cd4ad9969a045456c4d37816202b427f47a7886a18e23b9c7a70ee602c404f84071a6318ec72c4c4d8226317a3d3c773096a180476787730162027c00d800f0c32101c3c7cd4d01f91dce3b580b1015a027c25485010ee61e3c69b87a68f1f0abc15580ad0162140462680af05ce1e3c6988edf80a60144572828516b534c662680531e56303e0fa8c0e8f4f014c0288b091e562f623b9c63b0ed602b405884a90a02313402b8f271e521dcc69885c50f4e0c2c0ec878f1e451e9e056809f1dbe06823b9c0ad0162140402987a70ee61fda795c0ad013e044c15781a71e453136056809f00aa014c0288b2d17d6044c65e8c4d1a6f0abc0d34d319a6e34bc2b18d309a6f15942b38d369e5317fc7674f27815e02b402a8053053a180c10c82e48f4307ac5a1478f8f42063c3c74f25878218e257fcafb03e62bfa623c1f503fa311a791c05500a2313458481f518e92fd602b805300a22fd45a4811318b13c8602a805304de0a8a78fc05700aa3c7629885809e331bb437e4f178b3616742bd4f039b5a0bc20e0c5e50bd20702763c30f07020d8a74fc4e508753a666bd837698a7314c0f88c4e9d1f0c641d74e659b760782097c4bf025d04160b180dd0209395e20b8e3d864e17aa707c14b026537be70a86149bb337bc0ab4cab80aa078c01080b88de71c9c385854882871bcc0a14c838bea183a63bc411187f18242f54c1b8b52306a615c03700d1306e19785930a91306629885549823155c2aa80471d8d2fbe304846286970cf41a5802a979f16ac16481c504b6088a5dfc041012d206603e807b1cad200e5918cb5070a32da3f4c7130d2e07fa3f3c1d9197d1f96599808a8fbf17fc10c47dd8bda124426a8bdc8eaf337c5dc821519cd022e3dd875701160c0432287950fba1f6430f47dd803e004425680fc8fb301f403d87b38bbe16923d1c4d918311d5e3ab808b811620ca3ccc5570bce0a023bdc5f10dc91d5e180863f0eae187430088008edf12a478947578eae1ecc21e83011e2202ac05480a705d2140403d8079186633e415b876f02022fba3b9c10117f11d5e40c84ed101d1cf605486af8042078210cc63f0c39022e3d98f1106021e2c045873d0eae1e0c10c8ed5100508662f680a900ee01ec0108079099e04a413682c50c4e30ac5c58bcf043218d435782bb050a078461047578116305439ec0f90e791d2e374841e8e7b1e543f387610f4617e4309880281171e2c5df873d01160b142f6862700fa01ec07c877b0e9613246a787270e2a16ac71e877c81171e0c04584d109921f92045c505058a189c0458773090e1d5a3b9c07d00f61f642d58e3d0fd11d5e0c28c110e06143a045c505058a189c05580a9014e006403c808b0eae16b43ee87d88e9f16b43ef473d858a17b43138f170ee603e43cc84d10e7a1ba43a784d118353076268850e98373c743cf4bbf8602306c3cf812902721414053809d00f22efc3a74c1b89aa306c2f6878b058a189c2d587150e4e353c3b74c1b80fa01ec71e8820982f01f403d8e3c98230b142f686270e5e1cf469f8f16977f06840c48c1086030c04599878a976701f403d85a91c7a1e1a5c4c07700f63c625bec4ab08752cce03b807b04ca08ba180c3010f751e5603b80790f292bf63028dd886030abc4198f1106022df413f8afd015200840f0821100f631dc5998c8303e6321a599c07900f6305c054802103c20bd47818b8895fb02a401081e1042201ec5df8bcb15fa2c7c0fd8caa95fb02a403b807b03da2ecc56b8acb05ea3c0c5998afd050a04ec3b94bcb813a39925dfc07b00f2307c0f78c2c970716544104b7d9e220abc4198021042201f403b801100f62e0c17a8e3d0b46))) (q (ReplayFast.packedGroup 6 0x1d8a097c167025d112e205844a8d0303743404209847a0822399c04f0e651cae016872a96fb13745be4cfd82f61d7a098c17b026133b63218ede99d705c40864ccf89a23b62666c0e71d09332e31e8d60981317b46a74bc582f603ba5d9c5ad17650f1601e83c496f709346a547db8992134c3ed425184a202e25b8c7290c212da60d781e096bf2fbc6e64b3f894210ea003c58b038a16ac76d4005848e079a000c0050002001c5e24b27835e079256ec5330aad2a062f482a2812b033404a49ad87ce060427f48dd935a0b0c16388dc91ff244416389c69023132c26c84d711fd1fde304860706f1031e521832f14dd00d606380348fdb00dc0d447a78362074a3c7c17b0265050626781408eff17ac39d87658a7a00aa077c0ef05c5199e0b886668ebf0f7c27f43ad8a7e0eb42cf475381aa067c0d3875189c23ac23a4c26f1cad1d1e23b847d09062a0230cc5a90a91171e2fa852d0de61842229c4cb081a107a120c5b70afd063628a850082d7106c2f5405782d6112408140498cba021200ec609054d006e1d98086801f0dfc058809f08a61d4c00e800f0c32101c024805100ae2d7c5838b6f00aa2ca40c6801b0b822dc42b1805700aa15fc2e488110eca190c3bf418d8b8e006a024c37f0162027c203805700aa014c0288049164e2b745b384490aca07cc59f85c70b8a1e3c2bf8b690fee128c5bd404986fe0f3c058809f080e01540298051061e0e0c573844916be05ac5858b2f0092170400d404980ae0154028857f16d20124120856710221d943a383691bca06346f346198ea6147c73f8752801f1d4c33b8ccb07221fb402b800f16be31b2007c37f19960e443f687531e6602c404f840700ae014c6048113001e186400dc7a70f1d003e3af800f097a3a8c3a8818b0e91003e00d800f086a03f427084bc9997015c00e87ed00aa332c0fa801d0fda015c6914c058e5a18523f6c7ed07f6333a3f6c7ed07160e1400e8053199a044c6024ccd98d22d7e5af8f348fdb00741c2838b00ae015466681f119d617142bf87ed1a51333e1c58385003a1d4c1bf80b1013e015466684070a3e07c472f8cea8f83193430a443389da1ff200ec37f003a003c667835508661d4c73f87c10c7612f2667c4370ea510ce1bf801d001e1d4c21983c106a92f9e2f485e308d9208e4118b49071e33f2411c38907022d1a3a9c7530036003c5f384e11045301e2fb8da697cf1d4c1bf80b1013e101c31b8d3696db062c2874b5f815a027c0a981a09047137407e475380a61d4c5af838b071230342298b5f089213ac4114b5f88a613ac777805700aa014c5af8ccf16da2f9a5afc75300ae014c5af8c07072630225afc4531cbe13ac777805716be33b45b6c4410ff92d7e0f88752968333c40f88cd68ea7397c22984eb1dde0dfc758875300aa01445a08b2b03e62dda411ceef0ff91f0e1c3838d16bd1d8e3b18d1f0726348a3b1c38f072234b228dc38507160e24693445386fe114c3b187c30a360e141c48b6d104614446924b6d9d62114a28dc7c308a61d8c28d80571a560e4c6974823803a003c21c84df06a91fb62b387648f87114c3b1851b0f851fae5b7838116cd1f0e028805716da2dd41c38b788f8310dc3c747bd899636923b1c4530cef147c73f445388a620522c6c7270dc6109a286c64d0c1d114e3de850505ee114c1bf805700aa014433b850d16d612f421a8ea30b1a1d8c2bf87650eff063c3e0458d80a2015c282837f16d612f421a8ea300a2015c07c877f0b1a2dba3dec50505ee114c02b805500a211bc248848508f234843f687fb10461ef430487ab0cee0764594467785ee3cbc3e1845305ee19dc3f58b7b1e3e159c7714b7b8b5e015c02a85610afe166441147eb86fe0bdc02887eb1c6212f421a876316d32dec1c18b689e3f0154028827f16193b8e12083d10b5e0bdc229850d06fe015c02a805300a201245738b770afe057471884bb0eca1d1c5b3843d031a0c3c795467788a6014433b8b508fd7014413f8b188cef0dfc0288453169a015459182f7003a003c1c18565168e10dc25983591e62208c77187ea8a1b143438087290cee04846a087688f87114c17b805500a21f0c2e287a106fe0e1c1c181ef1e3d3cde29885569e3f01540288b2b1c622c9a3e1c37f0162027c20387c30b8e18e469bc4e30f1d300e2f285df08d11f0e02a80570afe0dfc17b80510b921f0c3218c031a6e208c2c887a18f422cba69bc05500a212445bb81ef1655300e02a82f7015e02b402984bb0562182413782e5054d1f0e02a8051164607ac59d478f8036003c3c7477f8efe062c3e145838a5a1522229c2f71e72114c2c18c031e823486248848508f21fec3f686050f79300e1c48d371a65160e229837f05ee014c2378e31097a10d42c183851e7a3cda2c1c05700a63cec604445380aa015c2bf837f05ee014c1c9839107163cfc7a08e3109763484601845302263c7c2c14f4180ae34dc6954f3f8162027c02b8f431a3e101c2e08f249e730dfc05880ad013e015c79c8f3f07260e447a08f431a3e31ac20381a707823a8a7a1c2f700ae38c463284bd086a3cd27a0c39106fe0bdc02b80531e8638c47a08c029e870e4c17b805700a6301c7a0c1130ed216343b24f3f86fe0bdc797805700a6302417b8d2d097a10d479dcf351e7631b279cc37f05ee) (q (ReplayFast.packedGroup 6 0x8ca42cc48710b1401e19283aea00b0a8c14f817d0219400e61f84179b16105a800c25303c53ffe1f1837696832d045bb4ffd93ae0b444d44fe181ee3f8273fc5ed1cfd3fee2998eaf0b4a06c47f44ff984de0a9261fc26f187d0a96152829c9fef14d42aa4ff5897a11927f9c38316d53fc616282c913653fbe0788d509fdb181c13a85ea9f57073c79b4f778b1e290a7bacf771ee93ea67d48faa9fd70a8c075c0eb0bd5362e3048d8a9fd316942dd820e9fcf155c29a85371fc303c40154f5984e209cc0154bdd8bda3dec5ee427584ea3f823a0c055015e3d62020c0410e813f9605a83769fc7116c22885ea9fc309dc0154fdf87b2101a7eec25503c53f6e6718d1b056e30ea7c1c3d90a013e06269850e88672054219880a9eff2d4467381f1197d3aee304841904ee17aa692c5331d7526b66928f831f0100764d684ff09f205fc00e4bef97de18242f4829e93f73dfc4f289fb090a283a7bfcf7f0916121c4ef4d25948a2a342428ab290db34944364fd9912e13b444a4001809e00027ebc04506aa09bc39d4fd582123ae27e9c2c3057d3a362708ec081c7038c07285ea96773a3465681f516753f4627383c89f9f20bc2c788269ebb3e841d740e981d211a27acc053015a0b9414e4e8d83e607f4591486389c23a32430c897091a28da239c86310c21234239886490c727d44ed848110c527767ac8f5c90c3218423b89dc9f9b123c43a48819f9a3f3c245849711013f3e7e68a31091e21ba7e6c47508fe28c2261c40d0996130a7e4c6050af921ce7e48fcd10e53f2e7e58fcd10ea11cc44a4fcd891a11dc51a4fcb946229dc240888a9f9329d44448481145d21ce43984731125399e2348e6708c53f1e7bd860e9f8b10045134fc38c0e15f21fec33307f9130e26187369f833e641114fbf85620a027a5c5ff1e950ff61988a2487d70ff41f580b8952322642418a909f7711ec7dd4fbd88da0dbc25e461395122a9c30988a09f7712544474c538bda314a7dcc6050bd61d9629d87649ed33da40154fb78906227a7dac48f113d3ece01481d28eff18143bf4c05980a152a37bc47b0ded3ec6023868e9f5f3b7c2294f158d7a196a602c6f11809223624784751119287e78a860e89e30ccc1988a1e8137026c37c84f09f5b0aac6b34fab9546132c5414fa989a2132453d4fa78662294a7d2c63b0c060aac30e4f07899211f47838d3a9b6718042548db29f47010c71f4fa189ce0d727cfc4a90c413e7637f850e9f3703e453d4f998d421c4a1fcc1d90ad10fa61f483f8823f040408f4f97894639327c7c73b06ad3e36233846907c613fa519c3290aa928a612a8e6490db3e34514847d10d921c67c78a3308ee21c237bc5f70ded3e5605a84069a73096c69c4417882e35425f5c1d917d53d4e7a986349f270aac3104f91882e17aa261cda109853e3e239848d11193e3623c849311013e2e30e86230c0212d27c4c40f09da365a7c3c5311c953a0612a81e08ab314c42ac4e4b86de392a52cc5f71d01292652c8a489b1f363c6d34717881a1c5a53cc01500520d52524ca7909a613245244a799496133453c4f858a623b9a7c1c4870916123c4384f819506124451847c19506125444544238f82108a7bfc9f70922276a7bec3750afd3dee2fc85f5134d3de62f68bdc9eef125423d849110dd3dd67ba8483092e28ca7bac87108fe22327b9c1a702ad10a62f084290c353dc629b85311d313dbe20884a308753db62c0857d07ca0dd278fc4111e3d3dae27689969e3f128c78f4f698c0e14f42f548e391c613242698a5e91c7299c2668aa291c3238426488e29d2f17b474b4f679a8e183a7b2c3191ec701141ab4a658c0a17aa48dca65120a134c48d4a6589b613545324f619ec2134c26a89009ec3298426d89169ebf3d7c53384db12393d7e26984d5120d3d7653d84cd14a51d2e2d587148df71d2c38846cd8df61b327adc5a90666051a7acc4cb09ae297a7abc04706b13d061998ebc94b3132c26b84d114b1257e494895f0202212a754cf410e21381629685f51c090d3e2ae8557069e3aa27aac60705453d4e35d8e189e1f03547308268828f17c4787407f80fe051a7a8c6eb0cf604827a7c1010dd619ec08d4f4d830e38627a5c4b11b653cf62fa8f3c9c7b0c9471e43b781060eda7a4c0d904d13d1e01f80909e8b09641164f43819a02427a0c6e9084d3cfe0c58e269e7b161c3084f3b8b52171a761cec3084d392e302857a972f06d42a54b9180de01c45cb8b911c9601c40378829085a159c5c24b5f96be119279cc18b030e2262079c07d082a10ec18c80f30055219e43388e49e6b0b446974f33801e1f52629c5f718a53a6e2438e9b0c290fe61fc80b89e63105c0154e279c4e369a797c5f90c213cae2e7860e9d371c9c3718e9a9e3f18042314ee3884a3b7e37487109db317942ef84629d0b0d1c60c4e8188ea2f7273fc7151caf1c9c30a4e4b8a6236926eac6010952118a6d2c5ff0af534962448d249b1710642f54d619d7a1c9a6a7c3311b15352e35b8da89a6f062c697ce151a7d34b60b780b890d321941b088689a531c9c30748678312219a693c00f0ee93496242847110dd348623d888098a711ec5ee4c4782ca37522e3c5870b8d2e766238c5297372e6c5ce47e78b1e1f9a68fc0c11c95050616381408ec70354740451b8a36) (ReplayFast.packedGroup 6 0x4bc054802103d2029c03d8079163e2ba41748e39164904be2b2882a810302a40538081025e181c174412f810202a405382e91f3a20ca096c411093e11a205fc13b0325020616f804f00fa01dc036807b00f220cc3b38f110f4a14545e880bf15a62b1456b8ae515c212fc1e78313075208f425f82b70db21b5c36d869b0d0619ac097812d0102002410443678156029c27f8fd10a0502fe3b38f291e221e942af807700f601e405f8ad115ee2ce415b823d06ce1b1c34c81ab04fe2c6a1b3c07d16e60c4c1e5802300220da41b2844306fe0e0c6958b6502d310dc1ac40bf8abe01f4011801100f601e41e78449017e2bd459b82b7047a05a41b48367061e0dfc5b083591e3e20020b4c07d00f62cdc03b8acf0d8e1a640d58b16817f157c03b80790e661b1c33f8169017e2b1c15b80dd025d05a639986cb0df211241e7816900f601e42798aea817f157c3998de5079e05a4027806d00f208f436a8de7017e2bb439e85c50afd1e962af807d00f22d5c578851515b61b545ad45158bfe1e9431e85150c351e9605580a709fd1b5622484bf0da91d9e2ff8f9c8cd32b2c587821b16610b7e3b388330bfe3b3c1558301015200840f08b2900f22bcc03d8b35014e007c08582df15be2d5415b86688ecf1d9c3e9858b0f5202a401081e31652076415587a48fa7162c40e47a98fb23b3a3b3c8250f522dac40d85970fa636cc20087f9102611f43b347a99036029c00f85970fa636cc08687f90ece2d2456f81010c2e3e743d450a58bc60a02502c91509aa2a8a470c8e109aa133c50240cb8462032c04850a3859a135438a4f998b56088c7cc854ea143375c185509f8d8a1bba2d8c5b106cd1e363c69068819b03341e18bfe9c2b17e470a4a7f94fe1254443509d890e123c44d4fd99fb2227a84dc607054d426629c85a087f317ec1fc5097a0f600142e44f45997e2fec1428cfa9b870b0c16882b905de08147a240e981d2399a0dcc2531b8607840dc8280a12b094c7324ebd9d7a34a26f1c0151bc537067098dc120b309c41404cb189c60d3421d47d18fa200aa640c1d920b11e8664087a11639320664081f103da323a640cc8103ee32c26c8c5f709da3642849c4dd093e011421d500f8a72403a764c3bf007a3b2259fc411167d42462db86b0985b01cc0388c2c99cf17ec0ec905086f70f5c1bd4c899912324c67381eb197d322664481f903de32b2644cc8903e631ea847c32f0c3142362f884d90e291abe35780b897d307c45f44ad995b204640898bf6a117137472f4bdf84fe0c2a56acad502322f7a56acb19022a2b52844c1e703c60a5c6dd508780460d5a842c0dd0205420e0ae81130321420618e83569b2b3c246ca4eff82723bfa83fc4430935406e18983cb06c92e1e01680609233110c43742bb84da0aea46fc07300e22e1a1d0c0d3074120ee48c883b031e239a126c17f1ab506de0db824d03c1039e073901a90cb0f7418f837c906f21940c7818b106d2196432818911bd1b363668a1110d6062447546cd8d9a24740c3889e8d9b063c0c5883c8b631b342d8456b8b0e15aa83ec0df021d41ee12a81e6a0f305f40884ebf89da3afa7e8c63d1fa13e7e3008f9e884f13642134f9d85563b3a7a8c53b06e216024b2c6e31f39256e7a8842692b317a42f18466908725644228487108521264ad8965091221224acc495091e256283bc5390af941d61548e6ea0e70994838c643061141be74483d708c541b66dd81e4a0d70f3c7634de981a601440c08de8a0d30f2c18983629cd70e3c1d98e6a837f083c0df859e9a3f141c0b08d1ea0cf039c09842fb85f618e2832c5330b412f7e0898bdea0c7134c38a4c4d97f231345a750618c121ff282fc4d30a1141760948e22a0b7132426a8778a0b309b41434191818206446fd8060836b06d430c40038006040a82bc5ab1809415602a80530bce177c15150538816287a828c26d05a20a1a827c64304ca1722826c6071e4141161a48c189fa318048224f0d811a3f42675c0df19d53bce0148ef285b3057c16c474b8bde1d2a131c5ef1e19097e131825f0171412e2668648a09301146c480fca08f061c3445045894e186a821c4ab0a5141061e282329c2b38543084689899e10342108689028140fe0c584d50a153fce2d08b7b0b093dce03c80771ee50f2603b807d07912d8e28d8b631fe62dda81ec4691ffe119a81dc107054534ae6998d2b07162dd23e8c2751b151d8629a83430aa91d563b08491092a1d523b0c761092e1f4281cc5750bd540de1ea8406a06b181c2c04c119a4a3042629c4d318a5072629b81c90aad3ff67fe8a18a06732cc0f68b449f2318247c85031993e2ddc0f68cd6a05f09bc774502d892a292a815c6250c4e272a807c5b70b4132165cd8cdb175a086c6424f73813a029c7b94c119e66304431c853301e203dc2ab85550396403c2e08eaea01f01f48075029813a02a4134502781aa069a812c57f1f9235da7becfc91ef9404605b9010a047091412585a0a0433bdc2d0501f848a083a01dc03b00d1407613f8d1098232b7427384e5182133de1588cf69f2b02847ca501b82ee043280cc25b0405373e0598dcea02f0b0c49b50159c4a3bb2809c2451e91404605282689ff7017c5b14e5d81463972608c53318223fea807c319005540361ea83aea01701141aa500984ca)))) (q (q (ReplayFast.packedGroup 6 0xd1c2aa487194ee123c44a486d90da21c45158883090229ca5f2c5250e6905a6022816897a311a406f8e66979b040414546d385420a8c12986d2979731245f1811316452ed61558e6e8c3f0abc14085e30c3d12b62568d82976704a415d4bb184de400a5cfcdad050d1c86313826d0e412e7631f82af0edd192e027864a970b11ec6034b83948a28e423d8a3496e736648384b6b88023cca466c5c30c7122a646688ab058622a2466c2c9058a23325b2c2cd058e24d25b0c5f11d852d6e73d837496af005401280fc9673028c7304b37804a00a453c834f06b12cd60228e5089370f3c283843f06c6427c24d4b3185a2279a594c38f1a3e37ec56343a7879a0e9a592c6490ba61522590c0e51e612c7e137902f1ed12c6e74e81cf0ab51a2e163868b02812c5e01e8f4281930324589c03d01212c462ca8a3e961f1b340d18c5c8c971f341e8864a80d3009400981d2807300e40344b0d9f82152a57fcc410a8e319a57dc6411a892be663f81f516352bde848900f08d63c5a579c69503fd2b3e2dd8e0090fb17f42ca847520a51dfe19986188847174c6a441cd808641d2096c5d10b9a21f207fcacf15462bcc55385f5155217e44cd85f7151e17cc1378897039a41d45048595084624540c382cb050203fc14a812d0c2a1cc435d82f304b219042e4412d8bea2aa42fb8a8f0be604b207fc26f01fe426c1678def025b125c2478a3714f60dbc09640ff84de203c40580ff020e2bdc237848f14f6104476980fb0efd2bde30a811b0cf21cba211c5d101f229ec247842306660cc452f83f5146d2bd62ca81c50b56096c2a58c050e261aec34b8e190232080a0e6c5f30bee2a3c2fa8aa915e614ec0e685391f9107362fa8aa9112e14e455381c30b2a17e44cd85f515520774137880f0bee2a3c40585cf18ee362c53d802b091e073482b89608a7714ec1b8857a95e717d455485f9133617dc547880f101629d215bccfb19be0adc61a4af186de3c72576c401146d2b3e2fa85b7155129fe1fb8a5e94eb09bc29890031e6d0c0e137907505520c14183829f00860c0a43ec4d90dc91d1e3a3887d091e1254539488da13a29fa1efc07d07be3be2444c4ed1e0d084e5678bb5173e084c5d8487d8e8e2a4c3a3848914e921e643c889d111211c4449487990f222344414879890e348243bc87710f2121c43e4aeb8bc217a41504ae98166078a572c26506092b6675790810b3d2b3602a8acc8ff32b643fc4ae1882232c256fc47515af102c19984d7083d2b4e2c98550898718942f884c295a3179c2ef829e84af095c77e4acf959e337410b8c8e959f086c10a8c86959b06bc4a24acb862e0dd213cc27912891b4e6dd81e28d471b4c3514ac98a66156a2bcc5710af217aa2b7c56f20712b1e060811900c12b1629c859b0af906360c0818c82bf057c11c870494fb01cc11e8de6831b0f6c0c649458e763872467c17f021922b671a846c90f70a04424c04301f9211e42388438b5a21ea420c5ab10811a264908a8913a61a2455348418b52255a415c5a910812096247849514f920860fe81f7193d207650b89d505a2269a40dc9a5142a0b444e9445788ae113c2f54813928624a416889369003215c714886a8ff33174580811717a915ae296856a8fe704d40c147d390862122233c1090c12119a3e6c30f1dc91efe023835a8f6b17fc3d4c5b720ed1e9600583628f431e846498cbf03da2d423d0c7a103ea07bc58947a198f607ec591479f800a06dc80745218a421cd23c5cb3b1efd1d9e5ce8aff16151be613f861c8db71b6c61e81f515f11b6e0fd81ef15f50c4e3d086f906261b6c3d086f906262c423a7c1e3054d1cf64c789c105a227f2399c9c7132e0b4450146f98f4207e40fd81ef16411b6e0f98b0c8db3408c36bc5bb0b911b564f382cb0586233a357c627136904f609e8bce8d0716a44a2467f85920b2c456466b83160502334c41114c9191e2f68d528a2b102c23a842086fb34fc6cf82b88033305c00c43678c823b5a134c4e3069a0f220c9c07700f608c2033c74f1766255a00ccb83106600640558023003e004401080671d3236cc1be406786ce17fc27986470cd218741348019013a004427980ab00460dd403b80210a2a019c054807b04fe07840c946698c6e3dca323c4f30156008c00c826906ea17fc1b380a7003e305425184111f1a042c28ac5ff04de0aac16f82a108b2359a279c2af0fbd09a600c83991c99064e11882690f160c4c0c94367803202ac01188331fa20dd47a5837c824f178c2f3857a810331540898bf2803302040938fa506ce13cc00c80a70156027405486af03ea1454173807d00f601e43238c1f194e329425f87b50f7e0b443cf464789e6006405380ab013a02a435781f50a2a3c4403c82e717a2012c03e807700da191c6138c25170a2f3461183cd071602ec224823d0c9641a2323cf1109e602a405382e703ea0064055809d0d5e01f471c8cc517ca330c25f844907161f346d987f28a2b02a405382e700f601e46548cc71c7230a2279c2ad0fc90c4e0fa81fd03f631e216fc0a9014e0b920f4c07700f608ba093c07b182e20742c5900f1049049609281270c8d020660b8080832701dc03d866903262b241098acc8327085410b8b10825f01dc03d8c8481032f2c097808103263e9441241938b162082097c08105be) (q (ReplayFast.packedGroup 6 0x3c9a028c5b508de02c417b84eb1dde1d6c40a80ad013e014c028876b0ff2122423e81a101f21f8a3adc0b1055e02022dac08101620abc2378d83016113ee1878334894b17342ea8a1e881f18dc18542f58c86396216bc6451bd502c6799876b01621d7420088150b6a2e14397870308f610f416b840f09f612dc3ce805302022fdc17a84a489f7131c40a84e50eb61de2207cb850e5e1c0c39286ed08f613b42078db91b2e30a43b884e50f2d02c63ae843d0b6a0b5c2008815016202b402987690f5611f4080880909f613b46058435096d1d7641785b505ae100440a876b0ffa1ebc2fc8c090e4e1b8c3ae84eb1dde12843f78e6110151d7624a84c71b1d1d6e0c4850e8b6b02041548f2120c220bc02980810552015482a85b5187e413416b8401102a11ec056809f104e3f3c64187270dc6333c3f784e5086a068402980510ff21da43ad875d20b611ec6c84791993a2dd40f68cd48eef397c18942d79d4602020ebc26d03ae0b5c14342f58102014c02882fd05ea1f2c13f87cf15c60a145ac44a580a601442528ae28eeb054c67647538b16160a2f9c47719a1129602a805317d22fc2040c4a5015a1d4c2f9808100aa01443a0c6db188a2c2c0f68c4e8be71f143b5818f102a061c3a884011a4d12963b5800f0f8a015402884a50802357c3b381870ea21dd2252c76b0f8a02b404f805500a220540d3818f0ecd020613f808088d30a9c2f4846885cf189482542899b962a020dac5a9183502be2d4852d036902063b580af0fde014c02882890ff202bc04082e716d612da173c05105121f1479980530ff2129440a818f09a211bc1738ea10a1d0b9e040882e8513020441785f305ce06143e2828902021ff22f9c0ad013e069c2f98f3285cf02b404f81a71e660b9c2f9c4a51a563bba173c0ad013e069c0578f3301021d0455a879b0f2e21346d387270dc6145426b83f50f210a2614487b6815f02b404f80af01f2067a057cf3301021f1405880ad00a601443fc8bf5094212ac07c8815031e2f5405787fb0892140462640af80a620540c78bd500a21fe42378bf500aa2f2c05880af05ce0a7479082cf0be6369c7248731189a1aec22482f105961dda173cab51b4e1cbc381879b0ee211246dc40af82020a143bb82cb1a5d020660787c5015e02b404f805500a601441738f33199620543d7876b034e063c5e58081050a2f52748c4b105ed2cae0fb8b2a956b17dc2fc879a94830b1416388ba945328a455a8597148128a62c8858b1479049e2f385e30bd216045148126924f249c16688be9ce30d24257861b0c6e3b32736d09703b22cba6b8c5df1d55320629b81af0aad193e1688c810c9e38d2696c0791a59358679b8358972701bc03a8b92980718242348c030bd21f42482c5ef0be22a1a47ec5f71ac121e630687468fa33e443e847478e8e21e2261c2c709850c96192902e91f723ec48288fd10222962024c0490d8d2ffe2188d70878f0f1c5ff4d798b5235e2708c62713ad37ee2a0820d0b4129a62f68e109447110454049959446293c1988a68931b36b446c498789da28d2497cdfb1add215626d84d711dd213e166892e909b21344c3885508ea213a4c3c477091e2652426c84d130e120c4c64e69951a12245594daf82fa05c47368dce97fb01cc11b8de6961b0b242d5825b038a2c325cfc4d706663aa43bf4ae1887e11045fe49698bc6179c2be495592aa29ac2d6896892ab16ac2d489548e0f1624296908e8dcb2e7c17846a79b5e1a9c673468b89462b82261c40d0252189c26186e50a0e1a2a355c2d10d5636ba0a0c189092a050434687070a1d398624387bc8e1b164c2d4870c9c7300448434e358bea163c3084e2987c20eba70ec4f708cd3806102900e9bf73ffc6014ddd9bba1a426f7c46b200e11a204dc071097e0f3404d4ddd8ce22a026d6cdad11d536ee2088ed29b63189c73f4daf85a20aea6d6c2d11195366e247902c9b1b16742f54d8b8316385211fc23f047a328a479c8db031e23ca6b0c5f9132d354e2fb8a8e817f056c05f4c238b52308a60ac0d718292ca60178b288ad717d42b54d2b82ea39a2690c4d51d2133760f88f0087cb0e641f2453b8c0a14ea113c2271b5d2e1e05d8b86998f09941164cc58c0a3d42661c43f20d503260a880c891bf01bc46f4cb18822424a654c0231de5105e13784168e9318243a44a598be22962440c2771fd500761f3801c85b3031416c40f389ca03ca439c88110e52f9629a8f7087cb0f5c5f242518b3e16941f28250994f0e5c716444f87ba3b2c6bb844f0af23df2652c0431b6102fe05e80be9503058c842417982f2093a3e6c3830f9916d62f08a8082db05b42da461f8c7e187a649c25303cd2fce296858708ea2fca647c3171bb9306e2698333090e3af2386c5ed0c923a5c38685cf18351c06248905f0dfe1c0438587291e56306a643cd610c29321630084a30c3531fe1688c2698f31cdc6fa82ba98ab17ec6404c41878239c2603cd8d180d30f62728b3e97e72fcc6684c298bee121c2688d8e8de73a5c30785d30de5309e1368d9a984b037c0864c2389ae3d0260fc36f0c0a104423143f98a5a0fe260ac3db04ad2fce76f854895cb190c572408181022d12539c60508d11a7e152810a84470b3404184db0d3e088a516c5ef0be228b2515c5ad2145220e2998c11068f) (ReplayFast.packedGroup 6 0x179c2f286d301be0434059817d15a115f60f1824704590d4600c8778830714c41a88414803b007420081828aef248c26784db14b9060e00e8b1114aa060c1f984050ec200643038c191e6e14c4023857d017215dc208849f1c392956588801d0306006460c8f37008e2954013831b1015295629883fb19890cf6243847514a90076588801d067a3aac29b80190ec22e1219ecb11003a006456e8e6303960d2c078833c87ff226c506433d96222b74306801d067a0ffc29980190f8a12dc6a8827f161d0ffe00c81cd055241d40e583ff184e360e1a58d778fbe1552613c01901be309c14e4d558b723a3a6a8c58f11192b4629b81e315a134e631389c0867b2c4400e801918323cdc19e87790a62181c071457d8c0e16fc0ef857c913720ec0c3818b113533162aa8e530aad32967a3822e803b00740c14ae5807200ec2ae4a738ef214d43e2492f89da2ac229dd04f12722b921ffcfdd1e1632921f6c535125d0d561ff83ed0171060e2cc8f76803b2c4400c860718323cdc29880470a7629cc29d860d1622304460c8f3703063dd425d801d008e181c1aa8eb5062e3c747c2828d161d060e29d8183162114ee5888f370a6200643e2401d98323cdc02385310c0e006400e853b14e71d842bbcf6d03ba105229dc18318323cdc02380191d6a3624405418398323cdc02385310c0e00641a08f6d03ba038c015401d98323cdc0238531003200740c1876108221f8a0c1c60706aa3ad425e8cc50a760dc45398462803b30641a684bd0032306479b8047068209d429886070aee3aec3e88acd00a200742df818307fe02e2697c2c9059622da696ce03074534a649e82c5135d349e24a847b1121143e26a850e913322642438884981f16a4831492b8b1e284a454c8a9181e0b1c166892a99ab00a400b81d2949b136c5264ccb92da0b144ea4b11962232c62ca858f156d32a60cb8306947716542cc8a3a994b190c2e441bf837e168a2dec2dd0af70aa457245778b7a0dcc2bd4467984a0a8a0c1c10905ba190c303846712b2119420c8d4d15d60a9c09a857703060bf42e44c83924225ac0418a6c985313344844c2785ba308e16d8c14882b10543f14c1587e23052588cb110c0e306e1fb8af6982b100c05c47af802e1eba5c2c0fb1709303e16588a8962316645884c078bca15c42364bf799622fda539c57714e604246ff4c038c6e17225fbc3571b752fd62f2845f20692fc624b8a3490e321c423a848311152fa65f48a95092a22525f4c47b1f6d2f561eb8b5a9763038409a471189921c4250fc107143d088e2d68222970b03d40154b7383ba40d2598c0df0545220644090049643062c3884a65904e299250ec0e101f926d620a805491e32ddc81888211c2633c242aca1d164223c230cc61910aa286a36ac12314890aee24f8dba824725fc2fc82bb02461abc51f88f916621b5476a8a3909aa2dcc32185a91cb2289a2b9c40d0ae515162a287208dab28c451f8fcd146217e436a86e30f7a28da36ac7270b2a183a15dc12312fe1b544da8a3f11f2279c5c28a3903160aec3554b8591f217e435783fb144e16a426d8b738b2a29a215dc129146d048e07c8123057628fc51889ad1472190c2ca81b51a9a289a15dc863024703e44bf89770bf21abc4da8a3f1462279c1618751135a28e469f8f3509a21c9c0c28f790d5a1d2c2d482bb129a289c091808d811a139c0ab4b6b836e4092598c9b5058e23e24d5c6e30f7925de5b5897716d62cc44d54b6b936a0b444bf47698ed21ac25a1c1c51c091c4623d87109477163c51d41438286131259bc4111029287626784db14392c7e21580f5163d2c8626688ec963f1d942f54b1b96860bb45854ae382e20442567c0a5016a067a55ac2d1031e3c0c6134a759fca37e2496c17d08d90ff61fe89ab059224b251ec0831619003e0078d2c943f003c60147d1801e1f424a2c00f1949094600782509273003c60a4179801e05e246dc00f14e921360078b1a87bf003c1ef482f801e2cda413c00f16411d960078764902b003c7dc480b801e2c7a404c00f16e51ff60078ace8ff7003c6ef47ef801e251213cc00f04f1095e00782568fc7003c7f647df801e3a7212fc00f04bd1f56007906e8f9f003c7f34417801e105a3e5c00f1fdd1f160078bb08f6f003c7ac43eb801e0faa13ac00f04e90fa600783e8869f003c1a740f3801e03ca1a5c00f0695199600786648f5f003c65447ab801e3bea127c00f049d1e760078e888f37003c71d4797801e36623bcc00f1aa11dc60078d548173003c05c402b801e00aa20ac00f08291dae165818705e51c462768c068cff19fc46d82cd12711ba619988ec8be71c4437485f28ed335dc2c246838b561a0a30cc4d909ae23b20a3c1470ba23de20dac4d7066606d42e785d10df618623aecc231a5110ce24784328eb70e9484845b58a723fca2b9c7210a8a114a275c5f914d110ce6118e5687fb0b141618938807f025c5df803f15910cfe2c78d3885ef28bc1fe8a3c816317ac056c00f0ae5027e3bf8edf15ad020619989da80ab0cfc3544053801e3f82028c1dd1f85003e04080b1055e003c3ea80b1181e014c058805100aa12c47488081016218fc3b7843280ab0204058863f0ede1f7c02a8f231975014e04f80530ed5027e0588c0f0f5d014e08080b101021f7c413805500a6))) (q (ReplayFast.packedGroup 6 0x208c64e81fb16e929562db909116d6403a1abce5906ad14de29b8a548b6b16dc2da45378a6e156a52aca5b0ab51da661582fd14aa41d414085e90bc6179c321863906ce342c21a8439159222cc2db876894ab0bf432186390872295229dc53b19d9295617e83670c8618e47318d6914aa16dc80780fb209e1e9a6b4c4351ad1370623c8d1094ab12ec52a4d7f94523442685cdc1212a0c12657ce5f0f152e0e1858a9f9afe1cd252ac8b3039629547fb8a9e94ab29542aa4a9f8fca2e1223cc47917050d0e1a18b8491673414514882308f22c7a411cb83113a13e469944799eea11e22dcccbb022e2f8a2b1c8231165148629085630aca342a290ccb70ac2330217ecc2b0c8618e417e90750a42300c2db907b0625148617e8b2b15ba41d45ab8e1310e612e454f8a2911e10bf632186391df232bc15482af05fa12e44398c030b7216dc1bd85210782398c5b186d4995f3be43218639195e300c18285bb1be13be63218bdf04fe32be2e282651dee41942d085e7109132363d385a10b4601f40564c7d98e22ddc0898c0c96570abc85282189633384c77583088feb2cac3fa8b1903e23232595ccaf165631f2774c04501c53a5e0228e8906b139ee02283589be305cc06b81a107e602e4174801f10f52a7e2e28a9f0afd14ee599853a99f30ef481b4bf9808606cc2f589450a6a074a142ccf917f20a1465e4d05855e35a25adcfb306b12c7e1bd8b62953f3a247174a93814602cc0d0446784de181c14f82dd04de181c23349879cf635ec5ad44c38be2130a44eca37130e28e23f5c51b0fd50c06154830088f3227424984791125227644e8481152522ce4598d0094c702dc6f84a5d850227de02181a8929f15c415148e59e323e22459cb4d070a3412269c0fb163d13262698a5d0992298a403c80709b613344594807915e133c4a7477d8efa133c40347e391ca04a450347659dd21d943f1412d825a3a5a4b8c9ed066627da433c86712e1172e30887270e521c2c2e54a4b884629a22b9c6e30ae5152631384ea884b1c2c37185490bae1092523c4871839020619780808c6718bc3194917953e133c48b4779949611ec523434f86821de41a74ef386921f2a777c0430f4d24ee0c4893a9cd712f473340e98bc612f4074419582be06526c4c0f9097934ae30682b10f31301e0f88ce497ff135473f4b9383ee1daa5c8c5e301d12e262f180e906d61eda592c6050822127c6c448bf97121f3e07b87ce90cf0b2c16188be8f9703d407d87ca907320e479c886714151f5605b87d48c5302ec31443ed8a620fb255ac5df180d28ee1618ab48247183409146a785861a9a0dac487036928a651d8a288c9f17d432747018b261c02211c5cd084520be010882e869f0d041a740518a7a014218dc31b17fd241606b8d2a868314d41a048d180e22e4a458c5ed120904960388124889f0c7c22745cb8bde2c92096c5cb025921ee137887a8fab02ac3ea4629806639aa20bc5e5082d108e3148422905f0054417415f818a057a426cb9111bd1f2e5c4884c8a5f1f2c6ef432b865614bc2a4483991ca20e40c78916909f22c4163884e9163234416288b0914f0b1c453497192e20b1c4604ee19f7a35ba766cd1916ba0e1468b45858c0a179c2c287b69d871d1c6884ebd8e7601141ad4eb581f63e3a755c5eb0e7610c48054ea9903616ac4094b7d86762df2502c98509b6232a177c2f3140a0bba750c8eb09b627ca74ec4bb1a21281650288008b0b0dc42c24d9f91b2133c4e54a05830e26324c4ca050992133c48e49139b3e0afa462c4c909aa244a461c8c309b2132c46248c39312133c461433b86762e12713c36f0c0a394a6ccc4131709359603183a29aa3359485049319aa2234c16689309aa30b1416388b69a5f34bc46982cb135d34be16182c711c92a467dd8a9098532bc47408f86983f08a47704a5b8a6a2e12088c11120f205c418348fb8942307a03fcda71c4e1c9c12c868700fe08ca408cd5109b6296a326c64d181118ce4088d990c5618cc4088c2911f534a61a4855c998b10e41d14b118b0e2072447c587111d242e5888d2887a70f4c48549938bea264a526c5e704e209cc1a5855493a316542c789d093172a2424788a092172934485493391361cfa495cd2f198a239246ac595125522e646a88b9058e24ca46ac2cd058a235249fc93f11720b24473493f85960b3449f4899933e121c4c54825904a2262748c2cd126d3a26013801701f9395e302836f0942394e2088bd09c8326144f98e3b85a226ea70eca6d09ae2a22701cdaf060e060423640e98bd203a26f5c9a1090e263a6efc28101ee1eda6e5cff1202e250a6ddc18102fa1192404c0a3014202940cd82e9101136e66dc890f09ae241a6dcc4d91b33136c52943d389b2135c480416d87a605b2424c849050116fe2df857e909301a442449399806390449c830a95e318145784aa1831638624c9c5f70bf2264a269c4cd09a62a82652cca5045923e626a88f89b2f0d0c6c8c27117090e1e1c38b549b1f34141c58b4c9b132fdc1b88bd09aa3244c2668900998b0b3449e4a5b899e296a0a3c147184f175420f4b1185860b244984885892e122c44247618a6200643b085551eda07740c14341868215522bec42d0af9038e07180fc961f10442988c3e83070d0c0c14ad1860e1e6c2944a558bbe) (q (ReplayFast.packedGroup 6 0x23a220dc189030e283a096cffd0e7a123c454898d1026206c7fe841b0e7a16ac26c84a50259106e40d8b111ff90fce1c28c5887db179c6cb855a87d717bc5cb43419fd2167a181ce21154d0c0654e8a8d089624920c0c5e30bd2060449642ff858a1dea17ec0191fb61eea17cce6911490ba631389d285af1cb438f8fc706e1095e55484ed153507865598aab09da2a720cec4ed14ad042e7bd861081d330ac0f080e9021641d40e68257033a1e5427082d71d5a0b7416d8dd907d6307a12bc0e918220784074810b04ae41d40e6825f0c8603a408580f105fa182413781cd20ea07841748f131c7e2fe422882a285d3042c17e8609039a09bc07481e101f203c483a89ad097a38fc5fc82a317ea35fa12fc02103a5042e074810b03c20c0416b410b81d2078408582578c861dd431c41999bbe071c029410b81d2304404580e903c2042c32183050616066c53182570b91042e07481e105fa042c0cc826701ee2d6c20d84bd0daa146c71684e71cbd066607c80e8821703a40f082fd01f20a0407885e90bc6190c133810b1a9a38b2085c2191cd503a6074864503c20bf40859075039a0664185825f0c1209bc6a281cf05d221ec52e8419115a218c36942e99d6a0aea12fc0e90c8a07840cc830505fa042c304826f039a41d412f82a3035e0ba480085310cd2038a174c10b20ea0bf430481e104de03a412f8fa30545097e17e90750c1209bc0e68a5d08220aec63b81b30aa6074a0ccc2fd02161824137907501d219140f082e905f2066412f8303057635140e78eb485d3042c074864503c20bf418382dd2116097e304826f039a41d443d80e314ba007c1518f0b0a622ad41a084f504bd042e074864503c2042c6af830a821703a4132808b021606641f98796821703a432283ed0c720ba40e882fd03c20994045830715f6042c4118edd03c2074417e80e904ca022c17f80fd004e1dc405a861f075e3bdc3d9410b83c2099417e80e901160bfc0858645060e3b7427b851f12b1042e52e8daf04e6042a1f6c26501d20ba466a82fd03c2022c17f8645060e21242f485e31b2a298c807861e85d30bf40f080e904ca19141838afb04c20a041748a630bd2178c2f38e031b2a1ac42d242ff8c8a127c26e8ad084d3127c15d831717ed03a607481e10fd503a60f0853b05fa03a40e6907505fe0784304826f04d20d0452e83ed01c509a620880f503662fe413481d2868309bc42440e981d20d040f085371d450dc65208b6511ad0d060f4808a81d30dc413282ff01d2144c73a834119a9144e0f0880886e30784132808b01d20bf4302894f14ea0bf41b883730c0a0a042f485e7127217147be40e9929e078417e864301d20c2c6ae87c281d307844a780e904fa0bf41338643097a1eac28983071b763b7253ac27d109209f43b88bf90bd6037c1f6c4bd07d903a617e80e90501253e17a82fe90c709bc0718a5d129d202614087a104e2384a30fc26104ca190c3cb83770c3d0bfe0f082ff0fd70bf420dc60104310bfe0f082fd05fe0994133841b20ea073413786090fd612f452e884907da038a3f5c60904de104407a8bf90156101a3e1cdcd1fe91eae25e8a5d08c91ac6803831f0d6235f46ca46b1a01e3b2a30fcdaf1c061eac236441b85fe099c72f82fd1f2a37e43f58e2d1fbe119217fc643170607860f082ff077b139c751430189c2397a17fc1e11822078420d82af03c20bfc07c867709790bfe0f088630f8638b40f08301055220220f0c1e10c3e310430f81e105fe0abc17e83bd0682391c72c8555097a14c41f68e75049a3b621dec3bd0c3e078417f82af07f6396425e43bd83c21f0c72f81e10c3e0ef42718e890b8a1ac473a47c3855e0aa43e14a5b886e412249cc2471cc9187e0f0861f055e397c28f87eb886a12f230fc7eb05520bf413f85571e6e187a459c0d9194d1fae0f087eb06a610e472f47eb83c20abc15482fd01b21f0c1eb8e2d05763a241bb8d7d15ed1f0e28d86d483c309fc0f0451b96c6146c3e187ea9047072c2988a64902b14e433441e183c2391c40a81e105fa208c24f90490ab9208e0f082fd0552205479b861f0ab60d9c824481583c2191440a8d5f0611205640a8b5705523bac189481583c20fec0f082fd05760aa45928de30ed30794189461f8bca177c29a83ed14ea2f420f0c64303c1094e013835883c30abc12984bd135a0aa40f042539cb2190c54f82af0c3e12f407d80f505fa1044184827b0602205412983128c3f0abc154861f135a07865ab81e10fe9187e07d80f505fa104413d83010552205430f425384a6422230fd09706250ba683a82e885fb30ac17e446785523e8c233456d9f42106e07c835285fb3a8c20d82fd09ca139c60883528a6f190c49c441b8c8618e417e84e509c212d417e8c110c3e14ec682853705fa1394270886d0ada01a466a841b1c5e2d8c41186d500320734405461f84fe14de17e84e509c221b4273864320ea187c29b87e50daa054c5b1830b0b8a2b222b6ca29163e208a29bc3010c3e41d417e84e509c221b42738a5b16c6202471642fd9856190c17e863883c32c6454981e085fb0bf421c876904fe190c3b482af05fa14dc76b84788a6f190c31c82fd0ed20c0429b82af09ba138c25d88b314b62d8c7178ac9082609ec2b64ac99806098438dcf950e35296e27c84bb113a) (ReplayFast.packedGroup 6 0x25c1b68a6e876f211c24f882a8683041c369431599d6233c29443018602120c23f887486032fc444a42ef8a6616946aa906483d71b8c0f542d7816e36f2145c1dd054d0346068823284e71ccc4bb8361103909ae2e68b7083d7309c38a41d789b60eda0d6c4871f6905ae4e089fd1516193c4c74145920e16b445e412d8916114a04bc75d0c1e351c4e4405b80b62b7404b812d024a13dc0a281ad02d504960928e9111b106b607484c71b722cfc1948e570b8e15da0b5c16b0c4e29a42e785f907d60714494416b92ea24dc2fc81c51495051627b89311022274c2a489a4812f13dc09681451ebe20447508a051b7217e430887310d761c9435287270e1622a415d83290aa2025c17781eb20a1051645481450c4e05aa096ccb10b3204b20b5c4f714d2173c2fc898512fa232c4d28a3d1251051627b88a913a626cc4ba88d9137624dc2ca8a3d0bf2174c534412d9046048a092c2c5058e22f204bc9b310be23647a6893680b704b404b827300b6043c04a85b480b704b44928a7112de020c4a389d71c220dc404b826b02d62a74546840b0be226a42fe882d124a229430283010f4611dc37086eb0d4a1bb42ee867b0d1a075c145844d062a04740a281ad079e016c02e812482d7283c04b412d812e04b40b5834105ae190c46242d784e2079413d84f705ae189c315887c85af025416b8ab7190626d44d242d79b7223f42f68cb110e229a416b884f11721bc43ae836d800e255a1a0c341012e05ac0748271170a0db40934341812e04b40b580e9205617a41388b7d04e6043c0f2827b09ee0d044538931117238140ec81c512be2f8a1a0c8fd1ebe29a47bc859515210a1e3d08d87191105ae096809704e609c42f385e3050e0d040b5900f036e2b12143c8a9025a23f404b85e306ce40ac2178287108213243058808825b025c6958a4d01d1025e09686330026025c06f8add0b6923fe57c81fb03de2cb2319c9cd15ba18cc47e84f711fe21c44e149c99516272454449cd81ea04b2462c539201e1b64462487d93a627044ba887d138d270e6d38f790e4e1b8c4e148ff909e229c498887d11fd270e31385d50f2f10844e045b5924a29c44b786050b6a020c5bf412d825a1dc62db900f212206dc235857e8c1723f481587710f2e3de22dacab9038a25ba217c5b508d642420b5c2e101fa2d5c158803703ca05ac7fe842e82d7079415882e102d610be8198c9082d7206c39e816b066639020b5c81b1d522074399873d1b722fca096c9c3085e13a4751842f02d6270c170812d096e1d1c67b442f8c1603ec7df86430c7210bc058416b8c1605ac7df8d2901d12726003895c93873efc4d7c40101d1266612d8cda932703c413781c700a61fbc1928f0c900f029c403416b8a6605aa403c09d015202ac6558d63062513267b084c9038a201a4a8c26f18ee15045c24941815a01ec065492785ee34023e9c88d16861f4a42cc49510b1247e3718e609133189c16288988d570b0c35548999cfe2264534485b891e216a453c927058a229a462cb57041d22b60e283ea8ea7079459390588e131d4c4a887088fc708141be40af866602ba2adc281038e2e12143c9931a5e156c3f1828704da27444d789411c291f8e462897b115a2672143cd2f0fc60a1c23d8a011386193c54b42879b4e1c94352828703b2284c69b891e8fc7282c556864f1399156e46289930ab61f8c4bd88ad918e266459089908fc71f8c23d88ac8fc7369c39286a513921f8c456ca0105a2270a3f1c72f0e061c9c37a84ed1c4622b416887e293932a944e48ce7140d156e2ad8a0a941f305c1f649bd8396360a4dccc8103c926d60ec8ba09363335c64f903103d638246784113988a2f840898b1c92b3036420349518d4a31524a7c61114d21c9c31285d30c4e0ba438589bd0efe26e248dc1290d4d245e0348c8c918b231448b44c9923613247b048e987ea403246bc0fb166d22d646b88e9058e26c22adc8b5139905ae0b5855a928f29c426d892485ef129417b47438bde1d0a4a0c9af139a062c469493986f6146a46bc2cb0586235a49ac27b1d55168e2d085a30a7e0eba0b5c73b02d524ce07d89b5170924b657d84b71d8523d63fe85a089ef210427b48af8b5622ba3e1c6270baa26ec3e189c090c7063c43148bb8b9e0faa44cc5f50bf2226245ac2d1133922b64e688d3207e26ba431c1871169210e4d982c711d5208e2db85391c95204e2d485ab12a120262f68a690b0e24cc50b44f794da16b44b5444b8896250422584f68fd726cc136897c8f870ccc771877e8f7721fc44581b5113d132670284c88f67135c7ad47ab8f56046408a8ada8f572c0c08b8bd68f2f3ff440084830e651e560898c008eeb10dc74b4771931a133c5048d9f05a2266a302ca9d114a04044d4459f8c0a167a38fc5ad12011bce3798ecc8dd323bc37488f48de71bcc5a9838b1a291bce1c8838316a9160e198881d1ffa200440d8ea90b063dec24b8f66825b04b440046b18b9a1bca341c81b06621cf230fc4bd135a346a1f9cb0107e6315a10bcce1192a085c5dd4605858a0b244d8459f926a0b0c4a04537939e284416889a08a2708c40aa863884af095c55844f7859622ea27ac625133513663418a210b5a251a065c0cb045912962528a87065a0cc453544a5865e0cc4528449f8b56210a225c2cd0592))))) (q (q (q (ReplayFast.packedGroup 6 0x21da0b5c85910b626fa0a0c85f137610cc4e0412d930a10cc4c7408984b229ba03fc5ab1159016e2ca805b0282150c57d807f103216dc848900f075a0e9410283f702460f4c044816b0922185439383f90d5a1b8c37a837d139604b469d89c108f6364440a416b87a614dc4d086cd1c2902261e988eb141228444d987eb0d62350203fc14107a63dec30887270282016c03f8afb04d605ac04487310d761c94352814105aa0bc440e8da912450bc639886bb0e4a1a9424f872f0e061c9c356814100b62634168818b13961c4423d8345148e1cf216ac42f1561022639886bb0e4e1bd43718687042226844cd87ad1196062c17882f30e2208e44cb834512ea1cf46f5812905aa1c5c61c84531a4213bc044416b80b605042f78a1711d62824508852d12fa1bd47bd89b320ba1c84501840d068a05aa135c14100b601fc57d89891ef6184439886bb0e5a1c3c39386e30a86048c13583f9090620744918da91561120e02d81410e621aec39286a515f610bc2488483093f0bc40c58c5511b1120e397870316da2632217c53718aa273a1fcc7270d0e26844cd88cb0cd625d2135c60d142e25f450487c907f204b42d7816b075a3644158855a80ff016c1fb814100b6120c80783fb00fe22a4102826b1312184439386ad093e0ae449b85ab085d127e27a874b125101fe0a088a902822384504894304d6189403f4483828222a47bd86110e4e1c2c2b4849f0e621aec39286a5090613ac266896c89d72624815874b19ce24da241cf7b0c221c9c3858483093f3dec0a0894309d6127a2b4c3fb00b513ae003893e899b248c5508ab0893f16ac0e280070846278c47387dd1419120e4948f7b0c221cc435d87270e16001c70c88c90316267a23dc733138e2ecc488426b8b9e17342fc89291342232c45385ab09aa22b212ec3f701d1050607483f700b501fe2d58a6880b716540a0805b00fe299c4c2890713e6062c1658e3b1c2901fe175807f042200d40e18141130a17e4264861114de1cb40ec852d0d2a1c3c2b481ff040215ac11d80c307a216cc351825c80ff16543b8814100b600d40e1807f108209aa03fc035038618c4702807e828316540a043d38e1a210a0a0c60d0282016c0d186cd05623182135cf5f089905060a08ea3098e13242d48035038638142268923058e275212ccab1036a2a2a0a0c5a900b600d40e18f5f024b0494226405b8b2a016c1b3898514be294c2fc86110e4e1b8c7e2812d866204b2097c4c71d6101fe4a982cd1205016e2ca89af0c8218e41b384c70b5200d40e1844d00fe016c308407f8bf2219a02dc7270e16154419988dc806b2b740a08a6d15ba050401a805b025e01fc54c8aaf05d2314a097c08b15ba0504697407f82822b744088add02820ba456e814100b600d454c8a5906ce2a2202dc0350282022c56e86310c5e016c50a892109ee2a6455785f7031611ec03f405b806a050456e8a990bee0d9c3094035890605040458add099a00d4137812f18ee096435c805a84b309bc63b853f0efa2542097c14115ba0f4c01a801d011634bc174898b1cfd016e00e892b04d624844b5825b0ed6228201ac05b006a2b740a0881080b7022c30682e115ba050440d805b0f0e40a4097403581162b740a08d2f10360ba43238259046608b401a849e899b05042758411099a30fc32586b981f603d44a0464b8b5a192a266c4eb15ba133465885391cae2952266cadd0282120c04584eb06ce206c31884cd134a362c557464b95ba25aa275c48302822b742758a89154e22844c5904713a513ae0a08add124113360a08add118e3cbc39886bb0e4e1ab4463864b1b86234a241c08b15ba28540a0c1410e1a13ac0a0c4cd0e3e120c4dd8a6710fe050452f44cd86ce1332135c5ed0d6e1ae413587148e3f120c48344cd8906022c48389f314a626ec52f887f091e411a241c71f1ebe16a4241801d0e3e1334137875d205629a473f85f517d220545548ab113aa0504451475d923a20f446c84951b611c7e1b384cc8603100418046ed81062f3a266c6ed09b6133426b89088ddb120c2d4801d15ba172c4a7833306da17dc2fa8a7710462a2a241c4830dda1c3616582c311b11bb624184eb8116210a241c595090613ac4c285f90c221c9c39886ad0d761f844c2860d00b6370c4dd44eb8906022c4f944838906136c37685950c1a232c2fc86110e4e1cc435686bb0f06016c6e188d8890716a42ca85cb06660cbc241902b09d5120e4c7897f12ea189c2418a688ddb022c37684db11d51bb62d486ed0bf216540458a690c4e26ca376c08b12f9172e2f685cb0b9e173478d468d89221a32369ca610b5a258a346c5a90d191ac609489128d1b1c3419786b08c971c7c45b46338ba61f0a1fcc58b07f118ae26e90428c1709bc5c845dd839e22fa02ac41300a916d66b88e7082cf41143b0414189aa05020a1c4cf0285026e0b3809a82db090c0b645778706192a2a4c2eb113514a62088b5e8a1b004440344c98b6e413a045d0750116099466390091bee127e0db831289073dec72b88fc88ff2a244c5850d0f79113621188bb14d1022e83a8771011510be0e2826286db0ccc1978a30812f0ccc2a8408b812e183404580f900b5025e56e8cb115ba13dc4d7860d012e1f4c4124097935e292456e84f71ef6025c4b5889913a5025e30787270e16) (q (ReplayFast.packedGroup 6 0x379472a400980122e8402c8185023232ec22a8cbd02c22f2c06f80c10c5e1d14666907d06f2029c610843d196e160c09d805f184232f40208cb5008a1edc186831906c632e436384bf0d920ea2020cc21196600b40378cbd0096162472a8cb91bca29f46f38ca30486166c66040098bce178c02c8185023232ec22a8cbd02c22f2c06f80c10096192c01e86db02fa05dc610826f20fa0de4004809104fa038c759843709423c7c40186d48013160c65b843d00e232cc01e80770272055400481bd00560c3402083631bca379c11c8243195a233466040418c960dfc40183c30ad9002665b8071194608fc6238a7d1c16002c0048de50d3608241b182110082200a36dc26f0c5d1b5e08088c0826704e409d813318411b4e0988c208d7333f461046b1808a00aa22ac4551795192e0698b2301b2191e66e8cac8c5f37e45e5461999023a0230bc7e9000d184e44182ef1cc5175608b900e8b9b2e74074458986220ecc1d38f15010d15b605a8751080d143e0c4850e8a93045c2ab451f81d20b8228dc2ab0021134e2ff8fa509a5140e31d85c889a718ec008861c851717a42f0828a896b32cc6038b4488e700745224469968a32cc0fa8cfa85f306b417c42559cc60f54747412784aa42242b7828d024d10ae3048468879f1cec4a24383907615240c48a0c86f31164087436196962d3c25f8aee86070074226421795ee181c3b841b186062a6208bc1b11ddd045608a8117161506c610b807b0362398c078834a84f7204c369421798223bba107c1b1041e3bdc36b41f9842e0e0c1c88b0683ef14cc1a341ed8a72408202bc66d0d8a11241e787a500ad079e23e84771505032e0658c9919d207dc5ae40cb81962cf40fd8c8a802303a415880110856079a065c1f903fa2c52008c0cb01d20ac40f68011003e03f4115ce4d086a0d720f6c27b01d20ac406585ff03ce134c0f6421798ca0e2c58241ed8cee12d20f3c0e905623934065c27f185603a415880cb0c2e085c0f340cb81d2079c15885cd1a62032c21c8de303d9032e1bd851b019507b672f876883cf17340f380e905623e8461580cb06f60d4c07482e10de6207439e873310360d8419885891a45079e06585cd18563a5c744837903ce12d428d41e78cee032c2e68e971d120de40cccc2b0a35032e06580e9056218ec0cc86391856079c3a8815510da12d427c889d04561e420f3cc2b019617345ab81ed096a079a0f6c0cb01d20ac45ab8c2b0c7618e42e6851f03cf28fc7e58a430b1623c2065c0e9056218ec0cc863909ba227427c84e51cb230ac07d80cb036e23fc6508b7903da33620ccc1990b9a03a4158856d0332173407482b11d2e10e46988de303ca00ec3bb419981d20ac40f386170b9a0664215c0f91d1a12d20cccc2b033212d410bc42b086a41b43bb4199929a364c1fd809516ae07941fd80e918560c4c4bb82e110ea407c10b86e91e1e192c0c3819913c1079e28180f9185603a4309850301f203a4158894d01ee30ac7d085d5036e00140f38c93014625dc31780931736266423945d58a06138461587768a07173407482b120fa30ac4a685d516ae0794281886d034640c436686da8a07173457d84d901d20ac483e8c2b129a175430c8e8906f22d5c0f28a2d0cfe1abc18986b11b9e404406c85031dda25dc317864715c21eac43745d58c76186c2f08ed309f222740d185d48d63061459c8d9d0fea3d4c239461390da12d4309422b836e001411546a38c7a3512129c01304a519ae71e83ae8c971b6c631464791fe3472068cdf701a201aa317c0e91272184e17089771a36325c0fd8b588bab175441c8875038a2b522eacc43161207ec63a45cd81d20ac431d85cd0ea20d7427284b50c25173607482b10c7617342ea80e9056218ec309c27f1d89175621b8a5b1a8a12d22e6c27f0ab916ce4798189030e277a2d7c04b009e2d22207c71d081d0fe62f083f88b0732dc1e78cbc84eb010c0e582750f890fa622f845107d23af46b2422384b6088a29ac1cf1cdd13ae0c58c1c868309bc30181bf837e03d42758e6e84eb179429a860904ea0d04015447b8c1211ea2b9c6030c7a18722b5c0f511ad0bce30382f28ad314ec7d14483890603a4137860918460a7a133c26711e9153e14e8ceb060d13d62c58aba89df17bc60744cd8c0e403c5bd87a8893f189c49b41bf84de127c0df81c71cdd127e13784cd093d13ae8028dbf1e0a0a84059810c899b09bc73780f701e238fc802449f96ae06fe0df9001166240120dfc2a1053e2ba4612419b885e0c2c182819b05b606fa241c2dd02120a7220ac0250026009c75d8415096911ee13b903a88a704240ba8aeb1d7106fe05c87fd07aa06fa217c2dd19510fe62f285e9110102be2f784d7015d0f4e5b085d30baa1bec2a7437d94e20ccc546436d86da3e9a19ec5ef1b910c9619e877885e73d5406f900485e30c94848419981022762096c05b025a139c045860d1a9a397c2e081e9075a0662096c5430c1a016c04583f70246164c15880f9025a0b5629c8a5484d713e412b8d0e83330ac40cc414181f2016a096c54305c233ec2c1873c8117016c2a1808b0c8618e427387711961022e074840100b603e40d6805b01f2097404581c30ee23dec30787270e1617bc3dd812d01123b6c2d48a5314be15cc0a041ad835a1f0212cc60d1b36) (ReplayFast.packedGroup 6 0x52c6248c2105122b1a000c16f06fe002c0048045073a0e7c1cb8cbb164632dc0008be30886043c65c804120d22e8436580cd0ce605860a58090821f2c8c65b8cbb17c6110c0b0810e8003011400580010776043e18c825506b50006325800b02de32fc00c81a118920e5c65b839f16460e7465d837f001232e40008177036604e40a5810f174232f402083d91e5906ce0bb8009019a2e84020843d087e3e0c65e40018016037c02280fd0c96002c0b78cbf003206846248c2102b60e5c65b8cb907960e7c59180c1073a32ec1bf80090272043c65e83d902fe02e411a8f2d0001043e21f810f1a3d068606f804502e2373467581a70c1209bc73782a514e61cec4a282db07d10656230850082fb0124591416f801605bc31d8f8a82df05bc00584bc82df32ec00589ad02de18ec789416f9976002c436416180120f0c1dd8ba1013632e2087cddb20d103ce21e844106ea0f8c65e406b80d62c8a024c64b1bc1002e004864b0016043c65a80f319720c440248e2d1fbe05841d0880310e9058665e8cb7083a002465d8381087e126c51a85291891012608780f3197201241bf8cb506221074004843d167e0f145d0803307660cd435f86c30d8a19648348b87026332dc1cd8b2281e703cc65d800b0c960f5420384a10093002427c804881e7002c32583d5080e043c20e846f075e401c2358029004e005c1868327087632dc0798131087a110c21f8be30277233c65e4131878a2e8431b8cb708de0dfc1ea807d001232fc1d186d902c2033c624849b197a04c46f4817f184232cc14e830717c604ec6d6868082c3006465b864b01721ff411a8cc10a420f442d8410f821e32fc1cf8b23087207f40b0410f8016192c0228f951cba101c3fd83db15b1026e1c4804081232a0461040418f1a2e1a005c4e307620104624809100163564657400b9976138c0048cb507921aa42f085e50bd2104407283f9021e2f8c04d800b164600dc1cd8d77197e188465b858108862244447889280170dfc65d83b1083a00bc56386510ca619b4360833500161c64071c44109f232f204dccbb001230ac5ea8cb70ac62462048c41d074210dc5918cb501220e4465f409181820244017800900c21944329866d0d8213ec19a8cb7061a002c1eb8375087a116438c8be2812300bc004837f0732018465b86530d8213ea020c041068a00246b680499fb232f2020c4e3185632ba004c64b001231240488b23009232ec2dc817119d6373430480410136069c6da89ad08221f5417a8734813700246af8c48808300246248091164601242dc80df02e23a0c0718cad001231240488b23009216e40b8817d07de192c0b7824f194608dc28e8cbd0a0a33ac21e8dcd00822e8405d804b1842026c65c874911d105be0048c4902fa147465e83f50a0a038c6568091164601242dc8ceb087a37340208ba10176012c6598bef047205ba0bec0091892024459180490b7205c46e680df1ff2002462480911646012432585b902e206840a982fb034d038e0048c4901222c8c02485b902e2192c07183f507de19946e880091892147465e850501222c8c02485b919d610f46e68041174202ec0258cb317de08fc0b7cdc708d6308404d8cb881c700246248091164601242dc8dcd01be05c43b18ff8809301045d08091164602ec025806f00123124325852501c6068428c815902e605c465e8cb317c601241bf8399073a32dc2c18cb508920c3c1b18de51bce090c11c8cc101cf1714656404980123124292804901c7002462480911646038c07383e509ce33740b0ce5f1959039e6608cbf003201045d08091164602ec025806f00123124290878b1ba232cc0b68cbd120a09843ce40e381222c8c2e28646819317143c540c3842a086c651811718f5024600480cf189101060048c4902a20024624864b1bee2c8c04881a10a4a16e406483f5008102466fb8b230096033465a8009189205640b7817502e6308465e8cb300e239e40648cad07620efc061823919720c441e68663074d012607481a2808303a433340098c960024016cde1164500260c2805902322f2c65d80df001200b422c8379021a0bcc05a8e72805b002402c8185023232ec22a8cbd179632dc2c18049005a010452e841d086e32d4401802f02fa32cc610807102c2037c060804b0502070c0488ded1b5e3bdc5d08211047e04ec7194091861e00bc03881610182012c02c8ac1195a08e40af8de70d7e379459d84fb06720d8c1b285a9087a1114223810f067a0a0c15a82d8808305f405980a70b0632f40b080df0182012c09c828101f20244071845108b60f3c02040e3821e12dc301829e812304e46598c2100e2061428284e11d5a055c70b8cad05da0652020c059100632d42c18cb701be10f4228845b00822e8401e80b0805b012402c8185023232ec22a8583001232f40b08bcb01be0304025862f021a182421e84511fc600b45d08077007a1f7c03b8cb7050206cc113868f04521fbc6518cad196a200c0488bfc805b037c0868fe308a218246108cbd018200b409d8c210502038c00c8cbe81c706cc4a287ef064e32d42c48cb8809301640c28119197611542c180091796037c06081770d3e383c5d08eff01ce114466680df00b200b421e860900f232dc14081b3008629cc3f7868f196a200c10880491ca9002613780088123))) (q (ReplayFast.packedGroup 6 0x61c4ad40878cee1ce2035c6411a8a01aa032c06507260e2468c406b9d6214cc200855509c213748244065870e2d7202cc6cd18e1015e1a7835880ab33bc66981f116dd013e50c8ab303162492026c1d9000101263018f9280870d5c7ab40418ea6000201ec03901a100de5ae879518c500ce26f84e1006900b60168af115ba305c13a402d95ba37f421e837f035e00b42af836f18520a0c2d7803300f201ec03b807d00322ee45a88cdf1a1a342461a80bb20360f2c3658de50ce604145fd829b19f6059453e4033805a14c456e81af0f8a30a2016cadd164e3c14054827480373604232400d803e009450f400b8cee18e431d84b280130f0420384dd06a500060058cb707ae00245f180df001a006c0008033005a0dd46be82bb08be1fb465f8019128a1e82016c00b196e003401b801b00020c847698e888013002c65b80371976006c00085050012192c016802701c2308401e80490342194432b866d0d262a0451180f3197a0fd428e8b13189202fc5d0403d801a32d401b8cbb071a32fa016c00d196a00dc65d864b005a0dfc1c7806a805b010c610802d02fa31240068cb5006e32ec00d80010a0a002432580410cae1a4c05f8ba100ee00f40478b1301fa01546c8855a805b0004016851d197900b60218c21006e32ec004864b144619cc32b802d00360004004864b170e2e842938d451625010e00d8134808300bc563400b801a32d401b8cbb0036000428280090702002c20e84dd087603940208be3088641fc377866d00ae2a043698cbc8083000400584dd001a00dc21d80e50576107465a830f19760e040048ceb1892126c09d400b80160fec000400b8c96006c5898ba106be00dc65d80010a0a00240058be3088601042c1851d1892010c3c78c208087377405f400b806e32ec0068cb50702006c00080090fda2c8c5c386510d8a330c65e851d02fe419c62481330015010600d80371976003465a83810012110c72a86cb0ce62a045d88c20801b010465b804d00190106000804309be10e4022831700820d6c3cc8351197d0136325802d0036192c02183c7174200dc65d80010012026c21f85111979010e75880008083006c02080cd1741010618b839701be2f8c0708c2102c6036c01b8cbb0002141400480f3020619c433986910cae02fc624806516462e1c1c98cbe806f19dc00040338802000200dc751000100366ab8cb880173084237803300021414004838f001a18a45c383b11972195c1ea8693017e312428e8dcd19d61824803846b08c50006004864b02de0dfc0008cb5003600dc09c800b07620efc5d08033001a2c8c1d0839b1c6e32ec65b8be308860104043865f0cb619c402b8a810d7232f2020c16f00120dfc01b813900160ec400d83bf1742000465a8033001a2c8c1cd8cb7074232ec3258e3717c6110c04c80bd1d8e312436581490ce60242006cb8701761952005c037001631240a980cf195d002e65f801b00822e8401b8139000232d40b7837f001211ac65b830f001632ec1d08b23170e1cac32882110d8a3b9466085c5018632b2005c001196a05bc00d80370c9601042358cb7061e013c5d080bd197e00cc037813906fe002423783a30e7238dc5f1844302ba002c2328cfd184203745408681001a19bc33a865d0d9e021477282071982166c651400b80161d1a020c037000232d40b783c502a2052c62486391cbe30840ad8cbf0b8232b40388cc1018a08ec0fe8577026100de00d864b006e0efc58940378c9600b45d0803701c230840b7837f00122e1c328866d01be2f8c540843d197e1b1402c801b000232d43c587a10b8a33040f687cd10ca32da01bc0590016010200dc00b0c96006c06f8e37006e010602180fc806f000465a864b003638dc591802f197205bc1bf8009027200dc5d08b8701760ecc32a4037803600dc65d8cb902de0e6465b83cb197e192c71b8b23000232d40048151189203045ec80c90a4100de0008cb50c96006c71b8b23005e05bc1bf80371742010456381a102a23122020c0371742192c00d8e371646000465a8cb90622194432b86bd0d2601040bf817102ee32f46248c211a3e0e9c09c83b11625010601b8ba10016006c020864b003638dc000846f02de0e8c1eb803717422c8c65a813902a2312459481951979010601e81a8806f32fc325800b003638dc000816f164632d465c831106fe002431480bb076604e419b854713ee31ea00dcbe31972010465d801b006e010e02187a0808305bc1bf800907420e645918cb7009a01048348ba10d961e2c3d0867302c237b2026c16f073232dc1e583a1164632fc0268075000232d41bf843d089232f41ec80e30272039c6b58c4881cf0f640178cb700320134004864b018205748418dd317b21944290867d0e0a063411a8cb301720b4c0bd812b1841038e0b78399196e0f2c1d08cbf00ea0dfc32581a10ca21b1480d8521031a32cc28c8c4902be039a00dcbe3003610f4071401b97c632e40008cb502de0dfc004810f073632dc83486c70d9619743398a81184206cc09c8149029631245d08033017a006a0d9c00902de0dfc1cd8cb720d21b2c3398a811842002c50e410f97c632e40b7837f00160024591810f034219443368a81143a30820d0cb2300122e1c3c587a11bda2e82087c001196a00bc0b7837f001204e43148ba102a2) (q (ReplayFast.packedGroup 6 0xc60188131011204b451380311f520cc42c984870b1a1852018c081011204b40188a1b1302021432789b6810b12440968981149e403c3f189b6806302142c98030810b02242a18122806316a40408fa900b604e406984910e020cbc34686151e760364393872d0e5e10f438586dd0da21c0c1958ad3076a0ee41ca8f81079a02f401880851d160da2040cfa9011204b4045860d13f603fc09e89e912f216a404085f90b8e369c4fc87270dba1d6c1da413d825a022c4f98543036a164c09140ff8112022c30689fb1f5204b44f689711506277c2d48593190d022607f8141011204b404589f3011604944fe40898116022407f812d00b627ac07c89ff13ea04c62ca81b481ff016c07c859501fd04962fb8adf08ea3a9a07fc08901b23ea409685ed11fa184439386e301fe0c9409286271cfe26145298a5719a2102c2a24125825a26ea07fc5a90b9629a41998d3881b33ea409682c311fa184439380d90262270206cc2c31375022606c80ff028204944118088826316a40ca41258b52034c79e8f3b1c0a1c9c398833303861ab435d895d131e370c4e04089828204b42a18cb1011103fe02d80f901b2022c50889fd036a161c09e40d9811604b44f9812d104626145378f3d0e4a1a9467389ba81a703fc092812d01b2034c2d582110a86071470289230c0e04c44548989060504c6137907501d203d41548fa3068a4012092c5ab042203fc02d80351ebe00740e1812481ff03e406cc0ff0422372c30680ff042204c402d80d90b6e403c2ea81b712d23efa07fc08b0422150c83a82a903863e8c13780ff0b5608440988e0505e6332a07fcfa90b5603fc00e817720ea070c09882c502d6185460287270bae1b8c3cb417781fe3fc4098413d9046285a098c01d1f5216ac0e2844c81ff0844306808b00b603642db900f0baa20647df81b701ee161206cc08b1f5216ac09680d9038a165422640d98b560b245a18543141a27e44f888d50369034e0e2813900b6007416685ab0422150c22680d3099e135413780d901d20aa47d1813101fe3522098cfa9098e016c702801d0b9e1844393870b0aa20ca459f82f31561034e02d801d059a16ac22684d520ea04c439387310d76034c50841318c22173c5088af5113d036616685ab00b6007422684d5099e036407f861081b31c9c39886bb11c2034e09e8e1880fb03e400d811500fa3734069843703f2390c23240d380fa03e415d81a280fb0454158807d06ce03e408a813080fb07a407c801b022a036403e8a3f00b6291203ec01b1eca0aec03e83d5080e034c11383f302ee0c7c5c241f9862e3d8a06cc01b03fa31641348e2d01b2034c62881f9160107f662d81e9173203e400d811518560d7c58081fd0872315c1f983b3147e016c51241fd9cbe31440fcc1fd18c107a607c8b168263013c02d8838803703e400d84a1022a10441cb80cd0c1604c414080f51cce180480482b08263006c1cb84a1038e006c08a841117a21f6419d401b8942045415d8b3f187a395c31b813104fa08ec0f4823d04720ac43e587530ab60dac00d82e1096a07e47fe401b9a86383400d423d967e08ec098863704fe2f7c06b840e847704c4112834507e217142d1423984fe1dba098c1310c023a52098c1150472064c15884a101f604c4140423984ca410459f42378c8639f211ac53d1ce908a636681a30e81089e1f98e5d0e3504662d08e290b4904562088c3f0a7e1504137881501f603d45c28d7b013a029c054819316660b7c655827f0d3e3ada079cc7d022a046203cc41904ee15e423d402d803201dc03d8079056e1d5c3c2400d86de03cc5788f87001a056c016834b052a029c6ff846480ff14b42c5807e84372e042218bc2842b0014116411995ce04645ed4209992600141824207813e21fa0fcc05b103507c61808be883db20dc0c486d683d7073c14041bd82521aaa0d9c1b30379075e1558e95094600420dec835107e062c42241b390c624ec45541aba052143209ec2c90b561a7409e826283230bac074837f03210416688843d020a303414a81b2820b01dc5e3807b19c601e461d8d1105060414337869903660a3c68d8fdb047a06ac13f8c9e836709fc4d841a99f4a0322071c0e30191068612a8eae833716a426b8195866610920c6c01d0c2105f62c5825b038a185a0bbc1c7046505c625e8d3282df00a47ae4167855e08620b2c48b190d058e1558340818707e4061412b84ea14c43e240db961e04aa009c5b701b50036009800c82c305cc229415f8b5a075a0adc53d16e5052603c82fc82771794770413581be0c52099c5f103d504c61378b888257181c0b341178996130a087c1d11379040e13e83ec81e734b42ac40e789121dfc1998fae81cb425c59740e38c0e42442db85390f6a393431d8da507ee1874146844e81b714e431d80db0b91037629985490c2502b683a82a9039a045c217819b01e202b413340dba0463d22068c60304de2cd2064c63b0b6e1ed43cf85c8818b271442e810112e5030e6368c69070a2c2a05fc8e51d7d02ee07c80bb0136007402d88a0817702ec04d88a0817702ec23780bf07ee03e401a81c3084621ac41e887f059616a45ff40bf817611bc30a87270942190c73e86f510be225441e905d112d02ee255889e81370d24731409989ae353c76f870681232b8c83c8308811f) (ReplayFast.packedGroup 6 0x18ec57280d9050639b2064c897092e124c2408aab15463f445474099819228dc198808101c603b40e2896101322a8c242889700be063c4ad4099946e0cc420e85430d46297c1a980ef151e134c04c8aa881df28dc253803d112e21847fd40c9819202047d2899b024a36cc547840b01c603b42a3841f0dd619ec2c581fb15523d2c5518897031e047a064c0811b662a3c092863b01c603bc554852d013e297c6a680c8824b02046d98a8f08ee225a077c5ff183502060768aab01de297c2d48333024a02042e3813081c703b40718aab01de297c2d48333024a02047028131951e28dc4118aa881c710742a18131146e0cc42cb80e3122a28dc31d889700be35341a98c9b00722d9a098c131066629fa098cdb3151e03b40988e4d155214b42c588970be61532098cfa5133636cc54784b11546225c096ca3b1395038e1988597025a04c437386f10aa215342d4852d14be038c554413188de0cc4213412d8b2e18ec7268db71552266c29681d90a9a1c4c34b8661040103260e1812d01922aaa096c0ef006903260e1891505960bac5da899b01922aa481589cb0b1617ec0ec80af04da0b4452f86e50d9a03bc3518aaa81df0fec551812d003a121c30a872f0e0603b435a889681db10747d483fb13b903667d2899a8027084400940938506024c55584f3011a0764554409381d20a0c0458aa71a4a2b740e88961038603b406c8b271552163c44b83f700d6100c52f8aa311c62b0c04985ad181212545ee8ba70e5a087457940d98506022c5538add039603a47428c2901b103b6141808b154e03a40ea81d915523a1457880d9951e03644e540e180d62a9a06ccd2512c2297c2d68627058a314c0358aa2811b0abc2798040810b117c2bc40759a2615946834073803601cc20081e080e7006c039836709f101ce09c807300ea0d9c0d1407580e604a4619801b05522b8c3028bd280e704a44528c13031201cc55986450c5501ce4528367083501c62f88e4e80df0b2403f406d859a01fa032c07f157501560798b4100aa21d40328389163621a2026c06f009a01c43938075031a17d441485390bee01b43ff87c515b901be042804d00e21c9c0398075031a173c00e806f161a207a042c789009a01c43938075031a17dc00e86150ffe0454042407580e21c9c0268e3510521ec42fc8d3f0c2216542cc881f0fae208c035809b10f101c603a87b90d0e01cc161876d00e601c403780f90f02061c09f40758fe201d403886f518722032042c7f1091e1db2039c7c700e60134036808d011603a483a82a90ad210042418084811b01cc40f4085809a01c440688170dee1ffa039c7c7011a1ec40358073009a1db4604881680e71f1c04287270dea1ab4385804d00e641d406c40738f72013403980d98116207a039cea3098e070c321804d00da01c403a8073003a0aa42b484830a9e0b3c15e82c10c6217642ed854b098a201205dc06b0a66026c1a384e8811b02340264085809a1c9c042808d803a03a40e68d2520ea072c03686431b0603841078c2c810b3494356869d0f7203a456e81c30f1201c40378073058a0afc110826d0b5a0fdc3c9404d810a0134038807500de20343c087c7059602343f8840d01750236418808d102e18f476b40bb8286061c3b6408d810a1e0426a804d0f8e3a4c06c8684810b20c40268e8d011a0aac042807100ea01bc5db814b186102363dc80850f8e0b84038807500de1ec41688c37177a053c1ae408581760234042806f00e61e240a58131175a03bc07641318f8e01bc0398e1f04b62ea2077c2ab175503b63e387b905a21ec205dc0850b3618ec2e483d502de407a046c08d0b36023404290130a05023646f8ec9010b04c4042813d11a10216046813100de04dc05b80b507c20f741728157029a03b407783ab0b3a17ac05d86030bfe02144144137826e055e037813100e602345d788df02ae3e8405d4137811a04c4037859b026e180430185ff10522194042cd3d02ae021209bc1371d4a053407680ef1b190536098807100de2e343e387b905a21ec41558b8a826f166c0368dfb026e0eb40294137811a04c4037900708d63a3c335814d026e02ec3ff81570436205c3ed80d90dfa14220a6c08d026201c40378b95109a2e3c0a681578ffe205c276880c829b01c403780f903023f546ea8b8d0d0625da046c1311aea053405080b502f605d40bf88d1011a055c27c8def095233e20a6c1310ebe35d446882e301da2f1401285eb09fe01bc03a80b707ce0f8c29c88291782078c5d1413d829a0d72098c15506b903664068df51b4201c403a8073098a1ee43e385db1fa502ee09b846b0c022f9c236866b016a03ba042cba51792159c5e1404d906218fc15784f3055a0824414804d0f6101a67688abb003a01a41b380d880d301a47688abb0262021420080f90346178400e813d0c6e10ec05d838318c104f60d18639086a13e412b826b18be349c1ff4085880203e47688abb05d6275455b8085156104c67688abb003a10dc07fc1f11a2101a613781be803f007c013855b00d103667ba8e9c817b04540b140859246141402d801d010a2a2c44686150e4e1b8c7308aa8810b1414069805b12da045469382c70c4e00745ff85a9142e0bd4537403180b603e4096803114ce04b40188a83011213c47d485430b52048c040c59302c9)))) (q (q (ReplayFast.packedGroup 6 0xac00c8020804b00a400a8009052a15fc81a831d007617142e08025062500ae6848b5102d201e2014c045001200541378fa5005228a401580f91ca20d4c3048299125900ae00a80091f4a00a413787751d2e10e4015864107f604d471c8de30c120082015c01500123e94014877504de00ac30482991b8100ae07481a31d2e10c43ba85eb049a3b6423c80588053037c022806b182238c407e8431069a3e5408686091ab6118a012c0470085008639d8b851669005e02781b301a620e2004c017002a09bc004860702b6008439d8025007603a40228d6101f210dc5c2807b00ee02740539029033e084c079874c804b1cec7d58b3503262e12010c0090c0e005c137802101f203dc39d8d60804300640228009002e09bc79b8e9701ea10c43b2401f83be16fa004c01f086e007c00b800905560054137882f0972182401282a703c602a40104025905e03a416f8021855612e430484bd008a209c23685171a8a3f5a00fc01700120054137801f05260a3c0108add1669008601287730041009607c80e905be179418e8b851e120334074803b046240541894021863617aa00fc015002e0024155826f003e0a9c21585df004200ec01288730aae28a4818402581f210e40128e5f0a19009601d80e9068624cc5148035114a03cc5678e5b062500860108029004a03e42ab8439007603a45148e771cbe015200fc00904de0a5c00f81e3004200a40dd8025086217aa00fc009052e005c13780a903b61cec5c28add1cf5005e13f800984de03a400486071eaa0a840ee82df05022b3400f801704a6154c6b385730829007e0ee8607007600541378acd002e094c09588730972363c688401784de060c00f40098076005413780e900ae0a8475b829d0c0642940238f05035e02a405180b7001238fc00b802700a62ce401587f9114a007407f405784de015c30182a31b7e2ed202bc26f00ae0a0203cc3891a21015e1378dbf0546182401d801501d2389416b8009202a1e2a015c4370971002601d81eb1452002431c8d0916a20e2468885230975005e1a7806b080d00560158015002e0c5c074805700f20b7c3584079802e0c5c074826f0fee005401580a501420ddc02b82a7054201e42b882ab0cd202ec13c807b029220cc24b848b0eb102ee18b8377008a3582052c057062e1fdc1378045130d015e18b8e2f062e1fdc13780e900ae028605b82d706e61d3a02bc3171d760ddc29880568057005c18b87f704de0284075802b08be30fa050c0170142037c01540a1802e005408380a1062e0ddc298826f0bca15e401d87f701d239ec29885e5022a3ec45c290290625028618b80451af5005600b8317046a0052015cacb016a043200ac021002a0c5c13780a106ee0dd440a802a8143008405280b507ba094202bc0f504a50096012801500ae29e2015c8db06b1005e01583230642005c0138023005209bc3e8876506f502160358a28805709bc7178e75010a01e401581df2136117c29c8c3e80f309bc22c84570ae2426a015c0791c5e00ac1eb82ab014202e400c81051066122c24b875505761d62050ce2f1cea021413780a70212426c0ee85710af23aec532845d01d203dc73b87f2810b03a403c8e751c5e0aac3fb82df051e0a4404290150b8a1e6c08a8fc91ade19dc09d408580f20a3c615831304fe01e2015ce2f00f20aac3fb802b020e106405080f5080a12f47c6402b813a39d4717826f01d20214015876508be3894145408580f209fc06b80a10146027473a8e2f00f20aac13780e901ee15ac60c8355080a00d425e804f135a1294633407981761fdc73a8e2f010a03a416f807904de07742b8802b0cd203dc43d40bb8fee39d4717808501d20b7c03c826f1eaa117c4a28280810b09bc75b8085053d02665468ab3124a045c4eb40938c7e35445954081817618e2009c18b0e45001e01e8aab1f4a004c4cd8093141200f45558007146e17fc0688aa701323a5453d4013802625840408089836e2c9c10a408193362aa40ec88970126282401e8aab000e28dc4e582e105a236cc5478cc91476162c0708aa28027225c4cd8093141200f45558007146e004c6d98aa9151e07640be8aa700d604b4551403d807a001c51b880f010217e42fa8d5313362aa4137808912c2034c5538add1f0e2bc420b856e811302042fc899b003a354c2e8803d1546001c51b801b14f63ea474d4081807a2a8c3068007146e03240e18add154e1654044861120ea1cbc3988a090cf21aec040889714f612540c780f902422e4c48a40c981920362071c1c703ba08340e040d9954e001c51b83f714be085c2d48e05155103260038a371a4a258401e8aa3013614cc7318a7b1f520d1c19482ef090e297c2a48da70b5a245439382cd026500f65768007800e0dfc0748a091556166406486150e5e19e444b805f007a24540c38120807b001c01e8aa706fe03a450480811f3500f60038aab0b32032430a872d0d2a0dfc44b805f15ba03a469281c3141240644b0400786fe03a4003803d01a33eac0098960807b2a9c1bf80e3000e3ca472685ff0132075c53d40078cc218ec0038961155216441bf80d11336076401e80e481a3001c4b080d9154e0dfc05e82ab01a230ac7438a7a800f03645538aa90b220dfc0e280070e261a5c101825b01c703a450440d9912e017c554859106fe) (q (ReplayFast.packedGroup 6 0x4c1fb8543015216a402240a98bda372c02d800d0e52004c1fb80a9120d02ae1fb801281530b9c00340a78802004a052c3f50025025e2d4809681471d4401840a18c1a01ac17c409d92ae135c4ae4081865a002a03cc7a308ee3d3a014c029001101de50c807700de1d4455940778ea2001c07c82f915662a344d586ff183901be0c788a480cb2bec49280071432013c4eb81290d5626a41fb800880bb340c67f84bf185d004e004801280b317f45e640299de612bc7d680bc8027004c02a80290061015e1b6800a80ab03a402b80f900a9015e01e89a480ab1834074800b110a0ac44d288a1007a30ac02f8b4d0ea212f2020c5750081014e197840100150046004801080a30cc4005404d83b20232025c6430101011e599857b05b60b7460a8008808b22bc480403d8506016c50a828300b600f432789d2807b0a0c02d80451242011c29c8283201e16dc1fd8aaf007a062c3888a99036e3f22023c28300b624846978045006a011c141900f0b6e0814112881b13a6300c15c8eb10d5a352c5574047806a070c141805b124229b426d8d2f008a17b44b584f7008e1a841748634808f020c7008220808b0a0c02d8ab68087026c0044041836e426201dc4f70e29002e00581a90075002e521800901d2279c0228a3f0abe25fc0ec800b001209fc020400b85d6002401d800b05c218ec31c80470b16010c0ec90410f3e3322023c00912ed0116012803a808700244bf400b807600940218a3f00161abc037894c8087131c01d8ec11f5228e407c88f8807700ec5228009024500ee52280139a4a002407482d5002500e631284cf0e2900ce0d18abc802701ac608800915ba26e40e1803900660b240094033801200cc4b3896d125222f40ec818b0346313a01cc009137200940048a1712fa0ac43f340338b1e16644a440139ef6096c01c8e3500661cc44658013134100e65218ab11246124479f4033867e386c71a4025804a0ab431d806b1656059c3f285df00761552012c63b00660094692806b202218ec0218ec500723c944ac404380d618ec0128d25205200ee0e5827f0686188c1ce8f8a80730e742ae40258c760094762827f0c45009631d85c91f4a18641d08025062500ce2ae85550bbe1be2016c00d021500ae68e850718c500a600480218ea2016a00fc00d0e4e17b48158714802f038c6cc400d801a1004004400d803a18545f4818d0bea007430a800d15621254451400d803a18542378017001a002200bc017022a007430a846f031a17d40108491005a007c4b680d3156d008655780d312cd007e20888fb06de2bf400f8109182a02ac27f4017803a06b430a400b81d2279a004c00b0386002435780e91f4a005c01581cf147e00a401083fb06ce215401989e511ee289417b82cb1af100ce01483fb0012289c0048875002e002c01581cf147e008401483fb06ce03a40198855038610cc2d489db05960c0a019c8ef086623b2014c0090016005c014402b802e002c004802b15f600a6019801d005100b60168a3e806700247d28a4480573e940048a45001203a400b867f0016070c00e802900d628fc26c812f060500a6074827f0051009613f878a804300247d28472802f1d440048fa5182228fc01980f900160094514801d003236244d6860704de3bc413f8993124d002e00b8bb5185600ac010875101f2304425e89ad145226c4005842d1a6a08b42e185128043005c0158c2b176a0024074803b007215f40e48b571452008201dc6af00d60d9c57d8a3f145200d44f28abb11ee289451782cb015d00e643a81a30b661d02015c02b0c0e2bec57b402b802e064c0048fab147e09bc6158bb51cde21d4074802b034616cc3a087af052a07745c28e7b097a26b401c402b985600ac0ee80510b8a0c4a015c01703260bc40294017976a00ac320801700123cdc0198a3e80732bfc0794033801200ca00bc02b0c822ed400480e9002e075456e8a3f005a27944a5817d157500ce0168a44802f03a40d58c2b0626373c8138741002e03e43e784bd135a28a44d8402b98562ed4737800910ea03a401583130066177c30486070532155c51486390db236740798435097100ce0158bb500121abc07483fd15ba1ea431c8a3f098e00cc032894a806700cc016402b976a00245228e6f052a30ac004887501d2007456e8a3f0072091c6ce802b022500e60048add147e30ac00e8e6f052a21d45bd894d042607146e28112805b034c4a6402b838a2532014c875034616cc63040259b12407407c89ac8017002413780e905022ed443a8021097a26b400589b10abe0a5421680f3034605441184021801221d41378bb5050203a408a80f9097611e40d189b1052a03ca005c04d001221d407484bd135a2ddc4d888210096017414a828f19e203cc30f80d5034e05d40b681708013002c33b8008802b071455c400b8016002600480150331002e00582ab0012005407484bb097a03e408a81a304fe30ac061801795ba005a005c009002a03a40108563004a0fcc6f98e4502c203e40a9800a804b00a43a880248053009407c8009002a00842b18ed10979009607486cd0012005401086770ac5008601c8e6e8013002400a80e90052181c0108025052a3c72012c5310c0e09bc7c2826f0e7614d42188ee90a5e0b7c814802c804300a4303803b002a09bc0ad80250e76) (ReplayFast.packedGroup 6 0x1394010840d09c2139c01d80850c4a131c04e800d05f21dec2d685dd0025027601082f90f65021601a82c30079012600a8012808304a404e401f803e08ac024401f8092007c1cb80190676056c848900f0482010478b401f803e02b4006401f80924114074806b009241141a68e5d1f2a304479b8d590032007c02780db16d21d9c2e288b30afd012602480a5014602bc1a4800c809302dc04280490b162ac2024c0b701620e7468280490b16285a024c0bb016e01242c588a31476275205dc0b70c7632142c58a9a816f009445080b1073a341404280490c7632140128a99142a2abc51d89d28163009405780ad156d01267d280250092341425780b0809318ec2148c85004a012404284fd017a02c405b80bb073a1ce406280c301f2068a062c58b10a1030e23e818f18d615842b28c73024e312a05ec0250b16267205dc58b12f502de2c589908093269c02484af0011021620080851fa2146c25640b1815e02b44d1406186fe0182022c37f008900fe1bf803e80170e2c005405f80be002a057c591001502b62cb800a81570e4400540a7891a002a04ec62718f1024604e83fb0121027600e84db0075024601684d5003901f6074804e80e7346c2218c00803f01ac06b8c1518220692007c0e904ca190c26480a5080602ac10580ad016a10b42de809d046e006c76a800709f201f404880af20e6003c039801f014e2faa057c179006a01ce039801c813b027412e803a813b10041d88ea309d202ac10580ad1d4609943218197061609fc04e40ad96663052055c3f704ca08bc2018ea302aa3292006c00d157101de006807680df00340374065801a019200ac00d00290266006809880e7003403940a9801a2292053c00d0189013e006804e814b003455d40a3801a13d2050c00d06f9025e00688b481170034225407d801a078203dc00d0b3d01a6006837080cf00347084055801a2552025c00d1ff9011e0068832808b003424c403f801a127201ec00d143100ee0068a70806b00344eb4031801a2a72016c00d156500860068a8c803f00344b9401d801a249200bc00d1351004e4b7800d801a349403e8017003a2adc71a8727003e2a2448f8006801b00c400e802105d200340098017156e26944e9864f058a285471a8643077a1c9c73e802c8063008400e896a80430374009400d8026037400987510042139c751800d0e621aec00e8a1500622282016c01d0bda387401d4021803a00b448582e9003e003439886bb0e4e004c2f687511f521c5413d83b7006a16b4010893c806b007401889ee805b004c32181cd20ea097c056401f81f2004e0168013008e029c0558013005a349400e8f61003a003439787031072007c08a8a910362142c557401f803a20e44128688802702ac01a802d0026007c0e6804b19aa1e9c0e985410231007e05380ab1ebe00d401680131152007c0338027007a3bd405b85bb075e3abc27b4027804e043c66a403d823214cc27b402d802e00f4009802d0b1e398c04d80a11516248c4d3832900d6228c558864d084d00b601e806b007a2b740e18017137234942998013005a248c45e891d119620f40ec849518120154393872d121e3ea437186950aaa0fdc0ff8329177e05145d3821d028d00b601e85330026005c01f89a110ae00b424a87270dc6155404d8329084e263a01fc03d002e26e469280130bda0114425889f114607640168727007e0fdc43f4045807a14cc00b8f7b0c1a015417c860f0e4e1b8c0228a831466109a022c0171ef60114307403f876200fc5158083157d015604d8012807b005c7bd801d134a2484658803d11420154557802d092a011202ac01d1daa11fc0034017842e005c034801d07ee015200bc26f099a005c0528216802f01ec03488190a72181c2f58409001a1c9c37a801d002e3ea400381b10eb6130203ec01d014e2aba03dc823002501a62db80131d0a068202dc0f1021d011639787030a1d00c600e8aaf004300740c78e1912d5007602280ab004200742f2841300b600d40e3807b023100760108141006216a401080ab008a150c00e800d022a1c9c385826f01f200d40e1854b1db614ac03e8ee700d101f601080f9015609fc01a407b80f6366202dc0f9004100c601080f900b602ac0228031008e27ca018c02106ce0bac05580210a861834022807d14ae299c43f818f0e22001a010c08b004200c2045c00d0e5200742f6808b0152070c21180a3012e02bc2d480a71f52237432440af812e02ac5294097814602a400e800d0e4e1c2c0e1808b0156025c009800d13e6241c057840114cd02be3978703090e13aa051c0a9003a0034393870b0386022c39787030156028c04b89f310fe123c3a88fa90d6a299a051c08b13fa028c00e800d0e4e02a40e184230156294c2778751150502a60098045015600d40c9800d0e4e1b8c00e826f01ee03c42008fa90152066c28a82590842102452b8609016102a6055801d011610047d48633001a1c9c4fe8a8313820b0c2778a5281470b0c4e0409d82aa08ca045c047008b0114051808b001a1c9c385801d0a86004c83a81cd0386245c2db896d1db60fdc27b4045813a0112051c0a701a502763a880d3093e02ac0518dcb01f2034c2a185ed09ee027438a40a38e4e0034051404580b6372c00983f7008a210400687270bda00e601c8006808b))) (q (q (ReplayFast.packedGroup 6 0x166004881c80ab0024400405380121cf2027c0090d9901367d0800c80973934006404989620032023c61b0019010e257800c808318ec006403f801227ca01ec00911d500ee0048a02807300244fe4035801227ba019c00905c100c600481a2805f00244354029801225f2013c009142900960048a1680470184359803e80230064000c011000100766d9800c8037029c5ac400b8012005c4c789fd00362a0c005888b1476270200dc00b087a00042008010802f3e94006400b80162a0c53b800d00360aac2538007001200344fe898f1c9a2a2c48d89c0801700244fe818b0a0a00340048001055629dc6d981a3111630ac28f805f0e7a2c0a004c00d055e00060068fa5001a006c00b8009004618ec0128db31e521ce47679079095e178c00083f11c9200a43f28b2b080614ec6a880b9004e2124703815902e604e47d08f5d000e1efc1b0805d003a00bc62f8c4d032100260068f290a3e00246158b45001633cc0558cfa8017002428f800b09fa33d2005c51f001230ac5a2800b19f5007600e8032802f008c0dc80290492005c3c5402985c2008e004800119f607540f781f308d232446eb8ce4800300043a98f29001900760ec8022802f024c0064009801a006c00485cd09e618fc1678307030a007401483a5060a035400b8007006200d4019886500ea023201aca9b10a622244cf40339ed62682018c00d003600242e6863f059e0c1c18280d50052005c003801d022213cc1048285009a008a016ca6f03b22612014c00d001203a46828029001e12bc5ab8b2b1b4614ec0044029801a0024014863f059e0c1412582450432177c2d34029801a002431f82cf060e065c00e87e5182a03a200ec2ad001900260068fa5001a0094006802d001a0074615881b0c76002400c8f130e7a2004028805f168e0d4c6a687748013157c00e837b001100760068f9f0e66006c29b82cf003a00a407c880120fa1cf423b8ccf0dc21bac352867b006600c44be818f18c225d46e382b6806704045f68bfb023604740c781f513660acc02c403180660032014c00d131a006c29b8031005200ce00a802d9e522072014c01b0346318200ec01b0a6e0b3c0db8001003a2634016878b019e38340198f45005100ce00d853703e63144018c189100100b677b8e090f4100a60db878b019e31840c5897c803b06dc07b82871dee018c3c5401b810e0032004cc2b001203a4139880100be2d22009c00d0026009468284e509ba18dc30d86030bfe188c00c90971bfa00441f8801b1ae63354114401b801a18dc3118019002237f46624013801a18dc30d85e1002500562c5881a802710e421d8ed31d3e004c0068e4d1a0a37f4014827f011208a2009c00d0c6e188a007c025001b00340358041002a026c021800f00320ac423c801a801b005407c8035007200ec00e801506ce003c00a800d0bde004c04b809100ce02c439b8da1003200c4016905d000d004e01c8055001e022c048800d0076007400980490066011c052852d20561d0a019c01d002600ec0418049001e00f400685ef00a6013c111800f012a00ca023c0832122403c1d282050dbe057a01cc00f00c9008609480068037003c00a8019097601b200bc02107bd003e00a801901d20fdc04d800d003641d407c81c300ce003c00b8055014a14b4051806901220faa00dc00f002a03a404d80390082019c00d80a4808303e400a403981d20fdc3b84021816636aa00ac021007200540748401005900e600a80a909121344007809d0026001c0338035081a0bfa00bc46720e9005601a8077002a001c04e80090802026200ac007002a3494458809d009600e40488097002e010400e4039802a34944588751007a3ea404e804b00ce0b0c0374015808e2bec7d4803d00f6027400980210be2096c01c900f000e0814312821f03863cdc00a403980263ea401e804700f6029401c800d00ce01fa01cc0210be2004c04e888300b6007401c86b680b7220c0fb807d1c31011e023808b013a00ec01e801300420074041809500b601ac0278e190d6e00cc846405b8076020c01e825b00420274006801501421bb47cc86a10ba601c2023c07b0076004c01084d7008e003400a80a10042027404283d31d620be2023c04700b5027605a809d0b5a004a02dc5331822016c2ab409d813a00ea05ac09d007602c62d48d250019027604e800f00ee019204ec09d001a16ac009409d80d6220c1fb80e90012001c01e801d009e005c0de803480db068c0278c5c804724bc54d401b80da003200cc0230036006407482e1009602a41588c2b00be2d1200dc09b013a008c00d800d014a03e4058862d00d902c6011801b0092008c07c8091001a029429683f70036015400386250b160faa04ec4a10032389a036c091002601b400e4023894600643008e5301620fdc01180fb191e0272058cf97094600643008e530822027418b80b11b0902767b786371909008e04e85b50c02128c00c841101f603d47298be50bd609c408180231d3102c605a8df92079027634585b50c02128c6b38531126a155200cc0430c12045420880fb013a1a3c83a800d022a03e4208860901f602740458411022a182407d809d0092001c00480f90822045430480fb013a02441fb805501ea189461f852b07d6006440580a2813b1a3c5da406f805a01bc39f4085800e) (ReplayFast.packedGroup 5 0x14b400f4021801201d200fc001003a1d4454a809f14cd000e2c5852d0002005c00e804d0006000400e8505000e010427c80e7033a00b466c401b801e000400b89a7114600dc55b8025003e007400d804d153629bc56b86e10d4a31fc4ea401f800200dc01288a3002e269c491818700f2007454d401b800200740048a9b08de012c01b84711561006628280770912007a004c4010001001603a8a9508ee227a000c005005e01b4615800d0002003c004804d00ca00d402f8b52801300e4006801b0003003c615801700b2002402a800100be2d9c032804d00e5001600680050032008402680628043005c002801900b20134451801b801e01b4615805f0036010c33b8031015a018458140198032003c00b80af0066014401580af002e0134021885f107a215c01086a6808701b46158070806701b4615801700b601c4450402b80aa017c05380ed011e013402e4019809a002a002c043000a003c00b8053004600ac00c803300ae16a43844005808630ac00b800f00ca001400480550002017c5b34005801e019403680af000a014468b4005815e01b46158017008e0764002404780ca01b4615801710a2260c02f808116a5010e00b805900da30ac0348047001e017c0218065018e2d4a034c01700b201b4615800f00ca01a45a9805f114501a6040806a800300040344035800200d203bc00103cd015e000805680eb0004541407380023a5a037c001118501ae000899480cf00045ab40538002014a020c041212d019600083528073000401c4063800201aa023c001110d0116000888a80870004542403780022a2a019c00114a500ae000898e80470004544401f800229da00cc0011381005600e8a9880270124018400b8002002a008c001007211dc01d4003800229dc4e08a3b131d000600b80010a0a00540008003003238aa001c0110086000401980030026000400c806309da001a009c011000200cc0098055002200cc0008019008641f4009806308fa31bc605818f01f2019a009c0430007004c02080470006178400f843a800700ac68d400180320004001840100c9000e00c800100e600cc02180130082006420e80470bc210ec83e806f003e0e7c01b8d1b18022d7463180450182057437780230cda000a039c0330032004483e80430026010402385e108760e5c00f80731a3100166648005164e032a038c05f16b9006e02f801a80df0044200801480db005c28f400b8016243a035c00b121901a6029805100b500d601c8051010200d200ac0f9006100260048014801b06a40064067801207b2032c0090a6d018e004873280c3002441c405d8012263202dc0091035)) (q (ReplayFast.packedGroup 3 0x1c557818f017d0026000800f002e26944508023004e061c03c80148007000400d80170a5a162c001800b001200bc0148011007a007401d8b9f00f200fc1fa804e80130004001801b0b16005c0098857000a076402080088027000400d80030016162c296801700ce079400988cb00de00740028187132e2e7c3d1898512ca0fd44d040138002162c0ec80050013002466b8049009d0026000800519ae004c627400380060016000801d0012001400c804508e22252008c001005e007400840038002006c2c5852d003e000c01c801d009a00ec04f803e803f0004022801d009a081c44a40038036000c010804d0b16) (ReplayFast.packedGroup 0 0xd001e005c00189a51142002449080050002003c00a80270ea2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23205 : (runProg 6 (evenMask 217) (s23205,get4 s23205 0) p23205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h109 h116 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23205 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4620 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5619,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z7263 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u121 Z3047 121)⟩,⟨⟨Z261,(R Z4859 u76 76),Z261,Z261⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5772,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2251,(R Z7499 u116 116),Z2251,Z2251⟩,Z3445⟩,⟨⟨Z503,Z5006,Z503,Z503⟩,⟨Z1651,(R Z6783 u28 28),Z1651,Z1651⟩,⟨(R Z2452 u127 127),(R Z7744 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3760⟩,⟨⟨(R u71 Z751 71),Z5454,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6914,Z1820,Z1820⟩,(R Z2663 u116 116),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4692 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5657,Z1101,Z1101⟩,⟨(R Z2159 u10 10),(R Z7322 u28 28),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R Z5818 u109 109),Z1390,Z1390⟩,⟨Z2270,(R Z7564 u116 116),Z2270,Z2270⟩,Z3534⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z5046 u63 63) u127 127),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u65 Z1700 65),Z6807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2495 104),Z7800,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3835⟩,⟨⟨(R Z806 u76 76),(R (R Z5493 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1862 104),(R Z6961 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4342⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4773 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z7407,Z2196,Z2196⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u7 Z339 7),Z4953,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1473,(R Z6411 u28 28),Z1473,Z1473⟩,⟨Z2316,(R Z7596 u28 28),Z2316,Z2316⟩,Z3633⟩,⟨⟨(R Z675 u10 10),Z5245,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1744,Z6835,Z1744,Z1744⟩,(R u121 (R u117 Z2551 117) 121),Z3878⟩,⟨⟨Z859,(R (R (R Z5550 u63 63) u93 93) u127 127),Z859,Z859⟩,⟨(R u104 Z1961 104),Z7016,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u120 (R u104 Z2912 104) 120),Z4450⟩⟩,⟨⟨⟨Z163,(R Z4826 u76 76),Z163,Z163⟩,⟨(R u120 Z1217 120),Z5732,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2233,(R (R Z7451 u28 28) u116 116),Z2233,Z2233⟩,Z3382⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4983 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6758,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z7652,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3707⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,Z6857,Z1773,Z1773⟩,Z2619,(R Z4024 u76 76)⟩,⟨⟨(R Z964 u84 84),Z5592,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7213 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121),(R (R Z4552 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4642 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1044,Z1044⟩,⟨Z2083,(R Z7276 u116 116),Z2083,Z2083⟩,(R u121 Z3060 121)⟩,⟨⟨Z270,(R Z4866 u76 76),Z270,Z270⟩,⟨(R Z1364 u28 28),(R (R Z5778 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,(R Z7512 u28 28),Z2255,Z2255⟩,Z3454⟩,⟨⟨Z538,(R Z5013 u109 109),Z538,Z538⟩,⟨(R Z1656 u94 94),Z6790,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7752 u28 28) u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3775⟩,⟨⟨Z771,(R Z5465 u109 109),Z771,Z771⟩,⟨Z1827,Z6921,Z1827,Z1827⟩,Z2669,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4707 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z5663,Z1114,Z1114⟩,⟨Z2164,Z7329,Z2164,Z2164⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z325 71),(R Z4923 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1421 90),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2276,Z7575,Z2276,Z2276⟩,Z3579⟩,⟨⟨Z609,(R (R Z5221 u63 63) u127 127),Z609,Z609⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,⟨Z2503,(R Z7817 u116 116),Z2503,Z2503⟩,Z3860⟩,⟨⟨(R Z810 u76 76),(R (R Z5508 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1897 u53 53),Z6971,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 Z2789 62),Z4352⟩⟩,⟨⟨⟨Z88,(R Z4782 u76 76),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z5709 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z7413 u28 28),Z2207,Z2207⟩,Z3323⟩,⟨⟨(R u71 Z362 71),Z4961,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1515 62),Z6717,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2351 62),(R Z7603 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3645⟩,⟨⟨(R u74 Z679 74),Z5253,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1752,(R Z6841 u28 28),Z1752,Z1752⟩,Z2581,(R Z3974 u76 76)⟩,⟨⟨Z897,(R (R Z5560 u93 93) u109 109),Z897,Z897⟩,⟨(R Z1975 u118 118),Z7035,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4833 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z5738,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2239,(R Z7466 u116 116),Z2239,Z2239⟩,Z3388⟩,⟨⟨(R u65 Z427 65),Z4989,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6766,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2396 u109 109),(R Z7703 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3713⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z6862,Z1791,Z1791⟩,Z2635,(R Z4042 u76 76)⟩,⟨⟨Z969,Z5598,Z969,Z969⟩,⟨(R u104 Z2057 104),Z7223,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 Z2963 121),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z5637 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z7297 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z295,(R Z4871 u76 76),Z295,Z295⟩,⟨Z1373,Z5796,Z1373,Z1373⟩,⟨Z2259,(R Z7522 u28 28),Z2259,Z2259⟩,Z3471⟩,⟨⟨(R Z544 u76 76),(R (R Z5028 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1666 1),Z6795,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),(R (R Z7764 u28 28) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3782⟩,⟨⟨Z779,Z5475,Z779,Z779⟩,⟨Z1834,Z6925,Z1834,Z1834⟩,(R u20 Z2676 20),Z4326⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4731 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5671 u63 63) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u74 Z2171 74),(R Z7356 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z329 71),Z4927,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5846 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,(R Z7586 u116 116),Z2285,Z2285⟩,Z3611⟩,⟨⟨(R Z646 u93 93),(R Z5229 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,Z6818,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z7831,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R Z5519 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z6980 u116 116),Z1924,Z1924⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4807 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,(R Z7434 u28 28),Z2219,Z2219⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z4969 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,Z6728,Z1554,Z1554⟩,⟨(R u62 Z2360 62),Z7615,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3656⟩,⟨⟨(R u74 Z689 74),Z5261,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1758,(R (R Z6846 u28 28) u116 116),Z1758,Z1758⟩,Z2586,(R Z3998 u76 76)⟩,⟨⟨(R u90 Z910 90),(R Z5572 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),Z7179,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2940 57),Z4488⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4842 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5752 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2243,(R Z7484 u116 116),Z2243,Z2243⟩,Z3425⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4994 u109 109),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6770,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2423,(R Z7728 u116 116),Z2423,Z2423⟩,Z3732⟩,⟨⟨(R u71 Z736 71),(R Z5418 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1805,Z6868,Z1805,Z1805⟩,Z2655,Z4062⟩,⟨⟨(R u20 Z976 20),Z5603,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z7244,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4672 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1086,(R (R Z5652 u63 63) u127 127),Z1086,Z1086⟩,⟨(R u121 Z2125 121),Z7309,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3116⟩,⟨⟨(R u7 Z306 7),(R Z4883 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1377,(R (R Z5806 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2263,(R Z7537 u116 116),Z2263,Z2263⟩,Z3519⟩,⟨⟨Z564,Z5037,Z564,Z564⟩,⟨(R u65 Z1692 65),Z6802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z7780 u116 116),Z2487,Z2487⟩,Z3823⟩,⟨⟨Z794,(R Z5482 u109 109),Z794,Z794⟩,⟨(R u104 Z1849 104),(R Z6936 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u20 Z2686 20),Z4332⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4745 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u74 Z2180 74),Z7367,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z333 71),Z4932,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1469,(R (R Z5862 u63 63) u127 127),Z1469,Z1469⟩,⟨(R Z2292 u76 76),(R Z7591 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3616⟩,⟨⟨Z652,Z5235,Z652,Z652⟩,⟨Z1736,Z6826,Z1736,Z1736⟩,(R u121 (R u117 Z2544 117) 121),Z3874⟩,⟨⟨(R u65 Z851 65),(R (R Z5534 u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u40 40),(R (R Z6999 u28 28) u116 116),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u120 (R u117 Z2854 117) 120),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4816 u76 76) u93 93),Z141,Z141⟩,⟨Z1182,(R Z5725 u109 109),Z1182,Z1182⟩,⟨Z2224,(R Z7446 u28 28),Z2224,Z2224⟩,Z3359⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1574,(R Z6754 u28 28),Z1574,Z1574⟩,⟨(R u62 Z2367 62),(R Z7630 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3668⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨Z1762,Z6852,Z1762,Z1762⟩,(R (R Z2610 u116 116) u122 122),(R Z4012 u76 76)⟩,⟨⟨(R u20 Z926 20),Z5587,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7199,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z2946 57),Z4516⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4852 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1316 90),(R Z5761 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2247,Z7490,Z2247,Z2247⟩,Z3437⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5001 u63 63) u127 127),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1640,Z6779,Z1640,Z1640⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7738 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3754⟩,⟨⟨(R u71 Z745 71),Z5433,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1815,(R Z6881 u116 116),Z1815,Z1815⟩,Z2659,(R Z4090 u109 109)⟩,⟨⟨(R u20 Z983 20),Z5612,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z2069 104),(R Z7254 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u57 Z3022 57),Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4624 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5624 u63 63) u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z7265,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u121 Z3048 121)⟩,⟨⟨Z267,(R Z4861 u76 76),Z267,Z267⟩,⟨Z1341,(R (R Z5773 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2252,Z7501,Z2252,Z2252⟩,Z3446⟩,⟨⟨Z515,Z5007,Z515,Z515⟩,⟨Z1652,Z6784,Z1652,Z1652⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7745 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3762⟩,⟨⟨Z754,Z5458,Z754,Z754⟩,⟨Z1821,Z6918,Z1821,Z1821⟩,(R Z2664 u116 116),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4702,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5658,Z1102,Z1102⟩,⟨(R Z2160 u10 10),Z7323,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1391,Z1391⟩,⟨Z2271,(R Z7568 u28 28),Z2271,Z2271⟩,Z3545⟩,⟨⟨Z599,(R (R Z5050 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2497 104),(R Z7801 u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3854⟩,⟨⟨(R Z807 u76 76),Z5494,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1868 u116 116),Z6965,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4344⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4774 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1149 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z7408,Z2198,Z2198⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z340 7),Z4956,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1504 62),(R Z6443 u116 116),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2318,Z7598,Z2318,Z2318⟩,Z3641⟩,⟨⟨Z676,(R (R Z5246 u63 63) u127 127),Z676,Z676⟩,⟨Z1746,(R Z6837 u116 116),Z1746,Z1746⟩,Z2560,Z3879⟩,⟨⟨Z864,(R Z5553 u93 93),Z864,Z864⟩,⟨(R u104 Z1963 104),Z7019,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u120 Z2913 120),Z4462⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4828 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1222,Z5733,Z1222,Z1222⟩,⟨Z2236,(R Z7459 u116 116),Z2236,Z2236⟩,Z3384⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4984,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6760,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R Z7683 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨(R u7 Z716 7),Z5292,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z6859,Z1787,Z1787⟩,Z2620,(R Z4026 u76 76)⟩,⟨⟨(R Z966 u84 84),Z5593,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7217 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2957 121),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),Z5632,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),Z7287,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3069 u127 127)⟩,⟨⟨Z288,(R (R (R Z4867 u63 63) u76 76) u127 127),Z288,Z288⟩,⟨(R Z1365 u28 28),(R (R Z5782 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,Z7513,Z2256,Z2256⟩,Z3456⟩,⟨⟨(R Z540 u76 76),Z5015,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1658 u94 94),(R Z6791 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2477 u64 64),(R Z7753 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3776⟩,⟨⟨Z774,Z5468,Z774,Z774⟩,⟨Z1828,(R Z6922 u28 28),Z1828,Z1828⟩,(R u20 Z2670 20),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4708 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),Z5665,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u74 Z2166 74),(R Z7333 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z326 71),Z4924,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2279,(R Z7576 u116 116),Z2279,Z2279⟩,Z3589⟩,⟨⟨Z620,(R Z5222 u93 93),Z620,Z620⟩,⟨Z1715,Z6814,Z1715,Z1715⟩,⟨Z2507,Z7827,Z2507,Z2507⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R Z5509 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),(R Z6972 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 Z2790 62),Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z5710,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z7419,Z2212,Z2212⟩,Z3328⟩,⟨⟨(R u71 Z363 71),(R (R Z4965 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1516 62),Z6719,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),Z7605,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3647⟩,⟨⟨(R u74 Z683 74),Z5256,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1754,(R Z6842 u28 28),Z1754,Z1754⟩,Z2582,(R Z3976 u76 76)⟩,⟨⟨(R u90 Z899 90),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1990 7),Z7174,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2933 57),Z4478⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4837 u63 63) u76 76) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨Z2240,Z7470,Z2240,Z2240⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R (R Z4990 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z6767,Z1606,Z1606⟩,⟨Z2401,(R Z7710 u116 116),Z2401,Z2401⟩,Z3715⟩,⟨⟨(R u7 Z723 7),(R (R Z5302 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,Z6865,Z1793,Z1793⟩,Z2637,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z971 20),Z5599,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z2058 104),Z7224,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z5638,Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z7304,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z296,(R Z4874 u76 76),Z296,Z296⟩,⟨Z1374,Z5800,Z1374,Z1374⟩,⟨Z2260,(R (R Z7529 u28 28) u116 116),Z2260,Z2260⟩,Z3472⟩,⟨⟨Z551,(R Z5030 u109 109),Z551,Z551⟩,⟨(R u1 Z1672 1),(R Z6796 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R (R Z7766 u28 28) u116 116),Z2484,Z2484⟩,Z3783⟩,⟨⟨Z780,Z5476,Z780,Z780⟩,⟨Z1838,Z6926,Z1838,Z1838⟩,Z2680,Z4327⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4732 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5673,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2173,(R Z7359 u28 28),Z2173,Z2173⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z330 71),(R Z4929 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1458,(R (R Z5852 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2289,(R Z7588 u28 28),Z2289,Z2289⟩,Z3613⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5230 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,Z6820,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7849 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6983,Z1931,Z1931⟩,(R (R (R Z2849 u53 53) u56 56) u63 63),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4808 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5716 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,(R Z7442 u116 116),Z2221,Z2221⟩,Z3352⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4973 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1555,Z6748,Z1555,Z1555⟩,⟨(R u62 Z2362 62),(R Z7616 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3661⟩,⟨⟨(R u74 Z691 74),Z5263,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1759,Z6848,Z1759,Z1759⟩,Z2596,(R Z4002 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z7185,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2942 57),Z4496⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5754,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2244,Z7485,Z2244,Z2244⟩,Z3427⟩,⟨⟨(R u74 Z473 74),Z4995,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6772,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2427 u63 63),(R Z7733 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3733⟩,⟨⟨(R u71 Z739 71),(R Z5429 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1808,Z6871,Z1808,Z1808⟩,Z2656,Z4064⟩,⟨⟨(R u20 Z977 20),(R (R Z5607 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7248 u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3018,(R Z4592 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5653,Z1088,Z1088⟩,⟨(R Z2131 u109 109),Z7311,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u7 Z317 7),(R Z4884 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R (R Z5810 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2264,(R Z7544 u116 116),Z2264,Z2264⟩,Z3524⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z5040,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u65 Z1694 65),Z6803,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2488 104),(R Z7792 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3824⟩,⟨⟨Z798,(R (R (R Z5487 u63 63) u109 109) u127 127),Z798,Z798⟩,⟨(R u104 Z1851 104),Z6947,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u117 Z2761 117),Z4334⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4746 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z5693,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u122 122),(R Z7393 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z335 7),Z4935,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1470,(R (R Z5868 u63 63) u127 127),Z1470,Z1470⟩,⟨(R Z2293 u76 76),(R Z7593 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3619⟩,⟨⟨Z654,Z5240,Z654,Z654⟩,⟨Z1740,(R Z6829 u28 28),Z1740,Z1740⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1951 104),Z7001,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u120 (R u117 Z2855 117) 120),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4819 u76 76) u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u20 Z1193 20),(R Z5726 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2225,(R Z7447 u28 28),Z2225,Z2225⟩,Z3372⟩,⟨⟨Z387,Z4979,Z387,Z387⟩,⟨Z1584,Z6755,Z1584,Z1584⟩,⟨(R u62 Z2368 62),Z7634,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z6853,Z1763,Z1763⟩,(R (R Z2611 u118 118) u122 122),(R Z4014 u76 76)⟩,⟨⟨Z954,Z5588,Z954,Z954⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7200 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z2947 57),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4853 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2248,(R Z7491 u28 28),Z2248,Z2248⟩,Z3439⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5002,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1642,Z6780,Z1642,Z1642⟩,⟨(R Z2449 u109 109),(R (R Z7739 u28 28) u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),Z5437,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1816,(R Z6883 u116 116),Z1816,Z1816⟩,(R Z2660 u116 116),(R Z4092 u109 109)⟩,⟨⟨(R u20 Z986 20),Z5615,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z7255 u28 28) u116 116),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u57 Z3033 57),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4627 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5625 u109 109),Z1023,Z1023⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z7270 u116 116),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u121 Z3058 121)⟩,⟨⟨Z268,(R Z4862 u76 76),Z268,Z268⟩,⟨Z1358,Z5774,Z1358,Z1358⟩,⟨Z2253,Z7503,Z2253,Z2253⟩,Z3451⟩,⟨⟨Z519,Z5010,Z519,Z519⟩,⟨(R Z1654 u94 94),Z6785,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2454,(R Z7750 u28 28),Z2454,Z2454⟩,Z3763⟩,⟨⟨Z758,(R (R Z5463 u63 63) u127 127),Z758,Z758⟩,⟨Z1822,Z6919,Z1822,Z1822⟩,Z2665,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5661,Z1103,Z1103⟩,⟨(R Z2161 u10 10),Z7325,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5823 u109 109),Z1392,Z1392⟩,⟨Z2273,Z7569,Z2273,Z2273⟩,Z3572⟩,⟨⟨Z602,(R (R Z5056 u63 63) u127 127),Z602,Z602⟩,⟨(R u65 Z1703 65),Z6809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2498 104),Z7812,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3858⟩,⟨⟨Z808,(R (R Z5498 u63 63) u127 127),Z808,Z808⟩,⟨Z1871,Z6968,Z1871,Z1871⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4348⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4777 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1158 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,(R Z7409 u116 116),Z2200,Z2200⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z342 7),(R Z4958 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1509 62),Z6714,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2320,Z7599,Z2320,Z2320⟩,Z3642⟩,⟨⟨(R Z677 u10 10),Z5247,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1749,(R Z6839 u28 28),Z1749,Z1749⟩,Z2566,Z3881⟩,⟨⟨(R u20 Z877 20),(R Z5557 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z1965 104),Z7026,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4829 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 Z1223 120),Z5736,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2237,Z7461,Z2237,Z2237⟩,Z3385⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4985,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6761,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),(R Z7688 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨(R u7 Z719 7),Z5296,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z6860,Z1788,Z1788⟩,Z2623,(R Z4030 u76 76)⟩,⟨⟨(R Z967 u84 84),Z5596,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z7218,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2961 121),(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z5633,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R Z7288 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3071⟩,⟨⟨Z293,(R Z4869 u76 76),Z293,Z293⟩,⟨Z1369,(R (R Z5788 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2257,Z7518,Z2257,Z2257⟩,Z3458⟩,⟨⟨(R Z541 u76 76),Z5016,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,Z6793,Z1659,Z1659⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7757 u28 28) u116 116),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3778⟩,⟨⟨Z776,Z5471,Z776,Z776⟩,⟨Z1832,Z6923,Z1832,Z1832⟩,Z2674,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4729 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5666,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2167,(R Z7341 u116 116),Z2167,Z2167⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z327 71),Z4925,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,Z5838,Z1427,Z1427⟩,⟨Z2280,(R Z7578 u28 28),Z2280,Z2280⟩,Z3591⟩,⟨⟨Z623,(R Z5223 u93 93),Z623,Z623⟩,⟨Z1723,Z6815,Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z7828 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3862⟩,⟨⟨(R u1 Z827 1),(R Z5511 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1903 117),Z6973,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2792 62),(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z5711,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z7420,Z2213,Z2213⟩,Z3337⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4966 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 Z1520 62),Z6720,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2356 62),(R Z7610 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3649⟩,⟨⟨(R u74 Z685 74),(R (R Z5257 u63 63) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1755,(R Z6844 u28 28),Z1755,Z1755⟩,Z2584,(R Z3984 u76 76)⟩,⟨⟨(R u90 Z907 90),(R Z5566 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1992 7),Z7175,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2938 57),(R Z4484 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z4839 u76 76),Z194,Z194⟩,⟨(R u57 Z1248 57),(R (R Z5742 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,(R Z7472 u116 116),Z2241,Z2241⟩,Z3422⟩,⟨⟨(R u65 Z430 65),Z4991,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,Z6768,Z1614,Z1614⟩,⟨Z2402,Z7714,Z2402,Z2402⟩,Z3716⟩,⟨⟨(R u7 Z725 7),(R (R Z5306 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,Z6866,Z1794,Z1794⟩,Z2651,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z973 20),Z5601,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7228 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u62 (R u57 Z2966 57) 62),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4670 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5642 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z7307,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z297,(R (R (R Z4875 u63 63) u76 76) u127 127),Z297,Z297⟩,⟨Z1375,(R (R Z5801 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2261,Z7531,Z2261,Z2261⟩,Z3512⟩,⟨⟨Z553,(R (R (R Z5035 u63 63) u109 109) u127 127),Z553,Z553⟩,⟨(R u1 Z1675 1),Z6797,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2485 104),Z7769,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3789⟩,⟨⟨Z782,Z5479,Z782,Z782⟩,⟨(R Z1839 u40 40),Z6929,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u20 Z2681 20),Z4328⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4734 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5679 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u74 Z2175 74),(R (R Z7360 u28 28) u116 116),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4930,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1459,Z5855,Z1459,Z1459⟩,⟨(R Z2290 u76 76),(R Z7589 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3614⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5233 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1734,Z6822,Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z7851 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u40 40),(R Z6990 u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4811 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5718,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,(R Z7444 u28 28),Z2222,Z2222⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R Z4974 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1556,Z6750,Z1556,Z1556⟩,⟨(R u62 Z2364 62),Z7627,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3663⟩,⟨⟨(R u74 Z696 74),Z5266,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1760,Z6849,Z1760,Z1760⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4004 u76 76)⟩,⟨⟨Z917,(R (R (R Z5580 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7192 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z2943 57),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5759,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z7486 u116 116),Z2245,Z2245⟩,Z3430⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4996,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1637,Z6773,Z1637,Z1637⟩,⟨Z2432,(R Z7734 u28 28),Z2432,Z2432⟩,Z3735⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1813,Z6878,Z1813,Z1813⟩,Z2657,Z4074⟩,⟨⟨(R u20 Z980 20),Z5608,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2067 104),(R Z7250 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 Z3020 57),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R Z5655 u109 109),Z1090,Z1090⟩,⟨Z2136,(R Z7318 u116 116),Z2136,Z2136⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u71 Z318 71),(R Z4887 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R (R Z5816 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2266,Z7561,Z2266,Z2266⟩,Z3528⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z5041 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u65 Z1695 65),(R Z6804 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2489 104),(R Z7794 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3830⟩,⟨⟨Z800,Z5488,Z800,Z800⟩,⟨(R u104 Z1855 104),Z6950,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u117 Z2764 117),(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1143 7),Z5696,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z7398,Z2189,Z2189⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4936 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1471,Z6043,Z1471,Z1471⟩,⟨(R Z2294 u76 76),(R Z7594 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3620⟩,⟨⟨Z667,Z5241,Z667,Z667⟩,⟨Z1741,Z6830,Z1741,Z1741⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨(R u65 Z854 65),(R (R Z5543 u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1952 104),Z7003,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u120 Z2857 120),Z4434⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4824 u76 76) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1206 u56 56),(R Z5727 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2226,(R Z7449 u28 28),Z2226,Z2226⟩,Z3373⟩,⟨⟨(R u1 Z398 1),Z4981,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,Z6756,Z1585,Z1585⟩,⟨(R u126 Z2386 126),(R Z7641 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3672⟩,⟨⟨(R u7 Z710 7),(R (R Z5276 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1764,(R Z6854 u116 116),Z1764,Z1764⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z958,Z5589,Z958,Z958⟩,⟨(R u71 Z2016 71),Z7203,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2948 57),Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4857 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5768,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2249,Z7497,Z2249,Z2249⟩,Z3441⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5003,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1649,Z6781,Z1649,Z1649⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7741 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3758⟩,⟨⟨(R u71 Z748 71),(R (R Z5442 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1817,Z6901,Z1817,Z1817⟩,(R Z2661 u116 116),Z4100⟩,⟨⟨(R u20 Z989 20),(R (R Z5616 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z2071 104),Z7258,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z3034 57),(R (R Z4618 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4628 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1028,(R Z5626 u109 109),Z1028,Z1028⟩,⟨(R u104 Z2078 104),Z7274,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u121 Z3059 121)⟩,⟨⟨Z269,(R Z4863 u76 76),Z269,Z269⟩,⟨(R Z1363 u28 28),Z5777,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z7510 u116 116),Z2254,Z2254⟩,Z3452⟩,⟨⟨Z535,(R (R Z5011 u63 63) u127 127),Z535,Z535⟩,⟨(R Z1655 u94 94),Z6786,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2461,(R Z7751 u28 28),Z2461,Z2461⟩,Z3764⟩,⟨⟨Z770,Z5464,Z770,Z770⟩,⟨Z1826,Z6920,Z1826,Z1826⟩,Z2668,Z4232⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4706 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5662 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2162 u10 10),Z7326,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z324 71),Z4922,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1393,Z1393⟩,⟨Z2274,Z7572,Z2274,Z2274⟩,Z3574⟩,⟨⟨Z605,(R Z5208 u93 93),Z605,Z605⟩,⟨(R u65 Z1704 65),Z6810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2500 104),(R Z7813 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3859⟩,⟨⟨(R Z809 u76 76),(R (R Z5502 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1893,(R Z6969 u116 116),Z1893,Z1893⟩,(R (R u117 Z2771 117) u125 125),Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4778 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5708,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2206,Z7412,Z2206,Z2206⟩,Z3319⟩,⟨⟨(R u71 Z361 71),Z4960,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1510 62),Z6715,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,Z7602,Z2348,Z2348⟩,Z3644⟩,⟨⟨(R Z678 u10 10),Z5252,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1750,(R Z6840 u28 28),Z1750,Z1750⟩,Z2576,Z3955⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1968,(R Z7032 u116 116),Z1968,Z1968⟩,(R u120 (R u104 Z2924 104) 120),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4832 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z5737 u63 63) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2238,Z7464,Z2238,Z2238⟩,Z3386⟩,⟨⟨(R u65 Z424 65),Z4986,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1604 u127 127),(R Z6762 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2394 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨(R u7 Z720 7),(R (R Z5297 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z6861 u116 116),Z1790,Z1790⟩,Z2632,(R Z4032 u76 76)⟩,⟨⟨(R Z968 u84 84),(R (R Z5597 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z7220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u93 93),Z5636,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),(R Z7290 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3092 u64 64)⟩,⟨⟨Z294,(R Z4870 u76 76),Z294,Z294⟩,⟨Z1372,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1372,Z1372⟩,⟨Z2258,(R Z7520 u116 116),Z2258,Z2258⟩,Z3469⟩,⟨⟨(R Z543 u76 76),(R (R Z5020 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1663 1),Z6794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7763 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3780⟩,⟨⟨Z777,(R (R Z5472 u63 63) u127 127),Z777,Z777⟩,⟨Z1833,Z6924,Z1833,Z1833⟩,(R u20 Z2675 20),Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4730 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5670,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u74 Z2169 74),(R Z7354 u28 28),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z328 71),Z4926,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1433 90),(R (R Z5842 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2282,Z7584,Z2282,Z2282⟩,Z3596⟩,⟨⟨Z625,(R Z5225 u93 93),Z625,Z625⟩,⟨Z1724,(R Z6816 u116 116),Z1724,Z1724⟩,⟨(R u57 Z2515 57),(R Z7830 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3863⟩,⟨⟨(R u65 Z840 65),(R Z5515 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),Z6979,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2825,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4804 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5712,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,(R Z7421 u116 116),Z2217,Z2217⟩,Z3339⟩,⟨⟨(R u71 Z365 71),(R Z4967 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1553,Z6725,Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z7614,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3651⟩,⟨⟨Z687,(R Z5260 u109 109),Z687,Z687⟩,⟨Z1757,(R Z6845 u28 28),Z1757,Z1757⟩,Z2585,(R Z3992 u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1995 7),(R Z7178 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2939 57),Z4486⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4840 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5746 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,Z7483,Z2242,Z2242⟩,Z3424⟩,⟨⟨(R u65 Z431 65),Z4992,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6769 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2403,(R Z7716 u116 116),Z2403,Z2403⟩,Z3725⟩,⟨⟨(R u71 Z733 71),(R (R Z5312 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1799,(R Z6867 u116 116),Z1799,Z1799⟩,Z2652,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z974 20),Z5602,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z2061 104),Z7235,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4671 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z5646 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z7308,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3107⟩,⟨⟨Z298,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z298,Z298⟩,⟨Z1376,Z5802,Z1376,Z1376⟩,⟨Z2262,Z7535,Z2262,Z2262⟩,Z3515⟩,⟨⟨Z555,Z5036,Z555,Z555⟩,⟨(R u65 Z1689 65),Z6800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2486,(R Z7774 u116 116),Z2486,Z2486⟩,Z3818⟩,⟨⟨Z787,(R (R Z5480 u63 63) u127 127),Z787,Z787⟩,⟨(R u104 Z1845 104),Z6931,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u20 Z2682 20),Z4330⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4742 u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1132 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u74 Z2177 74),Z7364,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z332 71),Z4931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R (R Z5856 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2291 u76 76),(R Z7590 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3615⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1735,Z6823,Z1735,Z1735⟩,⟨(R u121 Z2542 121),(R Z7852 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3873⟩,⟨⟨(R u65 Z849 65),(R Z5532 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,(R Z6995 u28 28),Z1949,Z1949⟩,(R u120 (R u117 Z2852 117) 120),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5724 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,(R Z7445 u28 28),Z2223,Z2223⟩,Z3355⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4977 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1564,Z6752,Z1564,Z1564⟩,⟨(R u62 Z2365 62),(R Z7628 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3666⟩,⟨⟨(R Z702 u94 94),(R (R Z5267 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1761,Z6850,Z1761,Z1761⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4008 u76 76)⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7193,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u57 Z2945 57),(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5760 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z7489,Z2246,Z2246⟩,Z3434⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5000,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1638,Z6776,Z1638,Z1638⟩,⟨Z2434,(R Z7737 u28 28),Z2434,Z2434⟩,Z3737⟩,⟨⟨(R u71 Z742 71),Z5431,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z6879 u116 116),Z1814,Z1814⟩,Z2658,Z4086⟩,⟨⟨(R u20 Z982 20),Z5610,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z7253 u28 28),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u57 Z3021 57),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4691 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5656,Z1098,Z1098⟩,⟨Z2157,Z7320,Z2157,Z2157⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,(R Z5817 u109 109),Z1389,Z1389⟩,⟨Z2269,(R Z7562 u116 116),Z2269,Z2269⟩,Z3531⟩,⟨⟨(R Z571 u28 28),Z5042,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1698 65),Z6806,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2491 104),Z7799,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3833⟩,⟨⟨(R Z805 u76 76),Z5489,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1857 104),(R Z6957 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4771 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z7399,Z2194,Z2194⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z337 7),(R Z4952 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1472,Z6051,Z1472,Z1472⟩,⟨Z2310,(R (R Z7595 u28 28) u116 116),Z2310,Z2310⟩,Z3632⟩,⟨⟨(R Z673 u10 10),Z5242,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1743,Z6831,Z1743,Z1743⟩,(R u121 (R u117 Z2550 117) 121),Z3877⟩,⟨⟨(R u65 Z856 65),(R Z5544 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1954 104),(R Z7007 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u120 Z2858 120),(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1210,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1210,Z1210⟩,⟨Z2230,(R Z7450 u28 28),Z2230,Z2230⟩,Z3375⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4982,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1600 u93 93),Z6757,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2388 126),(R (R Z7650 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3679⟩,⟨⟨(R u7 Z713 7),(R (R Z5284 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,Z2613,(R Z4022 u76 76)⟩,⟨⟨Z961,Z5591,Z961,Z961⟩,⟨(R u71 Z2018 71),Z7211,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121),Z4532⟩⟩,⟨⟨⟨Z247,(R (R (R Z4858 u63 63) u76 76) u127 127),Z247,Z247⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5769,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2250,Z7498,Z2250,Z2250⟩,Z3443⟩,⟨⟨Z493,(R Z5004 u109 109),Z493,Z493⟩,⟨Z1650,Z6782,Z1650,Z1650⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7742 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3759⟩,⟨⟨(R u71 Z749 71),(R (R Z5453 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6903,Z1818,Z1818⟩,(R Z2662 u116 116),Z4114⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5618,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z7262,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u121 Z3046 121),(R (R Z4619 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23205 ok23205)
