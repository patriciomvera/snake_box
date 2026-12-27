import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s34912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 837755299711893532) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 1117010363386036310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 7231979452087373643814) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9740205143287027277830) (lf 85770966892568) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 12483166266) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939107644646129676) (lf 6494001586253917896712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913489) (lf 7674728344649111994430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187981) (lf 1035927978913873974) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 8412679162496524402732) (lf 105015642841255) (lf 105015642841255)) (node (lf 1605780) (lf 6272586616372495335436) (lf 1605780) (lf 1605780)) (lf 17248821441)) (node (node (lf 1286173) (lf 16643981336) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 1008908578629353530) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 17248821457) (lf 7674593214670058078230) (lf 17248821457) (lf 17248821457)) (lf 3309863))) (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 9150503880653881835548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 136347495825514) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093924) (lf 7453340383171314171946) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 837755296490422283) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 13422641224) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 855785093397463048) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8191264204709729747014) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1008916274136809483) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 7379535399074901999670) (lf 136352328261814) (lf 136352328261814)) (node (lf 14430036119) (lf 1071957875780075532) (lf 14430036119) (lf 14430036119)) (lf 3383707)) (node (node (lf 4228112407) (lf 112157702848536) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 9150593972437638709312) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280612) (lf 8191210135125922136086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 85769424027676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027399367) (lf 7231754255613330292744) (lf 14027399367) (lf 14027399367)) (node (lf 7315742797) (lf 7674728336952530599984) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 13691347020) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 8560172030501967134728) (lf 14966972619) (lf 14966972619)) (lf 16712130791)) (node (node (lf 30238650343447) (lf 123152416636939) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454634) (lf 963870383332311094) (lf 104466155454634) (lf 104466155454634)) (node (lf 1818826) (lf 7305649324896429572116) (lf 1818826) (lf 1818826)) (lf 3260687)) (node (node (lf 12953297041) (lf 102265050841116) (lf 12953297041) (lf 12953297041)) (node (lf 15235375299) (lf 1026930673317609544) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 8560054946807259938842) (lf 61029942616135) (lf 61029942616135)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 109963377180726) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 6051207670890045292552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 936856486981271620) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695883) (lf 819749693805658123) (lf 1695883) (lf 1695883)) (node (lf 101167016476820) (lf 837764095804915756) (lf 101167016476820) (lf 101167016476820)) (node (lf 101553901283135817486237712) (lf 6272559594774731063308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249018041)) (node (node (lf 13745439023113) (lf 864776894657298456) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 864793390553235514) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 7453376399873705295892) (lf 15101321375) (lf 15101321375)) (lf 3195163)) (node (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 13758963909) (lf 1026932872340865100) (lf 13758963909) (lf 13758963909)) (node (lf 128108608413863) (lf 7305793448880598712356) (lf 128108608413863) (lf 128108608413863)) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 7896071240443822080028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 1035951066711900256) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 8781532975879558823974) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 109960357789828) (lf 100064618266648) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 117660629778496) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 7674593206973476683784) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 8781541996272953114686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879456905) (lf 918836583665713163) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 8412724198492798189612) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 7010510422517748121612) (lf 65427317907527) (lf 65427317907527)) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 918834384642424856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 860289795624386718) (lf 1035930175990972474) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806339) (lf 828759098526138390) (lf 6778806339) (lf 6778806339)) (lf 3244331))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 963856089681149980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 936830094205911060) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080077512) (lf 8781559999676346351658) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017446539126980612) (lf 85770967580700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 123158993305676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449747535) (lf 999900281473581064) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 8560289158177139441734) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 963882479503720524) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 7896071254737473241142) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108007568553853078) (lf 7305793435686459179020) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260681)) (node (node (lf 1302679) (lf 117654858416152) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 1035933474525855808) (lf 1597507) (lf 1597507)) (node (lf 130307497681061) (lf 8781532967083465801750) (lf 130307497681061) (lf 130307497681061)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 102266124582956) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 8559919828922833928200) (lf 13490512009) (lf 13490512009)) (node (lf 7584194605) (lf 8191291214212866113584) (lf 7584194605) (lf 7584194605))) (node (node (lf 385031) (lf 15301640199) (lf 385031) (lf 385031)) (node (lf 1466515) (lf 126459138850916) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 8560181037701221892104) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 1117015861950873696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 9150593966940080570422) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 7674593213570546450452) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 123155906789520) (lf 117658213859356) (lf 123155906789520) (lf 123155906789520)) (node (lf 55530505183301) (lf 1035937872975020104) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 855785094605422618) (lf 61029808136231) (lf 61029808136231)) (lf 3178821))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 125356540198966) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 7231799291609604079624) (lf 13758980291) (lf 13758980291)) (node (lf 7449960551) (lf 936857586492899398) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 963864887317676076) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858317001) (lf 7231790286609372577804) (lf 114912858317001) (lf 114912858317001)) (lf 892989)) (node (node (lf 85231410240267290920763402) (lf 11543085080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 8412616119798322495546) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348688) (lf 7674755343157132083220) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326235)) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1035940071998275660) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 8781695104366632828964) (lf 135805726941383) (lf 135805726941383)) (lf 3293515)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 864776897878818844) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 1035953266137808996) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 8560226090190170095654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106507) (lf 117656804573208) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 12885770304) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 7305676339897124077576) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 8191246189211708604484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 918839882200645643) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1026915280557473836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 7453250294686092181516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260675)) (node (node (lf 10537361549) (lf 105560230330392) (lf 10537361549) (lf 10537361549)) (node (lf 175926223028272) (lf 8486403099391829803072) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 8560081966206000955414) (lf 15369789635) (lf 15369789635)) (lf 3391789))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1008892085552283676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 114361558278224) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475786) (lf 891813893100847152) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112710479093893) (lf 12214951990) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 13691125836) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 7305766411889671651336) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 8560226109981379395658) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243006692703223812) (lf 112159246647372) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11584834534455804051482) (lf 8412616117599299239990) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711950551) (lf 8560181039900245147660) (lf 16711950551) (lf 16711950551)) (lf 3195149)) (node (node (lf 12819095707) (lf 125351439925272) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 9150503904843137646664) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 8560181045397803286550) (lf 128108474179749) (lf 128108474179749)) (lf 3277117))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 828743704423596040) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 882809992917844030) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 868363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 15435907174) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 8560226073697495678984) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988264583272)) (node (node (lf 84023517546408279781031942) (lf 9060614250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 1035927977370370102) (lf 4362575917) (lf 4362575917)) (node (lf 53332690001999) (lf 855785094202769428) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 123158188490896) (lf 10469851164) (lf 123158188490896) (lf 123158188490896)) (node (lf 11953940559313576148996) (lf 1117002666804641864) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777123) (lf 7674701303260138422298) (lf 131407277777123) (lf 131407277777123)) (lf 3162439))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 136351656640566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921925) (lf 8781325793804024987656) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 936859785516154954) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 94565516541963) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 9150449846254446313516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8265082710607389065360) (lf 8191020978444014092300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2097388)) (node (node (lf 10671595675) (lf 13422362648) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405495) (lf 9150485882748046737466) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556802128) (lf 7305604289999667413014) (lf 193520556802128) (lf 193520556802128)) (lf 3490077)) (node (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 8412724221582542372950) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266394310) (lf 855785095410728998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 900805694897848348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 1117018059967430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 891813892698193962) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 9060614168) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 7453277314084833198088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 8781587035567761784900) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 94565517049900) (lf 12953526455) (lf 12953526455)) (node (lf 14967038151) (lf 909828289194442764) (lf 14967038151) (lf 14967038151)) (lf 3449251)) (node (node (lf 1302559) (lf 109958679560216) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 963875880487796800) (lf 141300197744825) (lf 141300197744825)) (node (lf 1035953273856082082) (lf 999900282413105174) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244337))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 1026906484061798428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101532530700077006856) (lf 6124949611188743929864) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13355938164155175485482) (lf 7305766433879904206896) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 14362165334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 7305793433487435923464) (lf 14027448519) (lf 14027448519)) (lf 974935)) (node (node (lf 10537312389) (lf 117656804786262) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 9150503894947532996662) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040009) (lf 8781650055176219508748) (lf 2040009) (lf 2040009)) (lf 3326221)) (node (node (lf 14966841503) (lf 126451354222616) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1008916274808094792) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 828753601236353050) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 11543642156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012041) (lf 7674512142180183867400) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1044939579503476798) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 917515) (lf 1433745) (lf 1433745)) (node (lf 12013838485) (lf 16643981418) (lf 12013838485) (lf 12013838485)) (node (lf 53331750363153) (lf 5534689831825006821388) (lf 53331750363153) (lf 53331750363153)) (lf 16712130793)) (node (node (lf 963857191810515078) (lf 10469212184) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 7527136375461634375738) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 7305766418486741418004) (lf 6510338079) (lf 6510338079)) (lf 3326231)) (node (node (lf 2886000675) (lf 6862963500321660567580) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8412724216084984234060) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 7674755346455666966554) (lf 131407277777095) (lf 131407277777095)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 1105931) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 828752500516749320) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407076245678) (lf 1071971072872398928) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 864791193341919286) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 8412634126500250615852) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229187940496) (lf 7305586270103599759372) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 210014640652350)) (node (node (lf 102815008776339) (lf 15301640216) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691372703) (lf 963872581952913466) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321425) (lf 7674584207470803320854) (lf 15101321425) (lf 15101321425)) (lf 3162407)) (node (node (lf 1315106069256880132) (lf 7379535384781250838556) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 56630687899719) (lf 9150611998930776129622) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 936849888703545382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 837755300114546716) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 1026943867457142880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 7305793449980110340134) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 79174032212100) (lf 1105944) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 828753600028393480) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 8781532989073698357310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456909) (lf 100064618741814) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 963864885371519020) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 828747003226963980) (lf 1761367) (lf 1761367)) (lf 141303889002688)) (node (node (lf 15944730714125) (lf 819749693805658136) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327646) (lf 9150593969139103825978) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 8191102048734865047574) (lf 1859683) (lf 1859683)) (lf 3326247))) (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 8412679153700431380508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 666607519493423112) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 7305793452179133595690) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 13422690376) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 882806691161735176) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 8191291226307494019142) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1035937874518523976) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 7896044233139708969014) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 7305766414088694906892) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 6375596055) (lf 1117004865827602456) (lf 6375596055) (lf 6375596055)) (node (lf 17248559289) (lf 8486529200181396406336) (lf 17248559289) (lf 17248559289)) (node (lf 107598678076773038304034852) (lf 7305793441184017317910) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1116978477548781596) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7305541231908302716936) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 8560172052492199690288) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 14362402902) (lf 647185) (lf 647185)) (node (lf 1499315) (lf 15033253984) (lf 1499315) (lf 1499315)) (node (lf 16040714443) (lf 8781532959386884407304) (lf 16040714443) (lf 16040714443)) (lf 16712130775)) (node (node (lf 47830836387863) (lf 123154631311456) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466155454618) (lf 9150548930943806783542) (lf 104466155454618) (lf 104466155454618)) (node (lf 1818778) (lf 7674584206371291693076) (lf 1818778) (lf 1818778)) (lf 3293455)) (node (node (lf 15100780689) (lf 105563585773596) (lf 15100780689) (lf 15100780689)) (node (lf 1017924579749298371) (lf 1026930673720262728) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 61029942616103) (lf 8781415875692177211418) (lf 61029942616103) (lf 61029942616103)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 112162400469046) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328513094859710474) (lf 6124994647185017716744) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129856897071) (lf 999906881764573252) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302663) (lf 837764092583575559) (lf 1302663) (lf 1302663)) (node (lf 11946721428) (lf 9150422824656682041388) (lf 11946721428) (lf 11946721428)) (node (lf 101553901350691461298487312) (lf 6493920523659648335884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712016057)) (node (node (lf 153933305790484) (lf 85769020735512) (lf 153933305790484) (lf 153933305790484)) (node (lf 4362592287) (lf 9150449853951027707962) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926440472734) (lf 7674737328758622568468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244315)) (node (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1026932872743518284) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 7674728330355460833316) (lf 131407143526599) (lf 131407143526599)) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 8412580074508629049372) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 123152819372128) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 7674737338654227218470) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 109960827576454) (lf 102263641554968) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 8560036922513145774088) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 8560226103384309628990) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940553) (lf 918836587893719098) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 1008900881645305900) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 7231871351402665394188) (lf 52232641372183) (lf 52232641372183)) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 864793387331960856) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 102262098444346) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 7231916392896497319958) (lf 7181492323) (lf 7181492323)) (lf 3260715))) (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 101165137043478) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 8560226092389193351210) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293082253) (lf 85769423388683) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 125358016593996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5302214727) (lf 1044936277747367944) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 8781650087062056714310) (lf 958565) (lf 958565))) (node (node (lf 801725406134829203) (lf 1008918473160097803) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843415) (lf 7674728317161321299980) (lf 1843415) (lf 1843415)) (lf 3293449)) (node (node (lf 1564831) (lf 117655261069336) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 105560633327680) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7453376400973216923670) (lf 125909316706469) (lf 125909316706469)) (lf 3473723))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 105564659515436) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399365) (lf 5534689829625983565832) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 8560226095687728234544) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 15301689444) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 7674755336560062316552) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 125351439925259) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575931) (lf 1026920777712959542) (lf 4362575931) (lf 4362575931)) (node (lf 6510321693) (lf 7305703368091958116372) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 123158188507292) (lf 123155772080156) (lf 123158188507292) (lf 123158188507292)) (node (lf 55530505150469) (lf 9150620998433449492552) (lf 55530505150469) (lf 55530505150469)) (node (lf 65427854647335) (lf 909828290133966874) (lf 65427854647335) (lf 65427854647335)) (lf 3195205))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 126456051843126) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 7305586267904576503816) (lf 13893198019) (lf 13893198019)) (node (lf 61030076833871) (lf 999907981276201030) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 7305577262904345001996) (lf 123709085556937) (lf 123709085556937)) (lf 761917)) (node (node (lf 10404098780955983101962) (lf 12214255640) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228341791) (lf 8486403096093294919738) (lf 4228341791) (lf 4228341791)) (node (lf 193520556818524) (lf 8191291198819703324692) (lf 193520556818524) (lf 193520556818524)) (lf 3375389)) (node (node (lf 15235080355) (lf 6863008536317934354460) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 112157703094348) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941351) (lf 828755801064947750) (lf 135805726941351) (lf 135805726941351)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 9150449837458353291292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 9150621013826612281444) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 8560289140584953397286) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 221195) (lf 123154362794008) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 12885819456) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323533) (lf 8560054936911655288840) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 8560181070686570725444) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 963875882433953856) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 7674638245168773726220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3285391)) (node (node (lf 86322065875085) (lf 918844280247222296) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223011888) (lf 918839884214009920) (lf 175926223011888) (lf 175926223011888)) (node (lf 15369789603) (lf 855785094336987158) (lf 15369789603) (lf 15369789603)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1008892085954936860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 122058139672670) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164705535475754) (lf 936849889374634032) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112711552835717) (lf 12483354682) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 136353133035596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 7674701293364533772296) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 8560289163674697580624) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 112157702848523) (lf 10537312403) (lf 10537312403)) (node (lf 11584834534455803985946) (lf 900819988146356278) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711868617) (lf 8781541968785162420236) (lf 16711868617) (lf 16711868617)) (lf 3244301)) (node (node (lf 14966579355) (lf 125351842578456) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 963880278534307912) (lf 5570617411) (lf 5570617411)) (node (lf 130307497435301) (lf 8560226081394077073430) (lf 130307497435301) (lf 130307497435301)) (lf 3309885))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 125355869110316) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595131529) (lf 7010429355525432049672) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 891817192172601406) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 1138794) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 15435956326) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 8781587002582412951560) (lf 62127843418185) (lf 62127843418185)) (lf 1693419988264583272)) (node (node (lf 100615985488019) (lf 7517061131) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 100063075188790) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 891813891221798932) (lf 6510338135) (lf 6510338135)) (lf 3227927)) (node (node (lf 1335331) (lf 10469900316) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 8412679180088710447180) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608643271) (lf 8191210137324945391642) (lf 128108608643271) (lf 128108608643271)) (lf 3211591))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 105565599039546) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921869) (lf 7305604282303086018568) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 1044946176573243466) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 94567329038380) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 900814490588217388) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 8559955859918876213260) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986864191)) (node (node (lf 102814874558611) (lf 13690830872) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 918836585679126586) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321425) (lf 8191048005539336503318) (lf 15101321425) (lf 15101321425)) (lf 3522845)) (node (node (lf 1351717) (lf 819740901202378780) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1008923971389489238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 882806693175001126) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 127005338427555) (lf 8412634117704157593628) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 126451354255462) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659657) (lf 936849888971980842) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 136348502523928) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697804) (lf 7674638242969750470664) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 8560289157077627813956) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 105560632983563) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 936849886958714892) (lf 16577716439) (lf 16577716439)) (lf 3482023)) (node (node (lf 2080595991) (lf 963882476215304216) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 963875880890449984) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 1044936278686892054) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1026906484464451612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455614661) (lf 6493884492663606050824) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 7453340386469849055280) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 12886040640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 14362214486) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966989007) (lf 7453367386077380771848) (lf 14966989007) (lf 14966989007)) (lf 974903)) (node (node (lf 1286293) (lf 117655261069323) (lf 1286293) (lf 1286293)) (node (lf 105015911276699) (lf 8412679167994082541622) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950537) (lf 7305586274501646270484) (lf 16711950537) (lf 16711950537)) (lf 3162383)) (node (node (lf 12953313437) (lf 7517061144) (lf 12953313437) (lf 12953313437)) (node (lf 15235326147) (lf 1008916275210747976) (lf 15235326147) (lf 15235326147)) (node (lf 1062975421309026468) (lf 6494019610548032061466) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 8191020976244990836744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856929895) (lf 1071961177267748926) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1138800) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 16643981424) (lf 12416491669) (lf 12416491669)) (node (lf 62127843385361) (lf 5682263784414951669772) (lf 62127843385361) (lf 62127843385361)) (lf 16712130745)) (node (node (lf 963870385950048390) (lf 774704900767711256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244535) (lf 7896071256936496496698) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376054863) (lf 7305793440084505690132) (lf 6376054863) (lf 6376054863)) (lf 3424537)) (node (node (lf 3422871587) (lf 7084324429206577840156) (lf 3422871587) (lf 3422871587)) (node (lf 13758931139) (lf 1008918473831350348) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 8560226083593100328986) (lf 131407277777063) (lf 131407277777063)) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266635) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 7231862342004387381256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040706222) (lf 1071978769453793374) (lf 16040706222) (lf 16040706222))) (node (node (lf 5435957257) (lf 900819990092513334) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 918828889097732140) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151171) (lf 7674521151578461880332) (lf 5839151171) (lf 5839151171)) (lf 210014640521278)) (node (node (lf 12550660251) (lf 15435874328) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 963872582355566650) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821457) (lf 828753600967917590) (lf 17248821457) (lf 17248821457)) (lf 3211559)) (node (node (lf 11611185315) (lf 7527109337371195686940) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 1035945569556414550) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 999900283486847014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 9150422815860589019164) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1026943867859796064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 7674728331454972461094) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 1138712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 7231871349203642138632) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856716849) (lf 7674737351848366751806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 100063074762763) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 963864885774172204) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 7453178237092054122508) (lf 52232641470535) (lf 52232641470535)) (lf 3162371)) (node (node (lf 51129237069845) (lf 94565113888792) (lf 51129237069845) (lf 51129237069845)) (node (lf 864796144299262110) (lf 1026922977138868282) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 8560036930209727168534) (lf 6913040483) (lf 6913040483)) (lf 3162411))) (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 8486466129995403804700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 891787500862357512) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 8560172049193664806954) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 918820090991050763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 136352864600136) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 891813890416492552) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 8560226107782356140102) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 109958276907019) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399019) (lf 9150422830154240180278) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609976533143) (lf 7453340366678639755276) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 6375858207) (lf 1026938369496236056) (lf 6375858207) (lf 6375858207)) (node (lf 17248559281) (lf 1026926275271098432) (lf 17248559281) (lf 17248559281)) (node (lf 130307766132963) (lf 7674728322658879438870) (lf 130307766132963) (lf 130307766132963)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1116978477548830748) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 7453115184498247565320) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194661) (lf 7674737344151785357360) (lf 7584194661) (lf 7584194661))) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 1532083) (lf 15033303136) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 7674737322161552801800) (lf 14966972615) (lf 14966972615)) (lf 16712130743)) (node (node (lf 47832447000599) (lf 123154362925152) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155389082) (lf 8412724203990356328502) (lf 104466155389082) (lf 104466155389082)) (node (lf 1654938) (lf 828753600833699860) (lf 1654938) (lf 1654938)) (lf 3326223)) (node (node (lf 15101075613) (lf 109961632350236) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 828759098794573850) (lf 57731273252903) (lf 57731273252903)) (lf 3522881))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 117659958689846) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094792527882) (lf 6493929528659879837704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 1044942878038360132) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433735) (lf 837764092583575563) (lf 1433735) (lf 1433735)) (node (lf 12349374612) (lf 7527136367765052981292) (lf 12349374612) (lf 12349374612)) (node (lf 101553901350691461298454544) (lf 828743704692031500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153058410315186360)) (node (node (lf 153933305774088) (lf 85769423388696) (lf 153933305774088) (lf 153933305774088)) (node (lf 34638576148527) (lf 7896107285733515526202) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 8191246162823429537812) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 15235063971) (lf 774704904928591900) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 9150611993433217990732) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526567) (lf 7674737337554715590692) (lf 131407143526567) (lf 131407143526567)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 8486367050803601473564) (lf 56628540137507) (lf 56628540137507)) (node (lf 118211393151171) (lf 1117015860944126048) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 8191246172719034187814) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 109960827576452) (lf 109960223064088) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 125357211287616) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 6494019600652427411464) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577312605488510992464) (lf 8781695118660283990078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1450129) (lf 102261695397899) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 8191102043237306908684) (lf 65427317907479) (lf 65427317907479)) (lf 3227907)) (node (node (lf 10478164998020038557708) (lf 900822184887795736) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702576) (lf 1116994970223198266) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181459523) (lf 7305703369191469744150) (lf 7181459523) (lf 7181459523)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 8412724189696705167388) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874309) (lf 101166881873968) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 8781695107665167712298) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 12214919222) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333678096) (lf 126457528238156) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 1071957875511640072) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 8781695123058330501190) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 112157300195339) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 864791191127326774) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761481) (lf 7674737324360576057356) (lf 1761481) (lf 1761481)) (lf 3326217)) (node (node (lf 1826975) (lf 123152416636952) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 1116998268758130752) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132933) (lf 7674737329858134196246) (lf 130307766132933) (lf 130307766132933)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 109962706092076) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 6124985639985762959368) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 8560289146082511536176) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 15301738596) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412361) (lf 8560199052099731406856) (lf 53331750412361) (lf 53331750412361)) (lf 1117028512710705334)) (node (node (lf 84023517546404981246148614) (lf 125353386180708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124077) (lf 1026920778115612726) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 7674638249566820237332) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 1008911880251736208) (lf 125354795368476) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11953832472922519257092) (lf 109958679838792) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 936849887898239002) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 12214681654) (lf 130303739076749) (lf 130303739076749)) (node (lf 927853687049044106) (lf 7674521149379438624776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 1044943977549987910) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695919) (lf 94565113888779) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 8486367059599694495788) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912724066449) (lf 7453151215494289850380) (lf 114912724066449) (lf 114912724066449)) (lf 1711431637323710524)) (node (node (lf 10404224882845061103626) (lf 12482723864) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228309023) (lf 900822187169611834) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 8560226080294565445652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 12013887651) (lf 7084369465202851627036) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 1117004865827848268) (lf 13758931077) (lf 13758931077)) (node (lf 131407143297191) (lf 828759099599880230) (lf 131407143297191) (lf 131407143297191)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 8412616103305648078876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7896134315035445444742) (lf 125351842627684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040712) (lf 8781650069469870669862) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 352267) (lf 125353386082328) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 7231916385199915925512) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 8191291225207982391364) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1035922479409578028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 855785093665898508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3318163)) (node (node (lf 10537312397) (lf 1008916274136809496) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 918839884616663104) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3178801))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 9150593952646429409308) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532530700077023300) (lf 5460866824533992112136) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13355938164705535279146) (lf 1044936280431722544) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552966797) (lf 12482723851) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 125358687682646) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449862223) (lf 8560145008904202862600) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 8781695128555888640080) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 1035945571099918422) (lf 1220755) (lf 1220755)) (node (lf 11584825526706189451290) (lf 900819988549009462) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843401) (lf 8781559983183671934988) (lf 1843401) (lf 1843401)) (lf 3260685)) (node (node (lf 12819095703) (lf 1117018059967332376) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 963880278936961096) (lf 6644359235) (lf 6644359235)) (node (lf 1062977070778040516) (lf 8560289131788860375062) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 126455380754476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 7231790284410349322248) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 936853188446388286) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 917511) (lf 1187975) (lf 1187975)) (node (lf 12416606373) (lf 136354877866086) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192781) (lf 8560289124092278980616) (lf 62128917192781) (lf 62128917192781)) (lf 206716307161204)) (node (node (lf 118209782145171) (lf 9329049706) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 1116992771199942710) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001951) (lf 936849887495585812) (lf 53332690001951) (lf 53332690001951)) (lf 3277079)) (node (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 963882477557563468) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643239) (lf 7305793443383040573466) (lf 128108608643239) (lf 128108608643239)) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062944631225090188) (lf 109963645616186) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 8559982879317617229832) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 999913478834339920) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473613) (lf 837769590141796363) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 900814490990870572) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322190992) (lf 8781316788803793485836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7449862207)) (node (node (lf 10537361555) (lf 14362001432) (lf 10537361555) (lf 10537361555)) (node (lf 106115691405471) (lf 918836586081779770) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821471) (lf 828752501456273430) (lf 17248821471) (lf 17248821471)) (lf 3195173)) (node (node (lf 1315075282931302404) (lf 9150404801462079504412) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 891813892429758502) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 918820093004709916) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 1117019159479009382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 1044936280029069354) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1400971) (lf 10470088732) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 8191147077034557440008) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 8781695121958818873412) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 918844280247222283) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 1116987273641852972) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038103) (lf 999900281742016524) (lf 14967038103) (lf 14967038103)) (lf 3514795)) (node (node (lf 4228112411) (lf 1008918473160097816) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 8486511185782886891584) (lf 17248559295) (lf 17248559295)) (node (lf 57731139018789) (lf 1071957876451164182) (lf 57731139018789) (lf 57731139018789)) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 9150611967044938924060) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490512069) (lf 828739306377019400) (lf 13490512069) (lf 13490512069)) (node (lf 7584194667) (lf 8560145030894435418160) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046286980976582794) (lf 13422878792) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 136353804124246) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040730831) (lf 7674728314962298044424) (lf 16040730831) (lf 16040730831)) (lf 7986798679)) (node (node (lf 1220741) (lf 1117010364392734806) (lf 1220741) (lf 1220741)) (node (lf 105015911211163) (lf 8486466144289054965814) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354475983048) (lf 7674521155976508391444) (lf 136354475983048) (lf 136354475983048)) (lf 3211535)) (node (node (lf 15100797085) (lf 94568469331996) (lf 15100797085) (lf 15100797085)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070777794724) (lf 7010528444612839030810) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 8559955857719852957704) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 891820490707484740) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302667) (lf 16644104312) (lf 1302667) (lf 1302667)) (node (lf 12349489316) (lf 9150404810258172526636) (lf 12349489316) (lf 12349489316)) (node (lf 62128917192721) (lf 6051198665889813790732) (lf 62128917192721) (lf 62128917192721)) (lf 17249018089)) (node (node (lf 963870386419851398) (lf 819740897712504856) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244511) (lf 8412580091001303466042) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393488019486) (lf 7674728321559367811092) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490073)) (node (node (lf 6644097059) (lf 7527046286976412385308) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 1008918474234003532) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 8781587012478017601562) (lf 135805324288199) (lf 135805324288199)) (lf 3457353))) (node (node (node (lf 9740205138888510980100) (lf 117656804573195) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (node (lf 100344827885064449117683724) (lf 8560027915313891016712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407076245678) (lf 1071984267011932264) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 918828889500385324) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151123) (lf 8191029985643268849676) (lf 5839151123) (lf 5839151123)) (lf 17249018081)) (node (node (lf 12550627475) (lf 868376) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 9150548933142830039098) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843409) (lf 7231871356900223533078) (lf 1843409) (lf 1843409)) (lf 3227943)) (node (node (lf 125905692565667) (lf 7896044218846057807900) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 117655261233238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1044936279760633894) (lf 1908841) (lf 1908841)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 7527136358968959959068) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 9150612004428334268512) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243913) (lf 8560172046994641551398) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 900799099506311300) (lf 94567060045848) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 112163071557696) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 7305658325498614562824) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722695761) (lf 8560181067388035842110) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187977) (lf 864793387331960843) (lf 1187977) (lf 1187977)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 828753600296828940) (lf 52232641470487) (lf 52232641470487)) (lf 3187075)) (node (node (lf 10478020865789331144716) (lf 94565516541976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864796144030826654) (lf 9150611983537613340730) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 828755799991205910) (lf 7181475939) (lf 7181475939)) (lf 3195179))) (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 963856089278496796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 666609718516678668) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 7674737340853250474026) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000833945388945089052676) (lf 85769020735499) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 117661435084876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 936849886690279432) (lf 6376005711) (lf 6376005711)) (node (lf 16510632114) (lf 8781587036667273412678) (lf 16510632114) (lf 16510632114))) (node (node (lf 12013723795) (lf 109960491778120) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 7527136373262611120182) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068439) (lf 8781505939988143390732) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 1302683) (lf 1035945568885194776) (lf 1302683) (lf 1302683)) (node (lf 1153027620231119024) (lf 1026926275673751616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108474425509) (lf 8560172038198548529174) (lf 128108474425509) (lf 128108474425509)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 100067101294636) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012103) (lf 7674476113383164837896) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 8560181059691454447664) (lf 7584194637) (lf 7584194637))) (node (node (lf 385035) (lf 15033171979) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (lf 16577781975)) (node (node (lf 47832447049751) (lf 123152819290123) (lf 47832447049751) (lf 47832447049751)) (node (lf 102816283967642) (lf 1008906379203444790) (lf 102816283967642) (lf 102816283967642)) (node (lf 14899822746) (lf 7305658332095684329492) (lf 14899822746) (lf 14899822746)) (lf 3178773)) (node (node (lf 105563720745104) (lf 112160655638556) (lf 105563720745104) (lf 105563720745104)) (node (lf 42336097181763) (lf 1035937872572366920) (lf 42336097181763) (lf 42336097181763)) (node (lf 56631493189671) (lf 7674638252865355120666) (lf 56631493189671) (lf 56631493189671)) (lf 3547567))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 828744803935240200) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 1071964475802632260) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695879) (lf 864785690750451723) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461164236816) (lf 7010429357724455305228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 893021)) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 8265042167208377647162) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051153) (lf 8560181044298291658772) (lf 53332690051153) (lf 53332690051153)) (lf 3293467)) (node (node (lf 11476983971) (lf 774704905331245084) (lf 11476983971) (lf 11476983971)) (node (lf 13490495621) (lf 1035940071595622476) (lf 13490495621) (lf 13490495621)) (node (lf 127008828350631) (lf 8560181053094384680996) (lf 127008828350631) (lf 127008828350631)) (lf 3260747)))) (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 864776897476165660) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 1117015860944175200) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 8560181054193896308774) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 117653515730951) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 126456722931776) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 7231889363602151653384) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992432) (lf 7674737355146901635140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1712273) (lf 102262098051083) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1026915280154820652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 828755799320117260) (lf 65426780905495) (lf 65426780905495)) (lf 3252619)) (node (node (lf 10537361557) (lf 102262098051096) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028284) (lf 1116994970223247418) (lf 175926223028284) (lf 175926223028284)) (node (lf 15504023779) (lf 7674638250666331865110) (lf 15504023779) (lf 15504023779)) (lf 3375405))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 8486511165991677591580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 108864000139334) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 855785096081817648) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293049477) (lf 12214255627) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333661712) (lf 13691076684) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731147) (lf 7231979435594699227144) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 8191291228506517274698) (lf 991351) (lf 991351))) (node (node (lf 10182728842672787832836) (lf 112159515033676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834534455804051498) (lf 9150449851752004452406) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 2040023) (lf 8191246158425383026700) (lf 2040023) (lf 2040023)) (lf 3178765)) (node (node (lf 10671579287) (lf 123152819290136) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 918844282260521032) (lf 6644342851) (lf 6644342851)) (node (lf 130307766132901) (lf 8191246163922941165590) (lf 130307766132901) (lf 130307766132901)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 112161729380396) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 6493920521460625080328) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 8781695110963702595632) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 15436177510) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 8191291192222633558024) (lf 62127843434569) (lf 62127843434569)) (lf 2039929)) (node (node (lf 84023517546408279848181766) (lf 125351842578443) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124061) (lf 9150611981338590085174) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 8560081965106489327636) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 123158188507280) (lf 126454307012636) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681079912863791333380) (lf 1117002666804592712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 7453340374375221149722) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 12214730806) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 8559964864919107715080) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 1071965575314260038) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842271574581133446) (lf 94567328989228) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 864785693569187884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229322191048) (lf 7674512144379207122956) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2105581)) (node (node (lf 87421711769747) (lf 12885426200) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 900822187572265018) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818512) (lf 7010456384819777716246) (lf 193520556818512) (lf 193520556818512)) (lf 3473693)) (node (node (lf 15235113123) (lf 7379517370382741323804) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1117004865827897420) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 7231916401692590342182) (lf 135805189808295) (lf 135805189808295)) (lf 3391821)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 900805694495195164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 1117018059967381604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 8781695105466144456742) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 614411) (lf 126452897726488) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 112163608428616) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697860) (lf 7305703361494888349704) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 8560226106682844512324) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1026926274868150283) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1035922479812231212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 882806691430170636) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935)) (node (node (lf 86321998758028) (lf 109958276907032) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575609) (lf 9150503900445091135552) (lf 12953575609) (lf 12953575609)) (node (lf 15504007331) (lf 936849887629803542) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 8486529180390187106332) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532526851584983048) (lf 5534653800828964536328) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13355929156955920744490) (lf 7231979457584931782704) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 6346382602072256233604) (lf 12885426183) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 126458199326806) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027448523) (lf 8781505937789120135176) (lf 14027448523) (lf 14027448523)) (node (lf 974951) (lf 8781695136252470034526) (lf 974951) (lf 974951))) (node (node (lf 10537312389) (lf 117654858416139) (lf 10537312389) (lf 10537312389)) (node (lf 11584834533905444192282) (lf 9150485880549023481910) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2040033) (lf 8560226075896518934540) (lf 2040033) (lf 2040033)) (lf 3293453)) (node (node (lf 14966579351) (lf 126450951569432) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150548940839411433544) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040484) (lf 8781695096670051434518) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309887))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 11543593004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399305) (lf 7305577260705321746440) (lf 14027399305) (lf 14027399305)) (node (lf 130307430383788) (lf 999903583229689918) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1302673) (lf 1106032) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 917610) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192777) (lf 8781695088973470040072) (lf 62128917192777) (lf 62128917192777)) (lf 141303956299961)) (node (node (lf 819742003734659206) (lf 136348502524016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11658630518499585654812) (lf 1116992771199991862) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6510338127) (lf 1044936278552674324) (lf 6510338127) (lf 6510338127)) (lf 3293463)) (node (node (lf 2885984291) (lf 6715389547731715719196) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 9150548943038434689100) (lf 13490495683) (lf 13490495683)) (node (lf 135805726957799) (lf 7674737332057157451802) (lf 135805726957799) (lf 135805726957799)) (lf 3260743))) (node (node (node (lf 40133852274697) (lf 9059893259) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 112162668904506) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132727140421) (lf 6272631650169745866760) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040902830) (lf 1044949475108126800) (lf 16040902830) (lf 16040902830))) (node (node (lf 5435957261) (lf 864791188308672523) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 7896125292435443646508) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322158224) (lf 828744804203675660) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 210014640652382)) (node (node (lf 12550643867) (lf 15033171992) (lf 12550643867) (lf 12550643867)) (node (lf 106115691372719) (lf 9150503897146556252218) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843423) (lf 7305649325995941199894) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 10773348923200854310916) (lf 7084387479601361141788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 1026938370301657174) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 909828290939273254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 918820093407363100) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1117019159479058534) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1071957877793341482) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 10469212171) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027648652) (lf 8560081958509419560968) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13651122103079349665842) (lf 7674755370644922777670) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134659219) (lf 963880280480464968) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 7084387493895012302902) (lf 16711688377) (lf 16711688377)) (node (lf 16577650887) (lf 1044936278015803404) (lf 16577650887) (lf 16577650887)) (lf 3547567)) (node (node (lf 6375596059) (lf 112157300195352) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 1008911876761583680) (lf 12953526449) (lf 12953526449)) (node (lf 107598678076773038304280644) (lf 7305766419586253045782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 1035913683316555804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147973) (lf 7010393326728413020168) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742821) (lf 7305793455477668479024) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 13691314252) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 8191237149027105013768) (lf 13893198023) (lf 13893198023)) (lf 7986667575)) (node (node (lf 30238247673875) (lf 1035951068658057312) (lf 30238247673875) (lf 30238247673875)) (node (lf 102816351084699) (lf 963870382929657910) (lf 102816351084699) (lf 102816351084699)) (node (lf 14966939803) (lf 7305604288900155785236) (lf 14966939803) (lf 14966939803)) (lf 3244303)) (node (node (lf 15101075615) (lf 100066027552796) (lf 15101075615) (lf 15101075615)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7674611231267590848538) (lf 1892455) (lf 1892455)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 105565330604086) (lf 130304007577771) (lf 130304007577771)) (node (lf 12175202411205714526218) (lf 8781316786604770230280) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856929871) (lf 909834889216999492) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 16643981323) (lf 1433739) (lf 1433739)) (node (lf 12349489300) (lf 7084387488397454164012) (lf 12349489300) (lf 12349489300)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303956185273)) (node (node (lf 7896026205551422750854) (lf 837755296490422296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592315) (lf 864793390150582330) (lf 4362592315) (lf 4362592315)) (node (lf 15101321431) (lf 8560172037099036901396) (lf 15101321431) (lf 15101321431)) (lf 3162395)) (node (node (lf 11208532131) (lf 7895981168451274506268) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 9150593979034708475980) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 828753601907441700) (lf 135805324288167) (lf 135805324288167)) (lf 3490121))) (node (node (node (lf 9740205143286557491204) (lf 123154362793995) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 12483117114) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114947084) (lf 6272640657369000624136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407076245678) (lf 7305793463174249873470) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1008906378532012043) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 9150503889449974857772) (lf 135802102669463) (lf 135802102669463)) (node (lf 1613973) (lf 8781325796003048243212) (lf 1613973) (lf 1613973)) (lf 17249018049)) (node (node (lf 6862900449933387776138) (lf 917528) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084410014100092207262) (lf 1008908578226700346) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2105569) (lf 7305658333195195957270) (lf 2105569) (lf 2105569)) (lf 3260711)) (node (node (lf 15369281699) (lf 8412553052910864777244) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 1117010363385987158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1071957877524906022) (lf 62129454243941) (lf 62129454243941)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p34912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40de1758f64a06b0464819c2eb1f6140c606d82baa05f166c104502d807602a2806c0f909564032788c2ad1e223d4a814c4a300ca0ec4814502b80ca40a621483fea04f03e425885c52019407680e80d0a04b1fd42705023898619ea810c10101dd407e14d867aa03b1cfc393807ca03703ac06b90198882405e2be84f68e8b1d14068501581d20ada809c62d08c940461738220a01f1c9c3fc500d88561c3e032870ea0171cec0684f559eaa084a804c13b0a01210e42f88430d3d3f567ea878094bb0d7c52e4b2386c22c8a801c0652005401e07580e90cf540163938798810301940405003807e01e2800c5bf0cfd3e1e0328041086201ea7b2c0651f0e20043c08211002600147b24f8780ca1cac3ab8f869eef3ddc10b4fff81ae03a415d4ffd86d2241a7fdc24305653fe67bd87628e170064068870b0e113fde08f82de9feb20043c647e7813a1f9a7f9c06f036e14740ac47cd908e1f323edc7b90fb53fc61ca82ba9fdf20043b34f999f3203427f6c73d01a11c4e19580d10e2605a23a4c749025d3fae7e983929fd3040c1594f6f83be3dba7f3c06501e6029403d8fe58e4e1cca7f1c119029108be195822e9e8701c47a14fe183623f7e14983849fbb02541174fdb83620c5a79cc6a91e713f6643687a990be1ea279fc06d00a23cfa7c0c06d1f013f5e08682ba8e731fec3dc87389fab200439b4f9f85220aea133c0990206099c7cf4fd3909a1efa38ac7150ff53f460f982e29f9f0a4411046d38da63f36376884b10be21727a1c2911e853f2e27c856a9e731abc36947a79f821e9c4358f38909b213c42647438e8603427e4c7ff101a21ca7c0c1091f013f1e35c85530df53f160d883889f87180476b4fc185820da41984f4b82023d2a3a4c74910b21c927dfc4bd01dd3dce07f8f729f7b0a8433d4f5780de06d47ab4fbb820e071a7dcc0d10e161e1a3c2c8570f09022602980889f6f0e2c1564fb583b2172410c4fb3908e1df2393c8470e4d3e960348fa4810703fc0414fb180ce03447bc81509f5f21ac3d34fad821e15f40e74fab81d60e227d4c7871f060aa27d3c05101093e9601e80788e6321643984f4f9e9e0aa276ec69f0dda3b744204fa38d523cd4434c6ed1dba21a27d0cec710213e7e02c80b69f3b1dec7cdc8590f0d3dde7bb877c9f1b01a47c64f998e76215c3974f738132013c05b4779809e01440cb47178fb61c5606887170e891c1e3bc87810e0e1c5439187d91ee53e5e39f80d08e1f034439d873f0e0e1c3c39187d51ee73dcc03e4f9587563e4e06883ff0e7e3e4642387d49f1f1e0440087d89f1b07641094f8b8762142c2024f8995ae08b45404f8780f2000c0a442ab855603427c2c0a5054e1cc47c1c8590f2d3e0602880829eff027c7bec4b701dd3dd67ba80d09ef7211c3a94f798ea63dde423873e9eeb1d04785814885571d0c155879b8e2a1e6a7b9c00707fd3d2e04c81951e951d3e42b874e9ee301e47a6c0d11e9a1c8a7b7c29d00e20bd4110476590661d927b0cf610ef13db60cd81489ed7215c3bc476190b21d823f3c1e104811f4642b87d08e271d84385c8590e79002e0b587610eca1c2c389873d0fce0344005845e9ed30e6c1c24f67823e055a3aac75510661dfa7b2c14900f23d8e3a78f6190ae1c8a7afc1ab07093d7642c87489eb71c543c04f5990da209642f88249eaf0bdc0ab4f558f02034438a87429ea707641084f51854e3d3e06887951e9b215c39d4f4b80ae02da7a4ca590c0a29527a3c0d907113d16038829d1e87077c110483d80e20a740ef82228e371c6c41e4f418d5e1be476486d09e7f041c0414ecd8996125a1c1c6af1d990e061c180e907011e9607583848e3f1c7c3d24f3d83d207ac3534f3b8a9615aa79cc7bb071d3cde35886090da11c86424872110d23cd635786fa8f471e8c3d34f3385860b7a798c1b91e4a0e12797ceff006d3cb63dd872110d23ca2795c1e100b20822794c6bb0df53c9e3dd879f90d61e7a792c0ed0ac53c8e07683868dab1aa436a475d828a0bba38ec71d0eb91e8e43588488e331c643d182ee8ffb21ac3fe4f21853208e278fc29704753c762b484f9909a213c40444ef89de036c27c4f1b86860d1c04e81e1053208ea78cc52502553c5e036810901050226036845901113c5637e86289e270aa4788c77910ae1e52787c0db01d60722042c06d020e0212786c7d71e1720cc3aa4f09882e3c1e2e985dd0d4d3c1616282dc9e07038407380369e031bb440a884f10c13bfe0f18efd83ca1a9a77dc073097e105277cc06d021e115c0424ef7899203ba77ac1071de701b40414ef1820e074603684510109072e0e880d703953bbe2bc8eed897613da775c2bb01d20732229c06d08a6021a774c10d1dcf0e7c15d45818b021bc2772c4b900e610ec1db84169dc712e422284149dc31bb41c6885d10be1ef276fc20703fe00da76ec86b10b53b6e14d823c9db3079c11c4ed78d521b4c2d08ed59096204e42f881284ab0954769c6ed0f2620fc4314ed18caa1bc2767c5ed1d793b363698ecb8df23b264248ec790d621a2762c6a90d661b52761c6a916c31ad436a4a1194220d2c1a98a02942328441a78b609d83190c56b4ebf85820d6c1a5832e9d7b079c14b8228886b134421a4ebb854a192412a46d18d521b4275cc4d309ae2f7a21ac3f90869) (ReplayFast.packedGroup 6 0x1a0c3394ef785423bda873cf8f080543962628414a1c7169c35350c9a19204ba870c117025d437e23d80a6a1bb1b8c19050db8972105286cc2d50d4d00660a58f0b0031435e2d890d58dc618a2869c0d901ae0e12136c26d0de143462df8626a19f00d41f950cd9dfe0822865c00707f93c4e13e85c30d063c4c10950c98e9e1d1a863c50b02a140964069024a18b0a8433e50c38a3a0572860c3b7083942fe1628346a17b084411982e721770c8c1bf473781f209ec04a824900761cda85cc5030b7e107285bc72700f942d68518156a1670eac1ff50b1836a3d9a857c7c50dd942b62c28ed6a1570a84854c4c701dd429e0d581c69f5309ec7d48230888b111439d50a58fea137a851c12705bd4286191838b06fd427e399874b025d427637690738f8a0e3a82fc3bb0d4d416602c826d092a02ea81fc19f101940d61508386a05b1ddc0fa502b80a23bca813c85d101615a27aac27d01ea01141288f54a027043c2785011862a0562806c7891f663d4a805c2330f123f9e7d982109f6b1b8c3134f8b80ae065482f43158d960c3a186c30d0d460c527c2c2171eef3e3c1ff473f80e21cfa005c09700153d560488f849e2302448084f0980d23d52775c0691eed3aee0398f0890d7025c806486784fa409a38bc4ab0e2d219613e8f108e0f01ac383422f812a08ba431c0fb207d218604b901290bf025c82c485b851240d242cc06b1f69215e2568f8a909f02447f34847821a3baa41fc07320e520de252902a906b0244816407d80ca01f203cc06500f101fe032807e80f7019403d4169812605a2108c069042102a604880a884630254118416b812605aa0b6c09302d91006035840087ff01ac1ff40a581220292230c09708c10ff603583fc880b01ac202440380d6100a10ac069042908660348218842701a4109421780d2085a0a8c06702a1052e033814a829b019c0a6414f80ce053a0a4c0670291117e04b845e88c7025c23140a78122029a119c0950465119604b8464905f0d4475d45a38d56168a2cfc6ab0b3d168635585a08eb7213c3ad4815909e2052414c85f10b51fbe42f87ee8f23217c3c8476d90be1db2386c8470e192076423881c8eef211c3bb474b908e1d2a406c85720151c1642b87048fc3215c41747c790ae1f823e2c7c70f891ebe3e387ae8ee71f1c3b9480b901a202a3ffc80d0ffd1fce40687f28fbf20343ef4771901a1dc2411c83f1051206e41f881a8fe320fc3f847dd907e1f7240bc83f102d1ec643587b0904321ac41147b98f7220da401c7b9104120063dc88028ff71ee43fd47cf8f721f3a388c8010e2120ce4008834903f200440f435790660d5a384c8590e111f2e42c87ca8eeb21643ba46ed90ce1bb242ec8650dd9216e42e86ec908b216c376484190c61bb23d9c8610dd91a7e422869e8f63210434f43578f620d5a388c7b306ad006638880188e1b1c3400c47098e120062382c7050031426e195819d050a0dba7a9c0691ea53db608c80671ed9417625c905c9f9f01c47e74f1f813a3c7a790c09d1e413b8e0398ee2a133043c77740bf813202fa05dc09901753b3e0388ece844301c4110446d813e11b2114c071045108960388224844701c4111422780e2089a120c09d048108e604e82388477027411d423d813a08f276cc09d1db108fe04e823e882f01cc20b415780de055a0aec06f02b9057e037815e811701b404540b9813202e205bc099016d02f604c80bc82b701bc0ad415980de0562043c06d010d05fe04d817e883301cc20c441b80e6106a20ac07308293bee1de8efa9de301547784ebd80e23af284bc2a11f7d425632886f09ecf01bc7b35093892213ca3c9c83f0f253e9607c8fa4a1230e8c37886510411417e0808099017202dc3cbc1c9211e071a3c6c7010de11e1e03781a902ad1cde11887870f1a216440087970e6e0a9c052838b20bd020e027806f01053e0e7c18786a11f1c04768508d81b219f27f1c19d00d20bac7f1508b8afe1bc2844c1ad0aee0722843c38b0aee072a20ec07308393fbe08784f28f6f20043db47819fde1e023bec77d108e1ed2842c1a11ec91fae3dc87ea8ebf215c3af5083812203d412880450149420603881a905f6055a83fc1a901dd41f60ef82089f733ee4119506b848a41aa76dc09d1db541ee14d867e8e7701b4029808681a30344342873b10ae1e541565079809e3be283bc57d03911d063a080d0a0eb013c03680829deb014c77a4f1780a63c5a839c111097203ba838c11120df12ec07750119f3202a2046c05501191d4e14a82ba8e9b20cc3a6473f80ca0344032873f108e1d4c8088148a0db1a14270506b94960d7c52450698716073a833c10d01dd41960869040a0c71f44391471780ca025c38b9028a0c31d843e94f1180ca3c4282fc181038d417603884430bc2106a82dc46f09e51cf606887e30e7941661d89012a0af0e7c0e74f779eee03427a9c2831ea53b762a68edca0ab044482850538fa61f8e42c87e2a0a3027414780eea09f154c272504d80ca034439d88570e4601f40028f54a09704340e450498aca07227bcc0d11ef2052a3eac0d10e761cfc42b88470e461f541fe800700f9411e1838388a08b2b4c3348ad6a0872b4432e8ad2a08301c414880eea07f10bc26f5035833a024c81a503d81b603b415b503b8aca139281cc86d0ded)) (q (ReplayFast.packedGroup 6 0x4a463259290a527161c2cf52918792183c2cf528f835647e293cc58f24f14a36164813505c54a2e32d858b0c614a2632a80b504e50fa61ec83e9006d4a1e1b0921ca50b04b41724e67874e0a8c3474cad9cce32b42128e6ea507320c6f984251be94a066f58df70c5a37fa93fc6c124fb1bfc3724f619ec201f293dc6a90a9649b293cc61b0b6949de2db86a505b936660a28d98a4eb038406984f6a4e747f42b54b61869a1aa45b052719d8e1be2937c82910963ce24aac099013a194c4aa43838d520da41c1526da2ee1eca935c0dd01a60722934c5870b41499e3d98fcd909a46625b0cfcd16c1499604c809b0276065a3aec6bf0eb917462e886a6a4c72104930c71b0d19497e41187aaa4bb09cc06f80d3057545ae255916a92ab080c13a48f390d21be2477c6a505c51c7e38f89550c9223ba38fc63d0c8623ca177c6b505dd1c6638c886e85df0bbc36a871f10a91c160ec8704a4b713dc24d5259813e026c2a2525781be034c15b46d38d521b4a7b1c29703ce088a0a4cf871ec6052292ac29124a107be02d80ba83db07b40f786a6a4a7025413d8742a4a3077c111524f89560ec4202905308c949362bb8562a22b0edc88a524b821a49261cf82b2a48f12bc1d885c90809491604b84ad1019490e14481a51f2d49060ea81f4a47f040c12e80baa47b1adc37c523b821a48e60d580eea46f12243785235821a48ce0d680eea463131c20d522f851e0ada916c4b909e548ae147922aa05f090c817522b84b648a60f08238a40706ac9014e39873e0e5c71c52278c1e182c5e452258c8a472a911c6050c1218045e152218c16168c90fced50da148761a8838ea437148c8985211a4220c8290cc351054a3b8290bd17d0c65485634792138e362142908c1ab0a62073a907c10f020233ba8b3c4a50852459c201520d8c5a3ea2905c03b08e6029a904c72f0149481e2f68228a40b066c08c8168a4070a4c1bf5201a01e13828ffcfe5014947f6405885ca3f703ec2518f78a3f3027414c80eea3ef045408c8cdaa3df0b9c1cb91eea3eb1c243924f7980ce3de28f9c24903b23f728f8c061006d47be1628380a3db16548f5c6c90d4d3e0e13d82a71f063f728f4c5bb0ca2194c05f51e784f6075c1228230a3cb12cc2e083fea3c71a1415651e18a42477e0d7812502bd477628c91db898a106a8ddc4bf237547660d8833d05320dfa8ebc33d1e41475631991d386b247461158340857b09ac08180ba856b0af406c82b4a39f0dc41658340a39b3b1c37b51cb8b0a16828e4c56b238f202c43951c58dfe1bc28e1c12102fd470632e86f8a37f0a641c351b3869646ca8dec10509e946ee1de8416902b205441351b990821c6c34851b78d4a16ea8dac6fd0de145fe31f917e8c6b18f431a51b386be0cca8d8c20305c546be16282e2a35b05dc0cb51ab87d6140233fc29f0cfd46a63658310a34f2104411863685c30b0c17051a587d616ea8d1c54f0a8518d632e8634a34320843f6519f82ee150a8cec593006d466e42986d4a3331abc36a519785320e128cac7cb0fed464e42586d4a32313548c7c64708fd04e609c8500a31b164c2c88036a2f3152c8bc518b9fa60e3a8c4c1f3230f04ec1715185854a095a8c1c2c5068146060f0823aa2f7025c048917aa2ff025c04a9174a2fb2134413517b89aa11fa8bcc09301220d4c0c55177909a1b528bac5870c6d45ce1608369066d3f1614c833d1f8945c63f8876ea2df01a43ec8f911eb63e5c0078212a043025c257880c9ba702648104da1876e10f420a469f8b9e206c34f4d7380b602e26b7cd6f033636826b7cd731ade068c6e94d73834206740d28d72a1fb043c87e4da1833e06746d0516d8e621f4a689c0fb01e603e4689516b876210ac8b4c3ff22cf418c03e5165835a043c837516380ce142c42b8f0d02a145863a7872ea2bf010407c843100f9013e02780b8a2bb12f433c515b824a1e1a8acc1af024a05fa8abc6550939455606d80d90cf5454e34085c10ce5454609482c502fd453e084845380aa114a8a6c1a105d605228a5c5b1089e0fca8a4c121034e063c0bf514784120b1c16f50e5876e1494872514581ee011c23d80a8a287014c22c80869f5309140eb8fa8a28306a41cd81cea27f115c045513d8372158a757c111056d3a8675084a709623a7a750ceaf094a3a8289dc0330246107489cc5e30bd21a9a89bc5990d4d44d67a5826b225144ce04c8196a2630efc353512d9e960654135912ca25f1f6c1fe4713812a0a143894fb9812a0a141958fb89ec33d84109512d8b0244a40e5512b8afa13ba894c3a50de1449e25c8416a24b0e843785123852604341cd82b2a2433d8410850e7a1ce085288fc2c305b944762248086a237044415d5119821a445e1cd82baa22b10fc20b51138e46129c406511180de06d4077510f86d208ca886c03b085e11ec03d910b9fca029a884c01f1de542f614181d9012a01a47cb87431f663fd485e5107852a0ada83fc06f20fd44163c48f7b1fc5440e07481c6a2030e6c1498fd6a1ff0a1c7cb50fd8af2073287dc32b050a1d7c3c290f9002608ca87cc32b033a05a287bc385070e43d61658346a1e70a4c15d50f186ea03ba838c293037241c277bc1b91ded43be1d583fca1db140c0ac5097836a01bc84b50eb82b200cc20a50c589924312874c27d0b86) (q (ReplayFast.packedGroup 6 0xbb42be894903ba01b46118c5b199e108427f8cbe98b715dc1764c53894a01b40318c53191e0254141880d0e5e18a407380d500da00a400d86510ca616bc05d846d18f6310465d824d08e602a2629c0e5004e08ec3298628989f05dc9624c23929201b403982ed0aee331a4a4c2ed18462522626c2db1bc9308e212842f0afa01cc2bb8ea2929307741768577129210a427f857d1d29252603984ff1d2124fe27986510c5121fe36891cd109117e636592d28767107c31441dd83ba0bb62fc88c483bb077403985771ac907762fc88c503ba10a42bb857d1ad507761d981dd0a624b420eec3b300da316c2fc85030a3614ac0368c51083e252479b8c5925ce129421382ed1846434443f81dd127d308e07180d500da03f482b8c4e85db01bc0368c4b01c603540d092f118a507760368c5103ba01c4626806f1896308c031930d05da317c15f85d0876701b462d841f0aee37520eec06d00e2313407280d5051209f46298ff1189d076e0ee81db0f610bb67cb8f91080a00541da83b31f620bb4985530d8b920a2c7cb8f91080a00541da83b31f620bb4174930b8da21ec44244f37883e4b322fcc5650bf1225e2118cbc912b161c31f85a09013226c36a8f371e721ab444b85fd0c1e22522fcc5f9115215bc404875b02ca220a984c58f0b6d4c1e3ef8852a5f7172433e8cd2827f18a4313858f0b75047607280d50c52194c15b411b84fa018c7f6874325921c247ad85cb0b8e046c08e82110f6204fc42486d1113517e6454841f25f617e49839309084a13fc9854d2b81c603540388e0525c607241cf8d2aa617039c07280e301aa01c427b8e051dd24b8c0e48d2b832a39041c581811eaa34aa984c0e701ca038c06a807300e213dc7058ee925c607240ca8e45071606047aa8d2ca60f17e420f92fb11524c1c21282db01ce035403984f71bc94c1e2fc841f09fe22a498385f905b64bea983c0e701aa13dc6f153058fc61dea981c5850b3d4bfe14490368bf322a420f80e701aa4bfc2fc842b260313dc6b645f99152107c07380d500e64c022fac5f90d4217d297fc8a9083e039c06a807325fe4c0627b8d62a5ff22a420f92d1084a4b346ae86290bfa4b441f588dd117e3ce42a48f1ca5fb00ec7b852fb9152107c07380d525f613dc6aa52fb9152107c03984ff25e74b3496cce69129b109473048a980e601b4454894d194a36d496c84ff1aa54b66454806d00e62534652806f1b2a058496c4dd5a5a214f24a6d2f3085e10cc26884d725a2038c06a8931839e0e8c498894c92af39fc42d8dd492631bc4328893092a316b4378494d8de218ec4a88957129a161c94b8f38a5f321e440652f78d5e1bda97ac5030ac54bce03988a900da01c4643806f18d6133426c841f25a2038c06a853d0a0607240e7839719620684175828910b631cc0c8818f1886315c04881151f614bbe32a80b5093d22a697784d7084e1344498841f11514bc61cb81ce91534b444ab8f3910a6202c79d88a920120fac31452efa5a2135c4ab84271e72214c405884b102613444988421085201b466083eb129a15ac373859f0b0e2542976c35f1e694bae1d8845e91fb36d4652470b8e1623f2974c07300da32942138caaa5cf01cc03692e6a5c7038c97152e798ba109c62b52e5802e00148b452d181c64b44971c0d5039d4b86039806f00da31bc2138c6aa5bb10bc6d152d191f6220a8b6c06d19453ade0398eb7085210bc6ad4eb780e601b462b842118a923ee29c88fb0dc61bfc968490381c603540e4470b89ae240a09fc141027e1c2a6dac429085e39726c1c7230fa20ff249ad16d014d2406322927291f70c7429c88fa863b1b1418e927c91f7240447d49238852109c66a49018dfe2404039831f0dca3adc49a84291cd523ee37f807300e201bc47d92dd063e1b943608eb71246360c6d785c51b694b7e32986f0a5bb051448f86c3063e49f296dc89325b3135c44c420fa0061c8c107880c9d6f039c07186c30ac538563e583cc920338544804eab84321d540a84e1581ce038c29785629c1b05846cb49019202385496e493580da32a2480c88301c6039c299856325be01bc7068e1525b24b6c4808d991269385607180d51c270c7c0e74e0d81ce039403980710b7e19f47558e131c1a170470a4eab9d6e3aa42e18eaa9d6f17142e48eb6a5bf1b8c22a8e74a5bb4b3473a52db81ce039403980710d8219ec2fc52d981ca038c038806f061a1b14189927d05960e1296bc38d259f1f1443a4895a59e225296ac0e501aa0aea969c2cb062d4b4607180d50052006c0e4813b0de20b942d791470a0219541f9488d912e22341fc8890a36f194c10191b705b94b3e03980710b1e17da966c0e701aa13da22cc45901154b2e39487d708520ff4003807aa59309f478447078e0e084a793cf27071d4b1e12092c585960d0a961c1af258314840ac52bf83aa4af61458212a577137c85bd0b70ff14ae62518471256f117c1e692b58f9a1f92959cf03082d4ac62638416a55f03ac06d81cea08f0a74823508d81b64232956c117030605aa955c28101ea3e5a954cf3d04414a9e0cd811902a14a9603381a30e854a8e1cb8340a5430f04353529f8506086294ec1a102a14a6e8c58f38a53301bc0ac802b01dd260e0388223005a03ba4aec9830146257294bc84b1026167a94ac6cb0d4d) (ReplayFast.packedGroup 6 0x68c64b8cb1198a09f407e82eb094e216c7d88c7310f621f42fc817e823b01b40398437198a07740378c6b194a107c014801b03b605140a1857f0aee331c29b86f1041a195432983f30c520472106c4a700e201cc0368c8701ca035410682e904fa0a2464b8e3905710ba6174807100e601b464380e500c6009c7cb8fb31ea630a2174c0e500e601b401380951851083607280d500e601b407e9249192d076e0368073086e33140ee806f18d615dc66381a30a1a141c2538537113621dc0ed820d1131076e0368073198a046c0378c6b022a01c46438c25194a0394031804b085a1b447748849192e076c13e80fd1f2e3dd438682e9075e1ec221bc57d03bb01b403981dd1949083630886d1260e10da0eec503083e038c06a8e130a79046e20f80e701aa077427b811a823b01cc036811d197233142168cc8823b225c660842119a1046e08e811b1002038c0ee80d5027607220eec11d0236077407280e300e601bc0368063004e083449f8957197231ac62b857d034633147c584a71886011c07b847b1dd2325c13e8f1104860924614c23b1921255e20f80e300de01b44ab8c5518d2068c2be908b112e32f47c585371982310407b8c53008a31ec2d7862892af15f41d584210962039c07280e300da018c40089390346142c7c58c471dd2326c4ab87db080a16fc97d4957812209f407a8744927f047408d807300da329465184210afa329a2bdc27d0af524e6037806d18d224c62108c6c912f109c44b480180da3adc62c47159e72484c346457b85063232106c11d0236107c039807100da321c6418c850842108c6448c8b0af61b8c400411d883e01cc038820d0e2a10bc218811d1bea382c70786e3259a15ec400c8010de1047608e89310b023cdc498c11d0e2a10c4217820d0236107c0398e691ac63a9416d86e3027d1cde3638528823b1c54218842f041a107c0398737127204740ea893f1262313249fc07305b6379a49cc0731ac6359c498c6e310011cde38a842f0236107c0398d5325b1047638a8431085e083420f8073023a354c752411d8e2a10bc10681dd0a9e107c073807300de00a4371811d100236b472281a301f21cdc43c86290b7e4b2432884ad08da3a82400c0e701aa24fa054c25101511cde07380e501c6035403980290036009c30f86510ca613cc2368679047602ec74f8ea71c4e1cdc6964715841a046c0ee841f00e601bc72e8d5b1b46068c2ae8e8f01f6129c2198e930dc61c542bf86f1126201cc0388e03023a38fc13e880121a2084a498c07300e2380c0ea82db1bc1200603980711c0609f40318fb31eb63e5c92980911c4634a41328f4a8e6f18b439b471580e63a3c2198e930dc6129c07d841f0a7a140c03980711c0601bc6d180e301aa073c0e48397031e255a2aec41f1aa508361068429084a077408d806f0aba3694285852b118515762be820d8852109408d841f0e2a1574966820c8e2b107c03992f28abb4b346ae43b38aba20043ac420d9a560b6c6f1411b83ba107c07380d51262046c27f820d076610a42158d6d0afa13c21d9c06d083e13fc07380d500de312c9738c5d0a163164278852b0a6e323a106cc510dc617f420f811b09fe077449884b101ce0354038806f00c608341d9842909e634f46a48c290346142c494887d127a224449c8f3900ee191c428930d24c10ece106811b00da13fc49881dd00de312c2858929083e039c06a806d09e624e42698c58841b07742a7807300de107c014801b023614a435184ff07e616c4171411b89fe24c420f83b3041a046c38a842b1baa35b238ac06d0e29046e1d9820d00da046c38ac57d18b1046e62886e303ba24c41d9820d0e2a142c0d184b1083e01c46a18d3b1a7e12442458d49185235346b480970762046a69fc57d19dd34ee20f84b108de1c540d186e31a8615f469f8d4c8e2b107c0378dd51a7908361d98931083e0774037820d0a164b3469e420d8766077449884b118a2107c038806f0e2a10ac69d86e3259a34f46a48c290346351c677848b092a35a41d88d411a9a025c08dc27d01f210ac0318d6b1f2e01d47c8811b080a004c1068fb09a8f107c96686e308de34fc6a68d43823a350689292d49a7f03cc01d80711a92018c00d802704fa0fdc7888d43048616c41044d3b81ce0354980471580da039c06a84f718b10ece1f583b289c71c5427143b3926210a4628842700da317437183b2926331441e281dd01c60354039806d1d2213fc6b18c570866359c3718d3b0aca135c26889309a7701cc0368c570866359c6a586e300de34ec0d184a701f6107c2a780631a7e3e5c3a28fb310021574281853d0afe150491b807300da315c2198d6700de34ec0388d470052006c441914b028a35046acc1d5042134fe06a80730036024404b809319d6358469f8191091602e26a5c07100e6351c13e82891a9635641ca92d49f1b19842e64c5198a23a4620f80e701aa13dc6eac2ed0b01354e2be92cc98a301cc03684ff18a2354c2148d549ad703e413e880d1ef21c8c00180789acb142c4614cbb8a16323e49c8611127931fe0ec8f0898ef0a0c7c642ed81ce035417648e9834240da443cf11110e050c4744c5f8e423ce262dc2511e9d0fde13e81d504a23c4405483f70e663ecc1094c2380e201b413e827b18fd2526124825118ed0bb624784f283bb)))) (q (q (ReplayFast.packedGroup 6 0x14f49718503072e101465987d703420bac7858150901315fc4a248018a6e14bc6b292d08a1f01b46a98cd08573047428785370a5e0ae4968450f80c6046c08a811d083e01cc037850f112614f4404884b10a61ea4405856f0ae2153c0d181310dd6152c294875111021b2c3b0919f111205ac7e0888a8af71914346450f823a107c03980710a5614dc400888d1136142c28785f50cb20ba637b8ec90da907760ea92c880c7047421384a50852107c2ae806303ba0354036802900364b8c4a282e907e61bc42d6865301763122174c397073e01c403686f1092a12243288c39189230ec61f8c450dc6187c07e827d03420bac04b85bf1dd50776031811d084e10a420f855d00da15fc0ee857b189223a424a81c505d115ee37186f107ef16b431441dd8afe107c08e8427085201b4014801b07e60fdc0ee8c4887ef035400d88e90176071432982e883bb107c014801b12a20fca031c11d023604542ae8043127a0fdc295841f0052006c2bf857700c60fcc4a88427085201b4666892308e6142c49440638aee03dc0508091084e129421484cb083e0394038806d00c6009c237849b0caa08ec2bd8c8b199a324c49183b1050607740d18fec8af70244072807100da018c86b8ee9110e320464e8c99191a15ec0d183b11151221e03680631846252444343f7883e00a400d802725c625141cf86f125b630941f9846f0caa424486a80f7084e10a4038806d00c6322c64f83f718f9309607b8427085201c403680630b5a16cc6458ccd193e31f423983f6927b24fc49e855d12af1bc44a2c3a325c524fe0738029091211b249ec0e7005224f423643f783aa09f405483f70e6605047f3493d8afe48da489d1fd0ae123ee2b98562915307747f648999fba3fd4929489185ce476243dc395070d21de1c9857110161f0a2aec11b110601b408e841f00de157463384291aa638322aec11b1106047420f80e301aa01b40b088770aba140c2858ca90aee073c47d853c90ef01b408e841f22da10846a98ca68e1714dc314455d80da220c08d8161083e354c653928500da220c08d81610aba30f4048887700e2320c08e841f01c6035403180290036129421392e901ee16c41f9846f0e164b8c0e385770a5614dc0c08ca9122624f405381a31e721cbc42a880d0f8a09f414483908e17006c20f80291106046c0b092e90b620fcc013870b0caa0822385d08b00e201b4441811b02c2320c037870b0de11576038806d1106046c0b08c83083e038c06a806f0ab921de038806d1106046c0b08c83083e038c06a806f0086012c0248c3d194631e42aec55d20b21bc4653857f039e1c2e1ce830d19420bac38548018a5622422aec0e701aa424a283c48309e50ae628588908263068c285814a823b107c07380d500e6047428381311b6a405c7344131823601bc03985071b2a045408e8161007a0ae43a381308573141c08e811b00de01cc6ca8161022a107c6a98e6901f615742bb8e6b0346129c400857f10ee38c41cd82b90de121de03980711bea018c13e92f88abb04742838073083e046c0378d9502c2354c73480fb00e237d4031855d1cd6068c25388771c6209f47d292f90e4521de283811d023601bc0398d9502c2045420f8d531cd203ec2ae8e6b0346129c40080e501aa445a400c06f00e636540388df500c60c34729828905d621ec7ba455d80e6141c20f8d531cd2153c45488c48a0f107c283811b023a10dc01e8073025a01bc6a9855d21ae220c0b080771b5a36346bb88011b3e21dc67c88e91132064408b8d7090ef01bc039807102c235fc01e80d500c602441288877030242249208daf0eee129c921487784a221dc399877724812266037807300e235fc13e841f1aa636b406a8063003623a40c888991ae21d9c3b28093033a1e6c3a084cf09460aa46d58243091602ea474c0e301aa006c0e381c9017212543c6489980de01cc0c081911ae206740b5480180de01cc0388d7f21ae35dc0ea827d01c60354014801b072e20040e382e7030208443bd873110ee33e417485ad10fb12541f9487784a20292400c0e501c61ffe1cb91af06fd157621b80e501c6035403980710aba058408a88770ffe0e5c97181c70aee060440084331c163914751827d01f23e940d187231eca1d7c173837f02d605dc6eb480182c201cc03880631c1e3a947238ea904fa03ec7d281a322251ffe2ae807300e21ffc7078ea51c8e3a1c13e80fb11d11ffe03980710866382c7228e8504fa03e4474455d80e601bc6d684331b61141e08e811b0aba141c2fcc16111051446152850d86a20e4a283c07300de4b746d644cd899a10bc2188ea4899b3a3c2198e928573039406a802900360ae432a865307e510de0728ee8875f160427b42e9a1164b8a106c72300f1076e35985110ffe466a08ec07300da046c652811d03b5077604a81d90e11076e039806d00de31ac08a841f03ba076c9668cc483b74b8c036807300de31ac1cb8cb1034201c4643839f192e09f417581db01fa08347d8885b012231cc0c88c42841b1334267894483bb01b4039806f18d604540ed80e5038a15f42bb8cc5198e14ac43e81dd00da01cc0378c6b0346129c0388c8701ca038c13e80fd1f620b9c1758387196107767748c9683b701c4039806d190e01bc63580e301aa009484481c70392331c1cf83970afa) (ReplayFast.packedGroup 6 0x493626a80a308fd49262a98f3aa4870fe46a94afb95f62fac3278b18a483152c2a48a1c95f7191c3248afa961f49043248645161d490660a864d163143de0c990f6a4771b242cb86a6a44f0fb424f5225868e0d0c911c2990475487e1659294a4270f14280521180be0fca5d0cba10a96284a903c6a924cd47fe36386a6a3fb0b2c1bd8340a3c7478c51085491469478e2a6854b17bd3cb6796838ea34f469c2a4854b143547362a689caa34f2f642a68a2ca33b018402e8500a2f70b2c36286a69e3b3c7479c513b8c7e487c9494f59a2763d648bd519b8c9a20a28bdc6690d6e1bda8bac101016d45b62858cf0a2cf207c3ec51638aa61bda7e1c5850d623f0a8a9c3430daa0d6471c884887df16f42db83ef2339452e96b8c7aa2831b2418950938d62424a57cc63f15f144ee2c586690c61444e165837106852f865f0864d0c962bea5f0cb0f0c9e2f8257cc6430c822be2769ced304b1443602c80b8a1fb0d841c750df8782166286bc17d0a85435625b846ca1a3028413b50938c021b4283dc2cb23d941ce2a99272a0af0ef425f846ca08f41cc43a503785960df41a050358b0e18fc7f8cf010b413fae25b84f69fcf1b042fd4fd58d8e17ea6ccc5531b313ee68e385689f1b182c3078a189f1703ac1c344f98ad613e43684f5587da04e26d5c35b1b553cde1b08daa9e3f1acc9364f1b851e090278ac29903620e12788c4ed01dd3ba67f586d49db318fc8ba4c7b8d760d8437c4c3f8d6230fc63d4eb787c649e274fc10f09ed3a4e26b89129d2320ec3464e8f8d6e198437b4bc98cba19a45e44e73828a367272ec03705a61a9a71ccec71f8d38c6779845a9c4f03f48124e2381d2073a709c4f91e711c8639086d49c1f0fe42e646398b1619a431c4e0d8cba182c43f4de78aa615aa6f1cec71b3d378632e8f409baf18d432e8dd5904621c437c4daba3163b0a6cfc661247936560d380ee9b1f161c6c04815902a16826c6c63d183136063578ed69aff0a3c15d47e78fce09da6bcd17d0c6935963558d649ae311546b84d7783ce0a5c1204d71888217d21c1c65d0705359631f8587234d358e6108645182d358607d92ba9abb01848a54713833a1c4a6adc19d1f710476300811c9aa71adc7c64d4d81f64b2a6a5c107011535261d692b89a8f02449554d4381fa478a6a0c069248534fe07d91669a7b068c8b14d3b8966454a695c4c722751c5e07d871690cb03e4432494589962512694c10d228102a602280a8912f10ac44b4cfb833e05b267cc03f2481332e3009226997703dc86f4ca9822248b264ec293247532660d6924c9923191c8bd4c8f81ee4432117c285045d2186257886090bf12ac42f4859850e216242bc06b10ad213e01d884e989307a462448878946221a646c1a902b132060da904698fb04949614c7b8c7a4a2a63cc5ff244931ce14f920698cf0d847944c65837240d2630c1ad21f920d6079883498b30a5c76c4c5788da0ee42804c558b921c1a629c0d901b608ec01a846c98a3131428c8da0989b077c11042579da6095a625c2cb061d31261798224988b077c1124c3fa2fa1b5261ed2e5042930ee35285f6987303e43834c37872e4842614c2c506853096261907a8e0f4b943834c2383b24a7a609c34b069e28225f1ce731cfa18b470e4bcb97962f8c323864517c12f8e5e58c150c962faa5e5c63d0c8218fc5f148a98c1a22a24abc6cb0d9210624a8c645244a16842c38be69293183430386111825251621484cc927f198432e8bc6927b1b242c785f092732a943028a9e92530d1c12d8f1a91d32a74454c611159d226e2ff860d0c162f2a449cbc524462efa404c03b101103fe0ea82890421013e07f804e911b0784104488b8b2e00da43fc6af10fd22261db90da910f0eb4238845e91031764958487d83ce3c7a404c0f323fe01e2400c10708b11f76026842d0b3a0f3a33bc1251ead19d633a80ed0ced1dde148822283f3075410881f90abb1dd43bd450f83921e340e34439821211621fbc64b0b3d04763588585252e1b4208dc585100e20144098ec70b3e170437b40638c963b5a014c5c92579006e037806d00c6157408e841f01c6035403880290036046c1fb8c631aa6251497181c9087231b41c5839f03024b8463290d718c21bc47aa85ad10fa30da1fbc06f083e039c06a8029003610a421583f709e210e46d983f3128a25421fbc41f01ce035427b83f7087212544ab43f7883e039c06a84f7083e10ac214806f01c6035403884391b0236cc67d90d725c607243718d431af20e2c0c08f551b1d046e2be806f00da018c2ae811d083e10e42878c6d25c21b8c1fb811a8bf31ccc3bb81f68237046c08e855d00c610e4287806f00da31b497086e3083e04b437887011e2a0c842d882c305c5143e20f811d00c610e4037855d023600f4214842b1b661b8c03780711b0200a400d90d70afe35e40ea8d431b1e03e413e86f10b5a0fcc30f846f092a16fc67d82131faa02a221cc06f127210942148da480c7046c03182b885db064405c42b9825a1402031c11b0bf2157415c86e30bfa018c1e284390fba214479c88dc8573018c20f855d023a046c15c81610a1e0bb420f807100da354c64485c511950bb60b0841f1002143c08a806d0b7e202437882ed127e332c25583b1110214ac2bb8cbb199d2206038806d1912)) (q (ReplayFast.packedGroup 6 0x452e161914aa79347041ac93c8a4d3129c0d29268a80b206c43854039b3e3e8463c540186323cca9ffc34f105149be354834f0a9a49ba9fec319223d4fee030938aa37b121c8de53f9953e2a8432d8aa2a7ef01bc1a28125006d4fd62e485c31cd930e613e8c38a7e7191c55753f18c7a190455847198d761c647944f7d834e026c0878f7ca7df069c0bf53ed8caa0ad2836c0fd20d93da60d58f68a03b019480e53eb8bc244523eec4710fb941be085806d037241ba9f4c09d052e03ba9f3c4ab07620ff29f2c43b21c94f8e1ce86f0a18f068c86353e181f201f29efc7cd079d4f7635c87191f8d4f6e7ad8218a7b34b3c9bd53d78d460d0a9eac54910514f4e25981d51eed4f4600d891ea79f109474b53cd8036154c48f53cb8d4a1a8418951f5a3ea01f29e4c2a3074d4b1e14d81ed258d4d7e2f6935e9a9b12946a64d438502350a750c54f1d414f1e05a9156a67b18fc99e53178c7e4c5a949c63f2525469632891a4815303d40544ca9888632a2648c54919214eae32993aaa48f047c646420f80d2083a08dc6b70235240635589009eeb019c7ba4f8f8b92491c7c782169eef17247bb8028a78b10bc020807aa3371aac8cd51c78ad2471c37d53c380a2021a9e0c6b30da14efe16482dea77b043c7df53bb83e6168a8c5d18b0da14ee614a9234a76f026404f849ca76b055418953b38d4604aa9d8c59107be16d29d7c5eb0d4d4eb636485f6a6bb0fc49ae4f1f8a923c7a9d5c59303fa16da711c0d91c453f4e28f913087233f4c1c850278aa6409a9bac20726e94ea616191eca74f157c2a153a587be14029d1c1ab21a6073a9d0c64f09a21524489538b813e4e2a9cfc1b906854e7625d8562a73704340e75399826605d40cb53978bea4d1477d539582ea150a961d34525854e4e02a8084a617035c9855391835e056265dc04719754e3e0f0823ea71b0b1416f538b877200da9c4c11502953a862568ea0a70f0a6412053858c5a08c29c1c313061e06d40ac5381853a088a966d2cd0a894dfe262841682df05bc0d4812aa6fb1aa4937537b86960d7c1c7537985864a52808c34d1f81391623484969c8340441864c9b993639042128e44a6ef05d49bb92dd0a894dde2a0854308da05d478153759dbe4da49ba4b2f8d924d943534b25964a2cba9bac13305bd4dce5c1855316f94dc601e807aa6c30edc9b44a5da6c2297452f4ea99d52248c759536f884e10cc652536d8a363bfa9b5c133006d4da616382c9006d4d761ef935ca6cb0b349b25367807e07e29b2c2cf006d4d8e25d84f0a6c30d841b48a72917b006c45e535f853e088a765c6af1d950ba635782e89ad701a46b5535d82764d5a9adc1ad25552cbe5b18369165d4d661af834b0df63f641995357a51a0b8c1638036a6ab04ec172535385ca0b8c1618320a6a302d424d4b2386be2c8a9a7c6cd0d4d2c961b0835f16494d36362934a8247048c35353338d5e4cca9a5c2cf061d4d260d68562927324e4551518f89a6463a878c37321e14d1e357913aa68b1b1c2f94b2d9b4a31a42148da293232cb44c8814517314a462c39290a6870944404534181b2035c1c3533f876e106299ec5870c614cee3018c1ea673183c3058aa2a43b0b1409d921ca66f1b242f94e0f8cb6383a748c8131d214cd619082dca6671ae435d8b42a6634b3c37c50478dd60d848238c7aa65f1f8c3fb4c5782ee467c2a284c10276315a8a9c1770d5e454a78fc6a91e3d4cb63458f4e98af14040cb848b18ad4cae36386a7111716544455329a47600da993c17706854c961ed8500a64701841f9803504114c8635c814518ce3f267e48512902b197440a47218d5e1c82934c27f01fa3d427e6cfc71f9a21ba76ac63f1da940d603090cc8e731ce426f48158c16092e32686ab049620a44229035107620843478245262d092e40a883b10262094934824b262d226613d8898a63b03f434282811e9d3b563688ed524d1487619082dea15f0d44857921ca4e30c847824839a4e220e28a5c31b263920661b0865d22951f7e3ef8818a393472437d531f85a6489298ec13b05bd2c4626a8912902b161c3478247049e205498b4b0f961e18f4321863f16214c6e35c865d23921bda98ccdd5262f161c31952e782ee0b149738c289e2313a478850a980e642a295dc17725752f8682f83f295f32be45f053158d5640d2989c29f25514c4606d8562a61f06ac1c34ecb9d961b52986c71b0f814c2e07584f0a60f0d64980c22b23053b3622e8ecca50b197494252fb904a3b1c8ea52f986363cca97bc5531d1d4bce969805b032d4ba617a8340a5cf06ac8dfc347237e0d0a970c2a50d1d40e64149038a5bb130423652db8a9e467a96cc1e1253d4b5e2c785b8a5a7065c08080baa3d7163c8f55217a42e1b423bec77d06dd4b362608562a4b7026404f80d301c2496a965c2d106814b0e20a85f4a10b0a24175816101f2421295ec159061949b6354926ca5774aac0d58342868b0d0c1a2809d05a14ae604d809d06890b4616882d3006d44ce04d9132a3f7025c8fd52ab832e04040e7529f851e08ea94bc3b908d92bf632e92f695f72bec32086430c7a2bf2945c4d509a22f328eac58b0cd2475491e4bed97da19043218afe97db2c6c3278beca50b485479c52798bee17cc933c4c708293ade3288eb6a4c3197431886970df1) (q (ReplayFast.packedGroup 6 0x337482b848319d2457c2228c349abb3d846ae8ce69ec306940ce8cf11e6b14fc66d4d5d99de1e7467583bd00e6170c066819924b209f46ae8cdb0336067c66c8cf10a4a509c0ac815d003e0b9c59782170f06500c3fd846f20d9357629f8cf10346336433bc67719c9350e67785bf04fa207482684a50952129c6758cf509ce33c240ec001001e3d82273c5bf035a131403985ed0bb2337c679827d24b2139c8b280ef19de041c61a84331a7633b440e946c9a77025c251904c903b102c2628c9889cf176467985ed19be09f42df829b19c202540ec8c771e121e0c3fd84e7213233bc251946d19d9139e0d684c5083e102c2b185650af233bc34584a309ce33b423790568557066425282ab07fe3e443fc906d08de4b7429f803319b606740cd8ce719b20ed61838156855706641d483ab25ba33a4244853f19b606740cd8ce719b20a749f18307070d091e9a08ce480230eac674801107521e7467982810d0a03f4252806b0e8a1d0c81287fb0f723fd423784e5048e19cc2df85c919be357466e91e71ec63382123c54907620eac1da8017002203f4252806b184e190424087ed0fe220844208637048e0aac1a588988f3b1e746a1879d0b82109c140868501fa12940358c2705520d4440e83ff0fb23e4440f88330ff2185430b8d3b283641b4272854923362114436882122fe3e5c1b185591e692076342828101fa1e7415483510b82109c252806b0022207420187d91f22207c41987f91f2e185ca0d906d09ca0d8c2ac85491f4520760088685050203f43ce82a906a2170421384a500d6309c40e87f910623e5c83684e5283649ca40ec3ab19d2005c0038685050203f43ce82a90486170421387271f66207403e82130c2a30d466f859b00aa41f466e824510fa3382939c5490aaa49ca3cec5c1084e1a1407e84a50f321e747c887fb23ca100c83684e507520ec42a9846f19da4b74678534183321e1c092815d19b606746738397268230daa5ec52529771bd467845d78bae1742a5cc61b0ca604faa5bc43f110152d628f86a69ad352d46b4847519dd52d623d847119d952ce13f901ca16f03ec85b940ca96304547ba54af88e2503431687f70fc61182a06c471281952b6145904c90ef0d4c2a58876a95705ec614491386a6244aa54c01507f9529e1a381b10681529692c80ee82ff04a40bf4ea384460c5a085c10b27853306214842119810426084808a999f333c2158ea29623152458854a389aa15c275fc65129451e8e76187a31d7d528e1f593b6a9431bb4a4fc7c526f517c635186a50be1486632492189aa305846a844cd8bfa10ac266549b81be0374a4d50f5813a026c87a49138a96244a61dc6a31875527666e859d19d1526e1c290bf813a026c85f506190ae418467d43ef8ca20fbaa4cc6a305b9525e32885b4a92b19042a68828a92700cca1ac545286a1502791d4930e06158c3628f22a9271b0c3815227815a195413a8277046e04449138036a923523c11b92caa91f00dc0be8344a91b0f6c2349156a91709d4081c1030171522631e926ca6630d7c998937aa90f0d542a58828a8e31974a38548588ba4cf2a41c1150346052a0a6c1150299520611a8340a4431914910547f82ee444a831d06327cd51f63e887c8a8f712446b9493581ee4f9c2398934a8f306849c4547781f64f12a3ac1e127f5462e35a918aa8e7055c018822881a303f4068477d85120bac3be8216a68b1b2418b4fd5a68a3f542058628a8e31aec1b4834f11e53e868e08fa11129485e2c5865b0c0a485aa37c22103d20b72a36c5191df551ae0f98f0486031a9c2fd8f3d060151a611b8346a19f00848674301853a0c04110546780ae02faa32cfcf1e860b1c16e53098ca6080c98445b78ca616daa31c10703914ee626493b8a73f06cc9cf4e0f8c0e383aa30c06500ce01ac635500381f21a2ca164fc9a00a400a37dc6b91f921bea95ac3ad08c24ad41e7545f8cba18caa2ec4c91f7907d63bd877503e9516e32885bca8b304842a1545788d20f0a7c2c5c505123e126e0c0950126370262ac4b318a951561cf8752a8a703cc03e46f985360902349c63d0d26208c31892610d2a21a2349c87110821a4c37c43f787920fdaa28c023010d513e3008acf15b617fc56a46018c022b343028ac88c0318043058ad28bf3011412885f901515136113822305fa3cf2a25c02f07e5512601d80a4a88f04640a55445823205aaa21c1ed047151066b684291acd50e62419438a87f07b47905005a00a0a9aa1ec43b111150ee01d807aa87312dc94b543782fe50c600f943086630b041985435836605faa19c09501263402068c28101a13e0e0eb82451f0550c601983f2a85f025413d82451ea150b613d82ac83a301540e8513f821644faa15c1e7052e0882a14c1a925554e460929390a84f12fc1de841ca84b41f4a11c2c30632017416f54218b864afc3c188030c29507e8b783ff283b004400b8f08a83719243218672a8330ee496e4569896a12a42b454178d1a221c99e54158dde09c2332c6650aae1bdaa09c11f02b550460da815ca81f43c48c19051074d42b635890aca81b128c270540b8a9649caa04c2c50d4d3fc62ca84110bed1a5e35586d30d2e3fc2a03c13b1e65500e2a1854507824b7287ec35321f93a4632e8e911129399e33091cb2806204c1ac883b1ccd) (ReplayFast.packedGroup 6 0x30d422b8f85186a439e06b808aa03706a466c4f859f0a33cc07580d72a193abe12d8eae9f0b20cc66f930b035233640d68cf10356339c7c2901b19d53e1617585c50856142c7c2801721cd548614495249f470a2c7d1551d83da0902985c0eb01ae06b467884ad19da4c2c20f84310a0e33a2985c0c3035a33c42588ceb2a3a1c8c2568ced00fa01042208ce91df6120c295930aaa3b3dac3af80cf1066337ca8e85bf18ee084c10b8ce103a6004ca908cd905d654960d58ce6aa47110477d5521833203a40d78cdb0482547e191816caa3b3edc2568ced2a3711048dd55178866545aa88c0f923ef184c61a48038502200a419d1f7298220caa2ad4ad19cd4d7e2f08222a3ef47dc925d51119e947de66c80e928aa08849af82e719d6184c61a8ce5034e06b40d58cdb23ee33c4673924b218d51560ef81e719c207a406b81a70356336c1a48ce719ca0caca2a9514aa3310cc07d9517894e4072a8acce119ba338c13782451491492e3a887591f361f6ca8a81d303be079c66e8ce1045e090c122924b19c55456111935f0b7e176c6758cf3096210aca875513896612d425484af19d633c46778ced088251b2a88c1ab19ce06b4a5d550f8a16100aa86c455202d20ce0748833044143a6a15809519c142ae12d82b690071a0c15647b985ce0882222c07324b203bc8fc8279053a0a4c6708cdf19c602540ec90ab042603e4964878310061ee421990e919de18b42228cecaa170a2c25084c5097212fc6788cef19da10cc07d8d3b0ab213921dac031036a0ed2a84c0fb2039541e263841caa0b043467154bfa4b254146739507297e3382a82c27f051a5412a83c27b050e54166718cf5022212f48204c3d8856171461e550388525322a80c10d20fd53fe25183ad08c1530ea5d8cf4a93b1bd4673542199ba5274a104613900233cc083913f01163bd4677844919ba33ac30994c2a9fb44c420b54fb883e10c420b83b719d142ae92c85c50b8633ac8558cf4a9f316fca7b8cef053e33d407680e90dea23ec67854f7852e338404a829119c60a7c67a806704f203f425486850e8a3fb43dc87610ce618b437a8ced19e214fc66d91f729eb0cac0b654f399ea1bd4a78c51919e153be0d0806705d63aac7cb8fb11f66004c10c4eab801a003c75554ed812a076496454eb84321d549534e278d0a389aa74c26f048a2932a73ccd90eeb0c1c67341f783ee041c61a41f783ae07cc2f68ceb0bb633cc2df80f101b600fc215807d22d61c943958ced021a1dd43cd8ce304f609140fb82a9293a1a2c1dc8cef090611b2a72c1d70506084aa71d0c519e940ee81d8562a143055c66c4fc984f609147e490a11fb95386281850b1dcd53360d1819f29993af63e894ad1d9e3af467585bf0bb6100c2158cf2a9bf110467754dd99ca3dbc66e54db885215cc67754d9812a0a147cb54d78186033425284a3094e12a46758ced19e233d404f94272772139c671505584fa0a0c671905519c13b8e1de8ee2a3e3417c8f854d58342534e67282fb19b153460928ff2a99f10846748055083e0212a59c1d504fa03f426484c319e233b404b84a500d65314a5987d91f223d6c7cb82110346067c17394cd99b2456c66d54b387622004a39c3ff0b8a33ca8cad4c500d6338c07e803f00fa1c8c3e88f6b232a337c13e81d52446084467a82e70992130c6788ced248a4f9c0d1819f0a0633648ef8cdaa32b531467180fd007e01f439687fb0e561e6c39187d1094246542df94cb19ea13242618cf119da025c9f385030a163364a399391060e336c673819d2965532e67180fd05021a147b182a9048a33828cac4a101fa40a467684c319ea1a14008c01109c945b6083920f186a531401f94c8a2cf0e546724ee782be3362419c1df03d20b8a3eec39f19c9184e1d594c5094a49643098ee70b3a338c07e868b22ce171466f829f10660ff48b684c319da50348ca87dca2db041c036907f01de33640d6916c9067167402683ab0fa61f2c3ee8ced0fb61cb43ec881f298a532461a86131dce130c671868b10661852a64c0fb00f920ce2e08cf50b8a337c14f80710fb61cb47c89259094a01ac07e915f106630d408380ef033206ac7cb827f19cd459e8b383fe9dcf33943098295020e3b9a309cef119d20eaca628cf50f3a17048f2868119c61f6478b881f293a184c3678ce5073e4d4aa63c0fd0d161392a62c429084230d4a61cef119d120ce2df809719da0254670879d184a33d2418c24505511f86a0d8cdf03be03f43f087f510623e4441984b300d610a427280110b7e3d8c9288ce1053a494c67381a119b20894a60c2fb19c9004621484b3106e40a4201801119da15541558cf0a2cf459c30a54bfa85652b617a8ce498ff025463f541b8f3a33cc9118089811230d2939c0170051488e07e828b20df10a462a4fb7835a33c27b0c48319d1200e06085c318ee1e0c3dc88030c5a3d84676480386b21a0c2e1925904fa43a425484b519de33c40dc9223000a0764670829920de30d4401807d042e1cac173879b1f6e0e1a911c6830b8609f410988038f06200c39086169e271a0c2e19099012a024c0078ce119b63c4c19e8299048608f284cc27d00d23c247a781d303b2090c9118ce09f47170c40e94ac9ec306646ae84cb241e111625f80730b8647e467081d918ee3c4c7b582450e46))))) (q (q (q (ReplayFast.packedGroup 6 0x119420f852121d51196826901d1f4616fc0208cf3222a33a2196d511018e00cc00f8031065a12a425984af20aa33bc6758ced0b7e149486d93e51dc6086420f8ce9186a33cc341915f28421cac3cd881f055240bc30a432daa2247dc193812519b6024c06381f701da00cc419832d19d6172477582e721850cb6292841d082a16fc20f904c864f07dc07680d9024a336c09380c70066009401580c1019a067c0ce8cf119ce3bdc3098c9d053a33d461a8ce319be0c9c6758c552446107c21294db19de33a49b184830a890c9e41984450a4a33cc783841c83ef049466d812700660094015883303ee337c19380ef065a33d42328ced0b8e33ac087950119c6172c0cf8cf10a4a107420a841f1aba3c1c67945cb80560094419832701de483c1968cf52a02338c34284a901e23c3467381f719be049466d80932132171c675846519da16fc29094268b8f0cb467a802b004a20cc19380ef03ee337c06380f10c26483ca628c551869119622e81250a890cb633d8327824a0c9c67584c5097e151a193d34119de07dc66f92731e2233840ec84a100d2049466d8093018e044c613947319ea13242618cf119da067ca6283b10e823e5c3a28f090eca3e443f585c70b9633ec0b593e708ca117c193832d0a0a18ac76e547383b212840928cdb018e007c01485c90f0631fc3ed819f28e633c41d884c119d94d069398f1119c2128406d8f0d19ce07dc66f812519b6031c01584b9212e12ec6758cf519e217240cf8c7ea4e73c34673883328a233bc3098c3501f2338c1cd8fac9e233c346738f1119ca0bdc9a04f11894207dc66f8069024a336c04980c7003e1d043a18f970eca3d6c7c88f1119ea533c25f84b719d633bc2e4927328e7128406d83ff106e51caa67c12519b6024c06384a103ee337c03487410eca3c4467a8f971f22036c089801f006233b4120832319f633c426284bb19d633bc2e483b120520ffca39cc35083e021a788c113006213246788c8119f53c367888765024a336c1ac812700623c349d7c19d022653d2963c5252a0d3c460938f11024a336c0ce8093018e07dc66f8069229e1d04250877f06b200c433e85bf18ee3c328a7c025005620cc078945101de12f46774f11804a00ac4198cf51e2203c4a2880ef19de12eca5d4f0d9e1a338282ac127024a12d425984af19e233ac6768f19284d3c4667a812519b606741ac81f719be01a40498127018e044c0188f0d19c20764195914f046618b46768f1120aa1d02788c127024a00cc012802b1066128425a84a9096611b46788cef19d63c4478c90daa29f044c3c590558eca05b2786c343048107dea6081f68bdf179c2f786a699030c8c12040c9819233d425985bf012620cc0ae86c70d4e1754679842b048e1c3a185c031044507de0188220818f031c13c80310442031c0fb8cf5051a5152183c30b02a107de0638279022600c40fb84bd098e13242618cef19d633c46768c8104520b9ca62830719b2142c863830b9e1a4f9a183c031018e09e46408229024a0c2c1838ce7258e5482640c0c70066007c012802b19020b440644c8183ee16fc2618ced099233c42638ceb018e09e4089803110660904670828519ce0e2464082e7125334f466c41f7818e09e4012802b006220cc0778929048233841428ce7044607dca6e4929805609e401280c70066007c01882d1044603262f293ae818f09e466f828b19ea19ec66f828319c209e40188241051633d42618ced098e33ac1d884c919e2009482a8cef0506338413e8ce30512339c06780c9018e044c019801f00560c8c168833d19b633ec3b187691f221fac4438ce9125233740ea870d007e30d48a794cf28e541561458cf5106612f482a552d834a4d0417b8ce68cef068c0cf81a519b2336c33b8ce6aa5720cc0ac43b582b233620f4c3b503d207aca5a43b5806a1074a139507083213146768cf5012e54ac66f844703ce338414381df19ba33c4a288cf3089230d401f95170346069466c83b519cd54ae0e9844719e61a048fb950b8b860a2c10987830ff6542a10cc44321b5009e0188833214216fc0138cdf052217bc9544027aa5600b401388330432025404b8ce119da0a3c25f906684330a2c03384a928a2074c4198f971f6608641758ce519ce0a4c43d552b805a009c0d181a119e2339c2628c9ca4770b3491d5529895212cc2578cef19d633b404f883eaa430a14670538589520a347cb455f99ce0694678810d19ce068466c819d19b60494419839f02b2157c0e7524b896617241ff4eaf851e3aba7dbc5bf1f6d439e419887a9f7f0a547df4f9588423e5280dc28727093ede2e48f6319bd3e1604a82451e9d216e28c84149067406c4198f8519de216c67580eb085e10cc6748cf3222a176492548339f0a33bc41984a71f6d406e61a885b19d6112487348339f0a33bca28901b1066337c0cc8613034e06ac61a8cdb19ce024c144904ca8a303ec8fb501b8b7e216c675901b186a112442d8ceb01d6035ca288416a03716fc42d8ceb033203aca90901b082e46ec1db8ced19d2025c020901caa4320cca908cdea03716fc42d8ceb1066337c0cc80eb01d2111c6798fa30cf233d242dc85b2035549e21090eeaa4b407c670530b88b233ca42dcf8519de12944198cdf0c26069c0d681ab186a336c6788ce701f6142c42d4f859f0a) (ReplayFast.packedGroup 6 0x33640638033064e337c1758ce719ca178c06081a3033605046788cdb098a0e5c8ec8ce103b2084c7b587230102107c42d45e381923364043832719be33941758ce718e6156c2df82e7018e20cc2f685e310f6338a2f1c0c919b2021c67282eb19ce0e5c2ad8e5d0bc617a40638c730b7e032466c808705d6339c2f682e70066007c012802b006220cc6ae4e5d818e5444639855b0b7e032466c808705d6339c2f68cf51e2633cc2ad85dd0ba6021c1738033003e00940158031106639741c445ed85260a646718ce12a2231fa193cc730ab6021c17380c919b2019c01885ed0bc23f3ca15822119ea33cc6718ce1053a1a0ca888ce703420c9c929835b0f3650b276ec449003e0212639c55b010e0b9c0648cd90066007c012802b006220cca898ce519ea31cc2f485e319be0bac67382a1072e357672e837e986f339c8fc8ce08c57032466c8025005620cc61b455b806618ac20b855b29bd30de838811119ce41041758cde8ab700cc315841d0ab653c23dac68529c51e0602090b70eaf14fc676455ba8a200cc3158417019233640d184a70ab6112461a455b806618ac20b841f010e0b9c0648cd9018e20cc21e8ce519d201043ab8cdf05d6156c6738cf5203a0e5c8f782a1012a0dfc0958767867a33823abc031044918ae04382e701923364019803101da036c25084c50972131c1148cf119de33d466f81a328a20bac6738ce50ab630dc20c455b883e112461a8fa308cb111c67940878192336403380c7022600cc23284a1098a12fc25c84c719e233b46778cf50346025ca2887451f621fec28180870832107c21e844719d233cc340940c810f11942628cf10192336425081a3097233bca288113018e12fc67680971f62019c3a287fb0e863d6c2638cf501b6007c2df8409010e30d42ad8cf30bc2085c66f455b88661a0482744658ab633bc232920f202d156e0198465082a53c4a28803308ca105c2df84150a06032466c80c70226068c2538fb101263aac66d8cdf025217ba232c62b1e161ca42248c350eae337c2ad8ce3087a111c2328ce88b974fac679455b806220cc2e582910ab51d5e2248c350c563c2c39487571eb6107c06387550ece338c06185ca8ecf107c06387418e8201f23aad3e10e830014108462b883e032466c803310661d046738755018203340d1819b19e2336c3098129186a18ac66f8519083a1d9c89c8cef241e33d4221844519e51d9e2e58ce3018e00cc419841d0b7e44e410b8cf50f061a143fd903a8c570a7431547558e82339c20f80c919b2031c0898033004a00ac0a885030892107461a85bf1b4211042238ce519d233bc6798c9d00825144a6b8ce30cde1a2c66f901d05ea24123a0c41f019233640638113004a068494e8503089230d46d08441088e33a46778cf329ae0104a2885cb19c61a2c46c901c8cdf207477545cb8192336403380c7022600cc337829105260a3c66f8ce719c2068404a85cb1f2e51446778441082a105c28185bf253a19fe3aa8c228cdf0094015883320cd18ae0648cd90062066c66d81290bde088a2add52919ea17b41114527852200c43dc4327819233640d0809500ce031c0898033064e336c2ad8ced0a4e337c17586150b961ed47cb836f094612b41c58cef19e205d463045278a4e185626284c72985149e1938cdb025217bc2ad8ced012a00cc018841d082e149c281841f095e185467a82e718e5156e1938cdb025202540198031097e156c66f85ef083a105c2938503083e0d2430ac0c919b2031c089929d0ea23c2c7cd87290c2630d430a8233000a01f230ac66f0cfe33d22adc4bf064e336c0648cd90342025403380c7022600cc17585cb1f2e14fc7a98cf10efe156c785929c8b973dec7d981512172308a193c0c919b20684089832702d9149e0648cd90342031c0898033006210742818fb106930b9c1124327819233640d0809500ce031c3b187651ef61d040fb8cdf06920c9a232d15f19e50d2614f951319e90c9e25080c919b200cc012802b006220cc07783270bda33d4254920e864f08a420e82e70a064a9a0fbc7631f660764093c2eb042103260198125019233d4232812719d64b1c2a1412783ee032467a829f19be172c14d8ce11ea60b9c419815d03ee032467a829f19be172c14d8ce103b2031c00f829519c6084c2e28cf300d2049466d82a119ce0caca88812706920c9c0498113006254540b687670eca3fd43a0822f0962090c67882090a4e438a2e5c1f7019233d40928cdb0542339c14d8ce106560c9c08985c7865a1dea232c1f7019233d414f8cdf053633840ec82a119ce049466d80c70b7e4ebc3c08212819307dc0648ce3051e0a446708cdf08ca1dec2e385bf18ed171e232877b03ee0324671829119be0a3c67081d90b8e00a467545c783ee032467181250526339c09380ed0066107478c94ba88cb049466d81f70192338c1498ce7051e3384195832702260cb63b0816c819307dc0768127006600c41968cdf019233ac2f7841d02aa0892064c32d19be54442328c3519ca049466d8127018e00c417d80c9044911960fb80d922110cb6a88832d19e212d423291f683bb54442e481dd1dea3372232c32700d2049466d8093018e3e5c7c887431eb620cc2328ceb0b9200a4775801705ce1014281815c88cb0c9c0928cdb0126031c0fb80ed1066)) (q (ReplayFast.packedGroup 6 0x336c0ee8cf10a7e33b4044830b19be021c67580c919b2031c2e494ef249e339c316829919c103fe076808903ba33c40648cd902260304a28951119de338c3158295051e054467a8ce10ea21f8c1a440898616337c0ee8cf1010e33ac04494512a2208946778ce301da18ac14a828f19ea33842e48c23260a0d22044c08719d6032466c85030616337c0ee8cf1004a00ac04481a119ce184c2bb867f186a33d407f916519de488c671923507364aba07fc0ed193102262f6830b19be03fc173808919ce021c67581dd19e20dbc1858cdf0052336c0648cd900ce031c0188c7f1e1233840ea833d23ae476466e922b04860e2c7a88ce286df16fc2e494e281ff0774678836f0bc633d429384c920021792044c08719d6032466c830b19be019c06382eb06de149c7cb87271f6617942e283f919e603fc3a0808919b91796063830b1dd6337a2f1c30b19be021c67580c70b9217b4775436f83ba33c40148cdb0bca0c2c66f80c919b2019c0638f971f660dbc67a829b1ea633821b7c08719d6031c2e482168617077467880c919b2019c063830b052e0a74148829f19c2339c6718cf5012a0684a8887450fd60d260148cdb010e33ac29f885f19d90c2e1b78349010e33ac0648cd9022600c43098c3508520c2c2df84030fae3c2c11082e7253a51521b7c34903ba33c40148cdb010e33ac0648cd9018e00c41b781430c2630d429f8ced0bc61c5a1b7d1f7019233640ee8cf1044a031c08980310bda1cfc0d08ce700620dba33fc4c9193117b60ee8cf10052336c2f2c0970ead171e2b284de869307746788025005645946774225804a00ac41980f128a203bc25d8cee83bb00c40ee8cdf044a0a743dc81dd19be089414e80c919b2068c0438ceb0a1600a466d80c702260d247d8809519c20cf46bb434980620d22112c1dd19be00c467382250b8e5444671829106930d242f1c5bf0445171e673808719d6044c0648cd9044a431c7bd81dd19be068c2858067018e3ec4a6c8ce1052e149a112c1dd19be0b9c0648cd90346021c2a78031044a088439b94f883bb032466c81dd05d6179467341dd83ba338c0438ceb0b8e33d42e485e3019233640d1850b018e044c1a48eab1f6117960ee8ce3010e33ac2e38cf50b92178c41982e710f633922f1c08719d6032466c8113051e0a4c6708ce705d619fc86345c783ba338c0648cd90346021c675850b0052336c063811310660a548a785271f620b9c1758ce7073604341bf8173038d149e0148cdb006202542938ce08ab717240b441ddaa22032466c81a3010e33ac285802919b6031c01881690b92171467a8cf303ba0254670829b0a4f05f412041dd8192336406381a319ca021c675850b02263ec417382eb19ce0e5c86e4169a2de50742024029805600a467181dd004a20cca88855b01de021c6758169064f1294907416982d2339c0148ce303ba20cca8880c919b2066c0498067018e044c7f68761064e0b9ca8f8388864f024c1938cdf019233640cd802919c6544429385bf018e3baa0b4c02919c60c9c66f80c919b20bac0b44029805233d4012802b10660a548a790670ab700a467a80c919b2066c049808719d6019c06384a10986132425e874519da33c467787db0b8d149e0148cf5019233640cd8093010e33ac03380c719c654442ad87450fb6149c26184c9097a33b46788cef0b8f0ec428594c507f9149e419802919ea077401580250a4d156e0ee802919ea009401588330942149e84680ee83ef4314678416983ba544401881f70bca05a46408ce083ef021c6758025005620cc2ad41dd805233d41938cdf019233640cd80c702260a8414d8ce719c20cac0fb816c80530c9c66f80c919b2066c0438ceb018e1724259802903ba338ca8885e305d617b467341dd8052021c675832719be032466c819b02260a3c1498ce119ce0cac17585c710b100a60438ceb064e337c2e480c919b2044c012802b1066149c01480f128a254441a480ef19de338c17584bb096e339c6728cf119da0e5485d90608053021c67584b3064e337c2e480c919b2066c0498067018e1d0c3a28f5b0fb6178c3bb8ce303ba00a461a8017000a10140a28f708eef032466c832719be178c67282eb19ce149c87345e3810e33ac25980c919b2066c0638093064e337c2e48eea8a4f021c67584b3064e337c2e480c919b2066c04980c705ce3bac1a4c08719d6032466c8113004a00ac41980f128a203bc67784bb096e33c469e8cec864f00c419383492a221ddc671434982ce0c9c29380310bc60a5c14e8ce119ce0d242f245e3864e0c2a293c08719d6032401884b319ea0a7c11482cf02550c9e0188327053a0dbea568220864f03240b393b300620c9ca28951119de338c7e7829122360b3c1cf8310864f339c1938cf30bb633d4293808719d612cc2f28ce102d20c8c6bb4169810e33ac0648cd90126066c08980c71f62142c67880670e861edc7f6876106de178c0b445e5810e33ac0648cd90126066c08980c71f62142c67880670e861edc7f6876121f2426c2f1c181210d149e0438ceb19ea12cc0648cd90336024c03380c702260b9c2938ce32a2250ac7f68ce10ec253d22adc4a1094a483c07743278192021c0b385fd064e0a7c2f28033003e00940158031165e0882193c5f10255021e76e8c350ab616fc04382e70192) (q (ReplayFast.packedGroup 6 0xb9c1238cd886c733ac0648613186a33bc21b8ced20521f4c3f18465004e33cc419836310be33d23a9c43719da33ac67787530fbb3e7c66f47538192184c61a90290fa63e6c0ec82830e2e1d4c6728cf50abe406c1498ffa886f33ac67784a50c2630d4214945108ca032403280251066027c8208cdf086e19bc67082bb0ea633941498cf519ce157ca6c8f911f66100c42c85030f730b9c1758ee68cdf20cc96a9050886f1194419809f2082337c67580c9086e33d414a80ef00de3364a928617894a184c61a945100ca33941ca8ce70abe0baca6c8fb31845119607687dd057510de1458613186a51448374305a8563d0c13a40ffa24a3392072c39b19cd03260648cdf0b7e009c67980e50ea633d42e48ceb01fe46ec1828cef19523b948ab82b4860b03946bf802719e603943a98cf50192337c2e48ceb0b7e03fc8dd8ced0c2630d4670815119d2445407682ba82a318b426584af008210bc6b492b50b36188a072c0c919be16fc0138cf301ca441c15b8cf501da0a3c2e48ce119d6445467480ff0c46105c8dd83a919da05446778ca90ca212720a8c4af0c2630d4a28842f127e52ba07fc02708c903960138cf301ca03fc2238cea81ff032466f85bf01fd03960648cdf056216fc0728ceb01ff172433a8cf481cb16fc41980e5098a03fc2638cf481ff33c48b3949c81cb01cc077802f082d03262df8c26804f009c2df8c39004e496441985c30b8a33d467582952151009e01388cb004e01cc038806f0bfa30ec06486c9086e0c4a064cce5004e032407290e68193184c61a807119be01cc67580ff1066339c14485eb094a33940648cee804f0c1467a92590bfa184c61a88331006009c66f85f505161ee482880ef19c203fc149809518ee339c7d9861702a233640d082eb2a2619ba30bc613186a10c46748c512a263504678402790060c1467a92590bfa20cc82084a1004e33ac2f8861719de12dc25d94bf19da33c440f8f4319ba03fc43d481f8c2630d404b842b0e7e03fc38746178c2630d42159259004a514443d8cdd1e86077c36491f119d2141402087db0e5a5322013c4a1052249640128833107e103c209840919de185c01c8f03043a009a30bc613186a0a4492c8833107e33bc219868128a25324395872d103e1fec30b84e50d9e159429e4803900630e666f8c2785221cda494cf3d044521ee3098c35085600fc2508025106645ac03e8ced0e4613043e88cf10806543c42dd4d329c1200e1828cf50c2630d4419828b0f72414467080ff18ee3dac391880319d612cc2f548038c2630d4a7d8613186a01f40208ce9076e10f420b47b9851649643098c35106603b425080ff0bd633ac41f84c5097e33bc6788ced0d0210cc69d950b033e06940ec8cdb19ce338419e922b03aa33722f5c42b0e0d0c1692c8613186a20cc014829519de03bca2884a1098e130c2648ceb19da33c481480970fb23e447ad830522d600fc66e92550f72337a182c83324b200a46778613186a130c67684c719d640a43ed872d0fb23d6c7c88097099233c4250843328a20a543dc8cdf0bd653243098c35004a000c020803f19d233747a181df23e20b9c18289288f73184c61a88331a8230f467382e707360e1a3bac0370e830edc1de8ce919da10b4a06469f851e42aa317c51d19e117b6012952a8a133fcc6784505894a108485941dd99d6036c66f81dd19ba141467a92230f3a4c2c61a41dd84fa01aca2884a101b60094419941b19ea130c2648ced19e2025c1d894c503ba507c3a1880d1f2e17147ad87231f2233cc1fe94e105ce1d048a18c3483bb009441981a319b2184c0ee8c3527ce1f643ed8f5b0e5a17b43a04505854603b441994b3232a30d2194ccf5098633b42648cf1298a0ec404b81d300d6514425080251066309c10581df03ce3374670827b048a1edc7c287431f2e22643458ff51f22479c1fe83ff0c5e538428485050a161a7c66c83290ee91ede39f94cc8eef338c3459511098e12fc67a8ced0446077c0f38cdd241a338239fc1a3034a539a39bd44d19c907a60f4935e8c571314628862b0a324774674841d284e111c020802f19da33cc39b8ce30d1642da39bc83320c918ae20f843319e617848ee45ed85ce055a2f2c4cb2a22350a2f1ccf30bb233d2293c03f0502544462a807d19be1c8c038878510660a048f38c5519c24fa466f436f869233ca1b1c29f0bb6260a1a4c10f097a5432185c3b7296d089667281112236449432a82b683bb009441990ec82a3009441994bd02b103fea888ce328a233bc4198ce501930e7c7d640c78f8e031c42f8ce0818f0ec425787d11f6e0ffa044c42b23c9021e41980710e561e6c391806524b203bc820829f053a338c67a8ce72a2240841b18802805304447df4025810e33ac0148cdb004a12c4255875719e10096012802b1066077467880ff02a233d426480ef241e021c675830b19be5314015802502a233d40ee8cf12772338c3098c35187216fc0648cd9018e019c04480ff044a149c3ea81a1218a339a0a8c0ff03ba33c40a88ce30112032466c830b19be0894063808719d61724a77911919cd05460438ceb0616337c0ee8cf101fe0094015861322ca30d49118cee81ff02241858cdf03ba33c40148cdb0192336406381130a7e33b404b80ff02a233d41508ce7034240ca0a8c0ff0052) (ReplayFast.packedGroup 6 0x21c677868509520a5c6708095053a339c13c80df00e254443098c35004a20cc20f80e519ba077c0088ceb088e33cc0638cf10c5616fc205821f02be33640d094f6818f184c61a8065004a0694a8b880d00721fd43ba4011883e12a4a888613186a1e7467980110b7e311410d8613186a01042278ce880231e740088cf2810f000c0138087083e0a5c6708095053a339c14f8cf504f254443098c3503d21a0c6798443089a33ac67484b3008201f480e8723034a06740638cf10eae336a0f4c279053e33d414b8ce1053a339c0f4951110660ca41ae8795055a0e2c7d6435d812a54443098c3500ca1e143e3880d034a06741b58cf119b608cc29f801710c233b2194c279053e33d414b8ce1053a339c0f48613186a544425984af096a33ac6768cf1088610ec6798ce922be1c8c395879b055a0e2c630818121f63cd20f4c613186a544420f809500ca00943168ced287233a4020807d0e461cac3e8879b03d20aa4156822d19ca0e2c8408cd90342203425a8cf118c20c1e62b8a8083d3107c341865f0cb633cc22190b319d5039604a8065007e09140eb807d0e461cac3c2879b23ce3f7407282a706ba197c406408780060a5c670829f19ea009ca888613186a07a46798683010e33747d480e50c5a1e6467687272872457c6744087804e000c14f8cf503d233cc3418613186a01c401281df010e4fec67484311545021e0ef80270c2630d4001829719c20a7c67a827901da037c038802519da18b4043915f19d2018401b83b719d610ac55041e980060a5c670829f19ea009c0f48ceb0bc2417489391bb077e33b43168307188a4a546248ce4860f3384151830683d30ca40f4943919d907a6001829719c20a7c67a862d065207a407680270c2630d421b8cdd06c6149a21bc5b1188a4be431243298c2630d4674842503d2000c14b8ce1004e0a8c1948c4529d23372194c613186a33a4212804100060a7c67a84b3052e338404a829d19ce09e401395110c2630d410dd4d5203907a6001829f19ea12cc14b80ed01be01c401395110c2630d42df85df043607a4676866f19d201041d5842522d107a667a8ce10546184c61a862d1542109467481e9060f3374137824514ad07a60128ce501930b548f8400380e220cc0018cef1efe33b40f480c919d507a60018cef00e220cc25c94a48193000c67780711066032467884bb294903260018cef004e184c61a80251066032420f842b06de33d40f48281076212ac04b95110c2630d4032802510663e5c7c8830710ae216c20243078502544404b8613186a01943a287eb20421e544198229850215f47d6838b055a196c277846f08c103262558097000633bc03880272a22184c61a80c906de33d414087b70e1e40742df803f24a233720f4c73f03464282064c0270c2630d4419925901de12f467a85c1050219dc435400380e2009c1518613186a20cc0648cf324b210cc07781e90eee33ac3ce8cf506521324261822919e233b4173873f29a6142c18393e700061f6c396950283d3184c61a8cf30866009c34581e919d6102455141e98b7e12843098c350866009c345951110661e7467a84c319da40a43ec8f910f361fe4a638565039e0e2c80182af19c2090c43e40c9804e032467581e90b7e176c67a828100231a1400895110c2630d4a818039000e010401f883719d233743ec85b103be1e6c10482430551004634284a50c2630d421495110e461cb43e887fb002107a60648ceb004e0a8c3098c351066494466e803f2a061cac3cd94cb04460ca44c140e584f620c2064c5e103d1009e671802719e603940648cdf0522178439b428799ce03fe17590a0819303fc677945119c6039403980c91066339421b9051050e128426284bf098e33746788ced19ea075404b92bf05163d6c2af8f08886f339407f8cef28a2338c07280730192009c6798613186a01944198ce1012a0a0c63b8fb31eb6119421b80ef094213143a18cf10abf54b49528cd8886f338404f88cf086e33b2232cce1012a51443098c3500ca0a541498cf519ce157c9c244378bb233d431688d2850f1a7c6714225808210bc85b40ff99c620cc0138cf301ca12e41128cdf01fe01cc8288ce103b2110c27b836f19ea32a406482bb056a4fb4149824319ce0a1c3bd8f9b203608bc6768cdb19ea14fca5d4287856a539466e91b5040618a2112c2910bc2260a07fc02719e6039425c84430c2e0dbc67a883300e641446708287195211bc06481d9056e0a4c07f8ce7090a123c6768ce9095e18b41d684610fca1fa47d98ff5221e308a072c0c9004e33cc675846501ca0dbc67a843708aa13cc38b822508de12cc3098c35051e338407f8485091e33b4674862d084a118482983fe8e2f0ec41d58ced0cde33a230bc4f3211e13da21bc7dd004e33cc072846519d6184c61a861719da19bc674842519d6009c679846501ca185c676866f19d20eac1b7843719e919be22685068c2f33ac01380e506de33d4259846501920ec41b183ff0fa63e6c15d82b5051e090c67081d9203510de2598f7727a6076466e8eaf19c10d8e20f901681cb119467580c9106633bc21b8ced06c6338404e90512082337c337806f19b2184c61a86170e2e0a240724617834203921b1cceb0192184c61a8cef086e33b481487d91eb61d4c1b18cdf0506308c30b8717048f)))) (q (q (ReplayFast.packedGroup 6 0x338410682190e463dac7a9814712e90866106807919de00446758613186a009ca8880ff010233a420f8217876e1052106c0e5002233ac1068cd9034653c2106c01103bb148467540e580f233bc072801119d601cc013800319be09f43098c352a220094419820d19c207746748041085e03fc80e8723012e003c7b58ced042212fc17391f9050d07761068ce1013a03940088ceb00e6009c0018cdf04fa184c61a951100ca20cc1db81dd1f2e025c67684bf23f203bc673829b19ea085c2df94f3103a107c77d4217802233ac04b8ced097e000c66f9115119a170c67941dd841a338404e801119d601cc41981dd042e47e4077841519ce0a6ca7942179f66184c61a8065004e5444072800319be09f40088ceb097e33b404b8fed0ec2131467892450f2a01e467784c719ea1a14156838b01da08346708833042e339c1c3919705ce0c8c19e821119b6004c0b6421780221854675420d80f233bc072801119d6009c0018cdf04fa184c61a951100ca20cc04a81d918fe494c7cb85bf1fea1c9c07f8ce9076e07748dd92b1082e33b467a80ed0c5a0344119838b06be42f467341dd8c2630d403c8cef0e4e03fc6748011087a33aa07fc041085e532203cc0e5002233ac03980270006337c13e8613186a54440328833097201e41b7925901de0a6c670809501fe3e5c63f87270b7e457c7728ce881ff01e40088ceb00e612e4419925901de0a8410b4079802233ac25c80730c2630d4013800319be544441980ff042e47e467082190b7e3b94674804103ba1f943938fb300f205047a941dd841a004467584b9043216fc20b83a903ba33b467a883300e603fc10b91f919c218b4072905b08c108660ee8ced19ea004467584b9106601cc10680ff042e47e4670862d0006337c0728c770ef61f8c279846f08c503fe0ee8ced012e004467584b901ca01cc013800319be09f4a888833043231fc07f8c368433009c0018cdf04fa54440ee8ced012e184c61a806501ca1d143f58cf520421e540088ceb0972083441985bf082e0ea411440ff81ca009c0018cdf04fa544401288331dd60b9c07f421799ce12e441981a1034a3364678852511f50836008844119d507760088ceb2a36000c2df8d7100060044675802719ea077467380e519be09f4a888efb0a0653bc2908cd883bb004467583bd097203940398613186a009c0018cdf2a2220cc8fc844519c233cc2218219237616fca76852128da33640d18cf081cb12840088ceb01ca33c4253901919dd0396a898cf5019a004467580272a22314428c8ce901ca33bc22084e7246103963098c35019a004467580270006337c251842f19da1794a134087802233ac0128833258100460128833002203340724011804a20cc10682e721420774106801119ce184c61a80270006337c13e808719de07a4a8887071066068c6788ce529b64bc20a0c2e7004a20cc0a090a0841b07740438cef0c2630d401395110006337c13e81e90bd60dbc67a8707084a33a4679820d02863e3c67684b70cdd050e01288330a06050c1da420d8006337c0438cef03d2184c61a802704fa085c7b587230f061f6c0ee9511004a20cc03c8007080a140c0ac8cd9034633c40fbc4bb19310776012883301cb039487681dc83d317240f441dd81ca01bc0fb84ab096233b40ee8cf083ef021c67780270006337c13e951102d2156c0f4c5c506de33d20eec08719de12ec3098c3510663dfc0ee841f084a536c7b084f083bb021c67780270006337c13e8613186a544462a8cf506de0a6c2e28ce118ee1e0c7b587db0e46100400393e081cb021c67780270006337c13e8613186a544407285bf03ba33d41b785eb10d612c46768cf10a7e065c84441dd804e000c66f8cd9010e33bc13e9511106612cc2ad85030a1633c42b9939c81cb3364013800319be09f43098c352a2201940728cf50b9212cc2ad88cd1e123bac4068005028a0832072c08719de009c0018cdf04fa184c61a836f097a1714466886b10ce33b46788579184a338463b8f6b0e46457c674844b090613c2043c3f5004e000c66f827d0c2630d4a8888332446077421484a519ea1c1c2df808719c2027414d80ef00de3364072887902a301944068f97203a1f543918fb3000a02040a2821081cb06840a88ce6810f000c66f8613186a009c13e84a52a2210a438385bf244633d41fa81dd004a021c67382a101ca054466c91110136336c0cf850882a3068c0fb40e58006337c0ec8095094a184c61a8429004e09f4a888065004a20cc4068f970faa1c8c7d98503010208440a283b4810f000c66f81d9012a12943098c350852009c13e951100ca009441980871f2e1f547d985030f720842043c4a50c2630d421480270006337c13e80251066068466c801104221e0c7b5872327c2001c0ac8503225d00460d082468007009ca888613186a019401280710006037c13c829f052e0a7467a8ce119ce02540438cef09521a140a88ceb08521e740728cf319ba077c3f080110b7e177c33986f50c5a33946788ced01920aac7ca8ce88023009c001829f19ea021c677815119d61e7467980111f6a33920a8c011010e33bc001829719c20a7c67a80ed0c2630d40f493eb0bc233a48dd815119d907a60088003053e33d4013808719de1a143098c3519e6031e2198aa28023000c14f8cf5004e) (ReplayFast.packedGroup 6 0x1bb2114cf3902c61c74429421b963a2c3426a8afe8433027c260923284231bbc1d3420f9b2e35540b08ca6841b083475986831c91083634086851c99082e0d3946283d33c3c2b141e781d2088a0a3c09104f609247a7407180e2051a0eec6af0a020f1489d41698d921b1c8ef941127ad05461aa864f0146153476941438ca616ea0a0c3690582049e0a282ee81ff08b41608369069a0cba072d01106d2059c8d18720819f1a8c09d850105c603161e293ba816f0f8429e4087803e04cc9694081827a46748d74079840204f41714075a64a00da028c105016d009e32a9350804b1a94350830e8027129c0d2880c801f0a8491c400d80a24472003c4a701ee11cc0b587690eca1fac39a845f000e029a002c2911e86500415940039126332c44d8bd080030004001810d19c609fc673827b19c20a0467a827d19be033c0138cd90c2630d40028ceb001a1c8c75e85030a1619fc678400d80060434671800519d6000413f8ce704fa337c8b694dc800b000413f8ce704f633841408cf504fa337ca568ece8003000c06a8001000a33ac90794d7094e53c2002c327000500060028cdf0002000c06c883319ca0bd47b787fe800b000467283970c2630d4419800519ba075400180f101b2000400987231ed60844173800f0f0a03946718fc919c2084c0138cd9001a4764107819b19b5003e0028cdd03aa004c3918f6b04223394000800301e2184c61a8065028220341cb800e8027001466e81d50c2630d401f8001004e336400180f101b601f420f8ce5241e043407f95030866338c6748ceb19e602046d083b7222a140c2df8ebb259247bc7554005800603543098c35004a004c90780750e4603fc67480050f063ecc7ad87db00f2025404b8ce128ea33b203cc613186a000c0138cd9241e03fc67480f100ca3e5c952814319e2314467584292196540a002c003004e33643098c350026483c03a872301fe33a403080050fea0434671800119ca0e5c0788213042216fc1738141028a437403c8cf319d63c4c3458741087a4ac467a40058c2630d407f8ce900060354069802503a6001401b9503076e33aa03ac0010c2630d40138cd9002633941cb800301e201947b5800f101a05040cd8f5319b6338419e90d2801f0254049800f19c2336c448821080270004009839719c9004e0728ce30002009c66c800301b2184c61a8833001a004c0cd81a319b633c490780750e463dac0438ceb244633d463282e7070a3d4c3b340878006009c66c920f034633c40cd8cdb0002036c06a80d30c2630d40128081010e33a43c0868b0d0a178c3da408780c20edc01b81d31dfe084c29185bf21810206001802719b2483c0d18cf10c2630d42178c5119d101d6001802719b2483c0d18cf101e2184c61a93c5010233a4a628c5119d5004e0728ce3004e336400180f101b6184c61a8065101a3e5c7b88d6b0e463ecc00285030102084c20f83f90b7e106c675400d804e336400180f10c2630d404a8093018a338466d88911ec900060019505000603c43098c3500ca009c66c8ce7034200347cb8fb31ef6203439180db010e33a40008cdf05d64bfc7758755024e07742df80750026540c94e8ceb0a064302000c0010c2630d40a8803f19ba077c00180d904410546000802719b2339c0d08613186a019400180f1001a2034391808719d203649078c4d02a23372043c0030c2630d407f920e801b00040138cd919ce003466f82eb115d0036874800199ce000c0438cdf02d207a4674920f004a025467081e7012e33b400180d527f633740498cdb001a0004173802719b2036c0a887230e9e4a742818da119d6431c29f8cf082a3184c61a800301e2036c03e916d02a107a6001950502d2025c676809519c2000c907800301e2184c61a842f04161f44106872b0e5a1e6c3fd81e919e61a2c27082a908de090c62941e983ce000c06c8f6326be07a2106c61301fe30d2105c613186a1c8c8af8cf31ec633942ea86c905e61a9a0b4c02719b2068400180f10c2630d4032880d0e4607740b480ff19d107a667585bf0a090776907800282d3009c66c81a10c2630d4032800301e2203439180db01aa034c0128ce505e60bf40a38cdd007e45b480e815199d610cc2e5414783be47c2072c10d0005021e173802719b2339c0d0800301e2036c3098c35241e0434671808701ca33a46d08ceb08520544000800f22424f82072c04101fe10bc80e8723001e3dac1084087804e082c36582c3062d009e001810d0bda0774671808719be09f42f6850301ca1c8c3e88f6b004e051c0f48213002e10020a3c5ed0a06039439187d1004e338c0438cdf04fa3dac0128cef094a0ff400b821105ce1e1a013c0e50e46021c66f85ed0a06184c61a842919de07a428e802719e10396012883302ae338c0438cdf0bda140c173862f04fa184c61a80030962483ca6295030eaa001c897878280f3000c0788613186a01940b481e919de10a403c4087804a20cca60815680f31f540009502804f12c43e880030c2630d42018429241d00462df84028007004467580e50006131433b8cf08007039403c8cef002233ac039800319be009c3098c351066021c66c81a10336068c6738cdb19e247e404d8ef719c233d43428147028221942bb9068828f0044675800319be03940438cd90342339c419807323f2)) (q (ReplayFast.packedGroup 6 0xc16602855317ed0aa60ec828304610a9e6a88ca083eb05840fa429f93b6287c2a58bdc84cf024c81f417f83620cec0bf426188f211c4318422f9d863b2463d41e380ce01a46c241bb9cfa4fd46fe41858952389a094ce2b1a6e0924725400585be0b24799878703764e346aa8d9700ce04540028099020204a47198f3305ca0b7c02c874d221a078c12182610e0a386c6e6809504f6066c83a8ca7041e00f407c8185045e0cac6fc8221053e39e419687250ea23fb403d814b096612bc20f85031cd23bec738418581f200f413d8c311caa3d146fc81d91f4a1c8c392872b0f0a3d743cd8fdd046204bc15482a7069e18f40c2909c825300140dd826705c900161728d551a36010c6cb811503764e34002824305be0b249f78dcd030604a471980f5186d04a60dd938d000a0b7c16493ef1b9a3ccc1218d9704d2096c1828c3d1c3637e442d822f1ca900166aa8d1b0086365c08a81bb271a04a4719810d000a37e461e885b1caa45343a88f5d025e060c6e681a7187130f678b820e8253355468d80431b2e06ec9c682a30252078462c92291e4237e406c80e91caa0bac6228dcd0306314c61e81c90e020e9a629c11521923db2622c1bb1873454416f41299a3635540dd938d1c3630e40c18dcd27de04a416f4c3d9f76083a61cc24901ea35540218d97022a30de05287330e9604bc77a820e8e9b06ec02c91748e8f4e3479983808377314c0dd470582fe038c4449368878f0f5472241bb986e3554653803d05ca3ccc0c0938d1b2e083c08a83c7037604bc6e687470e9a1d3c3af87290e0a37e47f18fa51caa480c71947059e8a50ac72a90f91c350f1e6aa803d03020454097874d0e521d2c399874700ca0b7c35182e51e664e3404d81911a3602440798861014a029c1218c39187a38cc730922b1e860f1c70d87051bf106ee16f82c905ca3ccc0c08d550376055c6cb8115188a373404d81911a36010c097874b0e9a1ccc3948c53194e03cc43080a5048630f42804c539dea0b92622c2e5188a3bd46534c459aaa04541728f33030200f409787470e9a1d3c3af8729188a39547f190f91bf250ac70d4c45873638cc7d28f451bf130f60f1806109e2082473485b1085639da61cc11501ea010c09787470e961d3c39980a50492386c62c943f1bf2453472a4c3785be3ccc1648786986b0b242908c8c984f025413d8f96984b044427b4c2190f6414c9f345f38d461a942f94c1f983e2f943278b12983f19343258afe8c07192c52743f78c0616141fb4c1d904a52123d3c35b0f4d1a4626a869098230074a254b7586be4a6a594c4d712252ba65ba864b170927de1b08f2c93b715242a68a3285770aec13749d99caa38bc3428e5a93072d3431f8b52929325244d9863f13752526322863d13610a1614482851bd523f69f793a691f71a8ca8e48ef8d4a1a8c0f68d770df217ca469c3691f8d233e1b48f2891971924970465f8bfe197a194c6070651226e13e91f291271ae48b14891884e3302444c4692925220631e945e90fb12a4836481f8062207a43dc4ab25d5200e220880290f311c4a7f486b894a549a433c2611e5521960d48fac90c303cca1d485f8076514a42dc2931ed121663638ff090af12dc8de44578986407a200c1950801042e22b810a90870244a194105820a51ea41fc63f263120e6254931c906f1aa437648338c7a4982418c54b2499207e00f9376903b15248c84811876e1402401c4b91fdd0ece1d9938889373bec444849a8fff04046b942ed82020bb23f4c05d1e5d1f860cd94468fbf0924a244507896e141a3eec0f518b50a6e14d91808fab23f4734436f8d421a941b747b987c6125a3dbcfd10b451ed67098f3a8f3b1524a5144358fbe10d23ccc553238d08a60a282288f2b111c4404757828a1d5a3c0cfcb1d891dde0f086f88c5f1984317473f8a961cfa3bac68507251da630e927e8ecf3bb425d80d70ac507a60d681e88eaf0da416093dc855b191c156475585821d723a9c8130b06167a3a1d2150da11d061aa86490f651cfe1a987b28b97172c76247378b0a180c2e6473598ce4b3c87e47178146062a387d19d21991c1e31e92848d3f1a7c60f866918411a7e32e8661183907d6048806501e64bf2022c1d504a201140fa467f9c82055a33bc597048119ce10193528cdf193ca43465f8b0a3a3ca028d528c5f20e4346462b8b1e47fa30ac17724490a761888313053a24a2309c3811c5d17b618d911e8bd7378c40845e58dba1bc22f1c2c11085178625284e08bb746642e5d49f10a9157e1af8fc68ab71154277452787c6516a292c52513b60d2c4ec452586a20d344fb452386aa0d4c574450986aa0d3c57144f180e64d82273d1310829132606c910288cb04dc099888a817b040405e44638cba4c5a061c7d30e4a0ff4061807a889b12b422f4445aa0612946c1444380ca09f47b8422f83b24414117443b85864ea49944437a31a080c0a1440b84064d5a200c101076b015c05c43858592056a1b7d13108310dae86c86e486c74da4353435d96462ca2197c32f0bfe181c54e432f953e183456443298c062b32001c00312920ca4307860918210ca64a48c190b36252499d43278062007c10442fd80a60212179c34f24d90bbe8c685b8855b135434642ab86b6462a14bc8ef0b710a1e1f68500848f508c9fe42338a9a) (q (ReplayFast.packedGroup 6 0x11742a0439187221b3c29688a887230e4436785351151154631f8ad687231b3ca2786cf11521b241c8860b0c1e49645908ac51576152c359855110b60b0c18c93fd2802154c8e483590622047c8f687e88aa31acc2a588d911aa0d4c762884b10a621543c08ee90eda202c3e2854f0aaa15442b8838f0a8603f413f81671e9e1c5c8124b218722182c4e9925902762cc209ccce907ce04e2300c135006d0e4636788a90a6a2afc36788a90a5a0e4210ec21d27590e461c8860117ee2c847628b8510923b1c2af8837174d2dbe0ba812a966348ec28083e707c20f5c40f803696430b2c8a943918c020e4454688378632501a1c8c5db0722336453d43919d96466434183908c032afc3008acc8d0f09fc0094601939a180418c86868c032c8430092591e0a4e345988687951a1a1c41b4b3180ba1b2416591130242244a590cabf139a2c84598854b0c02496412394012332214c405856b0876153ca2c4b21939a152c3548b2114f64ffc425919896d3047c1894b6786f203ba5b2c55305d12cc65c285db174d2c8631e8aca906f20dc54649ef915227bc5514a1590923b1c425882508c64c1c8e049f9938a153454b49ef80722a7479c898d90923b1c42588250d5e26348c1835923822a824c6c22b08c62a82469c0af07e50ab632e82ac918b080401b47b783563d1c0e447a786aa466a198c14505820da4198875c84630da47638faf04623ca23d0c14527b90cc63d087190f5208c62a78231066100e601c8aa48ccf27dc33387a6807322a45308a7500720cda333c54f04610cde1b48f3918be212c2a787a91f8208c60b38542807300e44628231069e286450a8f8d164108c6118803911a623144c68f3910a6202c425882513f22da419b866716ce3cec2a786f50a82117499e8b6c8ccf04b4295822916c90cde4698b6903ba2db2118c8d3118a3ce44248ec716de1ad47194039918a1ba44f78a75069a2a8c1b482c124ca04ec3058f391e82317c6f0884b0cce153c40987a90a861504280816707720f1419b85a30f6e075c1188cef0f1200e481649ef97862da41b48ecb0cba2f02462cb31118a27bc357813b0a020f1489d8b3296430da46f08a1693df2c841a789ee9c6747045b64e27870222a431483211cb1384e0f6823e90ef44c475d46898a961b4a343c6890d0e21da707c1351225378ea358d8e9227222c35348378a961aa41a9883712261f1434583929ba704ac14380369b2b17c416f4d87a86235a26c1c1a902b935d606d80eb038d33de67b8d75049a361a6bfcd7f1a2f360c23984711a2d360e72f847b1a3135fe68d8e7108ea39826b8c13b27190d6e1ad8f270ea92dc68ad942891a7234c5b84123856a38d200dc01b024523a600d88e88fd3006c3f4440b8036102a177c01b05dd10de00d84368433006c10c488b8036222a6b5c01b2655119600d846486c7006c1b1443b803610ea6b4c01b23e1032600d80c89abb006c9fd4029803600a2007c01b001d01d600d80749aab006ca484b2f80362cba6a9c01b291d354600d918c9a87006ca524d418036489a69ec01b259534ee00d93bc9a6f006c7be4d118036503a682c01b277133d600d938a99e7006c9ba4cf1803643c2677c01b26d133b600d935c99d7006c9ab4ce980364d92168c01b05a10d1600d834487df006c1f743e980360fa2673c01b251d339600d905099c7006c91a4c9d80363272670c01b1ba5337e00d8ef699bb006c76f40ef803603ba01bc01b006d336e1a9839299930c849c64b378c7e19145e64b358d6645da48fc1f31129240e17b941091bb0d6c1c748d78caa4712469cb690c162dba465c655016a09d2462cb350c162cda02cc0bf00ae01648d748c3854a293245fc511261a232a459c651093d226e806889a913b006c09b936a80e704346bf406f843a4cda036c11f02b1006e036889d1166006c29893d08037006c03692d10a9e22cc44e807300de247c36185289167227445948bd8bfe399a459c06d0a66230a44ec50300da14dc29c889c915b1094702489da5a24f3446248838b16383a071c3ab07990356101865324ed01b645e888300da038c06a844b20120722441c57d00d9039e328878c80db22f429a88dd117a33240368319115a3b0c42488531d8e202c29680e680db22f444e88c500de01b444183e109fe22fc10784d511ad2276804890281cf230c46280e701c6158c469855311663cec8cf889c99b30d6463f439987321bc23dcc6510f71332e35c8fa0999322f429a92e28e87181435887429983142c6db47438c7a196c3a14ca9816a195413b4c81818201ea63fc2c5264d31de31e865b0d1931ce2c285ff0b3d31961f08500867f1a9c19f944298c30d341a789e8928b251466893cf1d49316e2a984f88be31a9435185f7262617c262ac061228d23ee14c88fa98a703b41c44945928a2244664426184c21a32091c1230fd131162398834987b35dc13748e981363652068c4a901a122a6454933911d22b32454cadb11522a9261cc47b008e10841d5850528fa0f3a61bc091012e3412349c65d0d2521e6316887897bb025404880971a21276e15289bc90b7182c54944b380d612cc7c9478595b6296c1528a948e9b12a434284e4848b1b4442588250e86091431947058d62196c8498479215a1d0c4288f830e3603f434644798d62485a196c5492399) (ReplayFast.packedGroup 6 0x4f243474289a4822d842a68bda845b08b43bd82890ca617f410183e50b790a2614486e914ca3d241a686051e322b5c35a8a81058a1b544258849104a3b1c8ea8ad28c0b29941448f4906aa3af41a6860514fa05dc7658c2894cb08b429a822d14ca1dea4dec9bd13820d545244a659d6e163c92c85fd07ca3b940ff85010c02101c1e1846b14173b4c5c247b199ca0d023bdc22d0a6a1ec478c87b10ef527fe51683551611149e29389ff06a62d723d8ca0b12fe2b14761885310161ec455d81411502492462b89d29417182c55f89791d86214c40587b1156a050453d924918ae27323d8c52d0459149e1a5834f14150a2611685350f6208b42938605162a0a241c886a914ce29ac75b8b1114c51ec614485270ef7182c1c88a6885133cbc53285270c1608b4144813b16822afc2a48c6515550a267978b410a4e2994144475d94721c2632e889285e32fc42a58a228513182c55f854b139907563cf81450eba0bc40ea828904261dec384858d09f61ec21eac595080e0f54a2b422f8cba08ba5a0ca650d6a149c3059489159529961168b410a5a0f9475b85270c0a2c547979009065a0e445324b418a4e18141168b151e5e2b0435a926d07ca152c8048ebc962b18f45688eb71e41149e58a8527045a04ec5a08c6517952d0611685271e5e04ec2968abb158a3c7c6328ab0962b149c116893d87ca40222dac177237d15464a9917f129d149e2a8822d07ca3b9429a85b5072214b45a0852724d916d614f86510b69149e11685fd1e6a24f458a82030a4d3cd675b930915f515464e985511e5f14d411645519e321ad41168ac50a963b0c93688530aa2202c29683051e753cb631d86f094cb1aa43d9884d1d8a49b435a8a649e57195424f8497016602b42338cf11aa92d165a2854b13e13c9e4e6854d15553c8631e93f29e330e445374b3b8d661ad459d4b418d661ad45a04f17a90203ba786c6a3255217ca747d183294e0e1a69ec17b0a8905e6019801f1a7a0d1411a817901dd1846358861095db3a3c7868a0a8b6b16d42804a0d95da278c1a88a0c95db0d4c1aa8aec9e2705f498f4f11937e0d5452341b182fe06c48e182de9e1304ec80482df1def0f9c1eb8cee9d9317d482b8540998b0b74172813719dd306e44e82e296d7227467782de865b0cb4554854b138d26261b08fcc92bb25744c4437586ea460a5b0d24114612cf6557854d13a108b6116860893f34c045b54897939e153455646118d661ad459e45b5826a16d2116c3910d9e17f41168611261227ba390c0ed0441184611683910d9e49644f787210c2204ec44b93a51ded225e92c85fd19da4b5a390c611045a0e4436789ef0e421e8e0e2853c8e4304ec2c783910a020fc460d91fe8c2317f411683910d9e27bc5b089f9045a1c8430886b515ea49b2390ca4d06aa27122aacafd0c6a153c2aa46119e1208b611685fd2612225a116c22d0f4618441c88cc514de2a4c1b092db0e4108b611687a38f460714662ccc515f618445588bcd13a615349034cc58c22183c2fe8acd16c3163c76447a38bfa225c9848b60845b18441c88a6f045a2a4c3d18a8096c32d8462b85fd112e163c76486110d522b145588a59179a4e825b0c6110bfa225c2c78ec915f60e445378ac515622964540854916c132e61ef82c70c01225e308860f159913362668897197210b46624e69a6de329c2158e689e1b0d545754ef7864233ca5e6c9d306aa296257acef7179a190c57a4f098722298277bc63d0c922bca776c35506a6292a4dec34f069a26f260dd2590bfa17c42088cee97d316ac3534b1787ba525a148cf6305212c5658a86051d812c5658a8b16927b24f430293f115ad24f649e8c1b0c822fa2767c3df1d9d21a62a4886911252c5631e86491629261e4dd8643130d24f631e864717cd0e4649e83910a6a18221c8c3911dd30b0c8f54ebd93a618144e7422d9d7a18445268aa1045a29d275ecf8914b124f649e860907220f947728ebd1dcf0b6c2804ebd9e6624f4304852d1d7a24f47658e4c9d7b0e4449e860907ca3b940ff8207026a3af4a03925504464e0410884c89dcb49642fe85b9052e3aae2c88eaa9d970d6476590450cba1814568429184460a441384ec19d82296258bcc1b0c862c5a76fc0d901da13d2304c6090d9e24e2304c6110c122b4a49ec3910bfa163c76f83e50b723bd476f839107ca24f42fe845b080e163c2dc9259040e2cba76fc6cf1dbe14f2771cd7f152d3b7e1c88edd8b1e4de2767c58f07e22cba49ec5fd07223b747678eb709ea4554220893c9dbb12e425e893c9da7043c27a4ecf8b1e17f42778ec987d6525a205c60108151c5e30085008b6b17f49d892590b6a1a8438b4ebda4b217f41f48d510b693abe66e859126f13aae2c98600839b036c07581cc9d4b05641884e8f86a20d4c4f04e6786a649ea56fc3552815216e32593d48a4b149442d834f06aa2b7a72fc0350046082272ec54309823362726d2470619392628094370a853906161831927fa50941874e33a7fa091c1044cd9a86a04842a24bc3a84a2e9e46c8312843f035c98841538d920c3c188821f02a64a624fec35313f92e1677a845a8cef0a6433b4b3180be0b8a1bdc37b06fa03ba590d3911851236616182f71fee0562300c13d0c0123562b181b38366151242dc3530a491c5e3f485008aab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c31191cf148e2cac4a14767863e1bfc29b89630dca1a8c16e82df09fe1d9c76889f28ecf0c7c29b86ff0dca1a8c16e82df09fe1bc44fe813d24fe14bc242c657090a0bf41048035083239a45734485890a1d9c2a049fd8ca227ce17e84ef14da27ae73b8ca7086239824c8c9d1069e29fa4b1c6d9063e1bfc297853713223cb44fe82891da229cc3758ab913d6152c4f989630662289a4fec9910db20c7c4fe862316b242fc162938d00f2383a5acc5370a5e2d645188b7f069e2ae25acc31f0a5e14dc595c4d703d23c3c74f8005164f45242a149fd93221b6418f852f0a6e27f4539c70f1e0927f64fe8ab91e1e3a7c5394ab9935a2d1c5bf833117e529ce26b8c311d25264636c831f0dfe14bc57085370c3229cc5448f2d132242541444a89a36e13fc3cf4a73858a438c782499193fa07a47878991083630cc6158c2f0a162ae24c8c8451d8e3a4c5a38c0913222dfa536c4d709a62f6a531cd9d1b2e1a146c44a5f89de0012523d1ed11162cba500cca911960a3ca8e49f19db24c5c1d684af256d02de05b850093db509c24b49eb9402152c5bf499186d2367a4c5c09d013249724c1c09d013209d247cd3a50a020fc467548dd83f633aa45dd3a519b91e7e4aa8203028646c49d283f119dd0fbe58b8cdd07dd1d5614382de87bb080c1f28142866f1b3c93841d583aa29b40ea8755066e2bbc79b83dc866f07543aa8337045a1ad436888550f8a43f44e843378eaa07543cf8b5d16be08b419b48b789fa0b7a3cfc1d5045a1ad4368884b0eaa1b3c1908f0504062e9410081f3271a204c5d58c79175220fc4c8941316b2366c29a86288eab1b3c19082ab03aa0f743aa879e91632b2c3228ad68f3f08b435a86d110923b1c633854f1b56467c53f475583aa08b435a86d11096204c36783210dd208b40628aca87bb075454843678ca20f74722422f8556173a062c0c526a9075611781d5045a0d9c0ea8a5e86cf29bc52382a50e0d08be3678321116e08b41b3822f03aa1b3c190879f13063ce442586a9116229a44df85871b0252540f98a631e0a1d5416e479f8dd20d4c4f58de313e10d9e11781d50d9e0c8411686a911f227b479c884b10260d9c78282dd13165254593875591120a1a1b3c1f304062254595422f8d9e0c84155822d03aa1b3c1908a690c7e161c3cf8d8083ab29cc117836703aa08b446e86b50da2212c35487551176270c7768cf30ca20fac2de81ff0a0218042c08e448eab1ad43688755109529ce54988dd045a1ad436888550f8a4a1c52c495f928e45e445548dd83aa1b3c19086cf116f25541018673236e32e416e443785fa3e9c9a94073995201cc465436783aa1b3c19082aba01249941ef8b1e83ab075462a8a8d045e10dc51d41d5845a1ad4368884b102622540f98c550d9e0c840ea896f1e0a257c35a86d110aa1f1446e896c83ab33b411682ab045e1ad4368884b102614ac44a81f30d9e0c8478286b50da2212c4099293112a0134412917f0b0e212435488b7151229cc1b381d499e7270ca4a8a86855708b435a86d11096204c44a81f30d9e0c845498f0505562a0262ac22d0d6a1b4442588130d9e0c846798ced0d9e0c841169355027631cc29582fd0c52360c62a4ced99da072a13bc2751e3609da676c22d0d6a1b4442588130d9e0c846768cf3a6aa07cc44a897899db1b3c116832126aa04ec63982fd16e218a462accab1b3605846ab479f83e64d523aac6a913862a2c3358a4a8e870f7c67747059e8a50ac8c1465ba5de33d401345cfa6aa04ec62a900888f3152c9be43fb8c7a19743838de115fa49a434643678da2214440d858b0cb6173c034871b18ee1d0c07e84790c7a0fec424879f1daa1c14a1783670ea927ae1a9834b13d519ae321948687f7162c33583fb0b9916f68d28ebf0b791c7e38f8afb234a16f675591aa886f0d4c79b4143a51a10dc0a186a500f1102e4aa865327624eac2de83f1081505e6015817893df1b3c4f7435b86960d6a3a6c0fd0e991f7e07987de88f318f423c43ef962e0fba572cae5201131ce9328f0880df165c0374c378c8a31ca40fc033103d2c5e2c88b1691f7024c61b4339867223ea632c645282d304e0328f7097e3034c6a04be180ca47d20a3c0f5028d110e07c844285570d2c1554185850206125cfd0bf1a2111162148444800f067c0034b9983723c8a5c2d2b91aa51df60d0877c96c319147484b4ba5724fda418c64f106110de4aa843691074ae46aa46bd8d7a220a58fccf31989260e4c186450c7a2d2a573ce651cda108473b4ae1a8264efc0ad49fd93fa0d541a68a0093fb2b841a789e492c3304c4fe8b6092bf25841a9834b12bd282657383551411262e58f834f13d925864b0834f13152d866098b5a96b308b4507cb9f141e2e642a987b495cb49946764a0796b2281c1aa8ae496b30d441a989dc95df2d645778355141d2d661a8835313c927ee4fd8b59069e281a5aecb5d16be0d3c5074b5d86a60d2c50049fb86a60d2c4fd483b8d8e1a9441d8cee96830b5c27e4b1599b211b407591c31cb929f603c8be08fbb02443ee40c5818a4022533d26514cb402477b9186907f42fc162938d026a35aa41dc4110bf51dee0f982db2426168a347ca151e71178e32e883e89fb4c9414341d58582178c27e81d4850f0b1c300828719dd181632e883b10da) (ReplayFast.packedGroup 6 0xd46208c2a856317449fe8f0505ca0ac446b870125be188c629803909fe15f44f548d7951214f43118c528563174417282dd058e3c149fe81b10e023b4429b894311de0ac4207c40104dd0ac635286a305623f3c2079278836314f4367838b03621d9a377c8d70c51174654f87010ba2080c0f9878d1da209b4134857d1776188c29b800304220d643778bb31df613325ddd33f0c4614dc27f857d28024e344a68038976708441ac86230a6e000c2be8c46953f174410081fb040607cc3118bb3013e3bec5af83b90a7a2eec37f863b0caa13bc26688bd953a2a7c45e8aa2976707a42a045d18ba23bec5d9820103f6027c5af8033077214dc3808ba912861e3421d82690422310c9cb82a118612ece2e88c5503f6080404f8b5f07722ecc10881ab192d2d7e6778b5e98ab09a45ddd1c50a79174662a8201040632546438655182250c41f9843b076e174429b84ff0c523652377cbbb1541174662a8c95190e19543778201040650c4608843b18860fcc1db8ba90a7a17447f34cab89a2135c4d04c878f1a321a653c3db24b6180264acc55192a08440d58a6d192d328e4f58038992f07240698ba90a020b6435386c10a7932563c68c55190f07ec5d94c47988e27ac5dd4bb38a7a1bfc36083a718763c3c0d58ce104e62ecc9c34c5584d2315493f8c678f1a14f262ac2690406471431445c5aa1240740798d1a8b8317042e185c51cdd17066fa85c11bfd2c866fa84291bf1240e4818b2098a70c7ca4c927c9787017477f86a70fd21644104424d9bbe341c1268dea915b22b45e14985937619244c24c479afe2aba621cf431e8a0e9a273c5dd09cd30ee06c80e9039117ce277927507dd103e2f98c3b081e19ea620c0ed052a4b0a618c5950bea408c1e14c2f84b64b62615c209056e00d40f280db22aa4b0a5d3c2c30d920c3c1bc82c30d922e9a612d015039130762ee8bc9a2623c0c2734bc3991232142108c8697772a8c54c8ccb153922b6456842f0852380a456c8ad1c15000601e803b00012ee66208c470842310a4a2cc950842325a266c4cd12892ed621784251b592cae02f806105c929ce6668c930c5a335a302cbd10c7a2f1432b84990d72197460e860486df06c429e857d06dd27f627f82e28b5f260455e8a710b5e05146d845af957a0fe456a45ad8b5e1e321b7c1b10a7a16b46a5831913fa29cc59589451dce4a34280815b05ae0dbc4a2913913022b6c55e8a71028a19746db436f86320dbc9a74b2b91523b9c7724ab99df60edc20a84c50a8129ce38086f109fe29cc1ef83f10b662362539c4ff14e60b8c8d7925916822ae2570c4291d692ae60df85771c9129ce38086f100c229cc76881fb286233d45364a738e02195c91b8a6d8aee15020fac4291c8e359c6988db11d0e09fc0fa49fd8b5a189c314858f0a7a27f453685dd0a020b5c3534a6d81ce140416b85d715b62acc269865d1d4e334c2128e9893fb0f7c1f885b1127f13fc46c45ad8a7a15f418085ad129a24fc4f5c9eb13fa10cc2168ca293fb32ac2178e64927f4cfc1db841524ce03b427f82df1e663c322d6c53d0e020c0437886270c52039c96f85ad0b5e1f5416e911f1e0a0b9477d85d9058e2b8411f813d0f6e02fc68b8bd713462bfc49f8b38929b39a45dc493f828a33da3eac7d515722534653475589fe0f6c3aa48d9a4b233aa3dbce791ce218b470d43019f4e0bf417241b18a6e06c418045d1a2aa401c0e443018a6e0c7c37f8a73063e0c0418f86750f6e24fc54c86ff063e17441d38f0f03d2043420d8e7b039239bc0d4850b1b39174653685d08f6f2eec5da8bc913f9174618f8ae11b3a3c3c0f48e7b083612162858e6e836306c418f86ff14e60c7c59583018d8249fc5d98619090a1edc9fe9401048e0b0c1bc91ed11b20c4c0fd81350ba23c0c20a85d506012cae37f831f16560e9c787810d184a106c0e4808b1cd203a415b8a890c462ee66558e77085239b2595c675063e2ee4782938d05fa13fc5958f0f08352ee653687b683632ee40d88aba97731bfc18f8a73874e07a408681c9034e150a0d8c31f03621b045398bb3a17e0b145d7cba90d4d29ce360831f24fe186424287b727fa500416191ed03f6224692c8600890b0c7c2428a730f6d12169fe82c306f22f0a0d8c6ff063e06c4544862324fa1a8c16e82df05fa13fc76884ef13d63c3c0f48ac51122106c2a98e6a836329b418f81b1217e3c149c682fd027a04d427f91c5090a16bc1f784ef13d622443ea8bab9df6476c2a044858c461212536c31f27fa0b0c362837706f249445d341b1836229b42a14ba98d4a16542cb8b5f8c020b7a5acca71028a2af2599c60715a92cae32e8cac95e7000c30f8e7c95cf13445f74ab99b6a10846514a7f81da3eaa536c1b918a644f24f9d45d06011d9e4f98766942f0f9430d8ee725ad27f62a981e91cf527ce29c8ad892c735fc5d7476795221d9c56c4943951218a23b3c76715ad249e7878e9e8ecf0c7c2978767132e2ecc493927f063a19d449f8ae11ce62cca493c9270dfe0c7c4a193fd2802091c16181f3026a291c3788f2d178e16bc45e8bc09287285c29b8bb90a96265c18f86ff0a5e2ecc5708b33028a30ac7968f0f1d3e365c9458baf11ae2bcc1aa90728ecf0c7c37f852f0a6e1d9c9fe9401048e0b0c362831d026a3bfc37885af1c66)) (q (ReplayFast.packedGroup 6 0x1d9c0d88bd116c22f122d3c2270bae169c16a831f05de47fc31345d7863e18a205fcaa50c1202fa2e8c42f085238fa267c62509de133a2d7c52b05dd089e177852b044d133e26682b0844f133c2de84cf24b2089c2d4cb4105c50d8e31f863d1599089e27f82d724b20c7c18c82ef251a04f461d8f0f044e249c1b144cfa4b20c7c18c84cf05c646bc16482c711f200e41cb8f0f0f0e3fbc0b285a58c5222a42c6c4db19a23a2c7258d6d1b66421470844db89b6134426b8ab089b72b142698aa8899f496418f831905de0b5c61d8f0f202613fc946813d099e0a5c6b58626899f4a3411383638c520d8a113cd6b044d0d8e26786c710b2222c1b144cf85620dbe26683018a3e53f2177c04505de0c7c18092650eaa4022180c04505de0c7c80486050556433c36c878d0a821bfc18f813b05be1bc48048b2b24ca13c435282ab26aa18142e7862304d227cc1d342ef8f460112175c3a31da108862a98a9a83632f445d884d5177901166a5804482cb30ec110412996b22602022c165025201140d8831906de0c7c15893ab07d602fc0f8c22d154902fe57a80be82cb04a41b78035004206c418f862903fe24fa094c04506de06c40948ee703620c64018802124b20c7c17782b0825306c418f853d0afa0dbc16381b1063e18a40ff85930c4e1a9c2ef81f104560c64a5c8045006a008446c85dd0d5a175c8f4859b0bfa00c41cf812914da14f2094caa50da2212c4128aa115ea1174175858d0c6d02fe54b8a4d154a27142a6835526f901161b7804503fe02fc86783c503620c7c45481e103f60c6449c8eff0c76123c244849506021ab45ee86d11096204c3bd88a90c5207840ef81e50062056c0e9802115e62b2c5298acd156a25e453485bf0ba204a40a284db099e36146c88de106da4b2205fc7b7008b0dbc01a802111b213fc0d8831f0a7a02fc022836f004200d44ce88d8817f01140d8831f06de008492c803105de24e418c80bf006a106431d88a90062056c2d786110da2214440d8a9f15e60f245568ab1154e1af455740bf808a06c418f836f006a14f416380bf0bde13342b990d50a8102fe1b782c7008a008492c803105de165c01a88d903e20dbc49c80350cae08dc58a404583620c7c31483010b7a0dbc0108627297202fc09f85bf0b4a17f401a88d9063200c4163853d0d4e175c35685df0bba0e7c36888530e3a04b458a83230afa056c1c588ad0b521df44598165008a0e5c477436f83620c7c18c836f12860ac2390c999132613544ca436f8e4206c41b78061063e250c45489390c760b54104865514fa1ab418086d11096204c3bd88491d8e214438d83192862056c1f983b728c214f4380826d04c635745ee824307162574565472183620c64946815b06de235c18f894311520f1427f893905c62cb40118721267e2c82390c6a50d4617c493c87211b412cb692c82e306324a340ad83c5063e13c42f88b218b5e2c8430886d0964318ec579c8511036212c4098a9f26064a4c5684a9f95922b3455a86bd1595250e1b783df07e2496430088d90b6624e246bd259063e18a41f885b107be180446c436f8362496418f83190f6e4a3446b82970562235c0d8831f24b20c644a1853d0a020b5c30086cd22620dba14bc297027a0bba4a1c1b10f6e235c18c831f25ae0ac44a185010a7a267649c86550afa133477d8f4b0931250e0d8839f1285265e6d9842f1b4d258e2a687a69287235c0d8831f0f6e0c6429e850105ae250c200857d0aee09bc266942b22723b224aec3fb1599250e46b87b725ae195c49cc1b1063e319a46bc7b7251a06c492c831f063217f43148627027e166c2de94b90b4a23e409e82d70c02307405f83a90bae1a9c35685df11ae0e7c29e857d05d72a94530853d02b60e2c1cb857705d60e5c09686d10a86212c424885322922094763871d068208ac49c8165132e15544cc49399a2601041e887cf0e5a01f2175d4611272321465782eb18d124e647789391b4a362c6d18d7d244636a249cc1a105d637bc6858e051c12024406848ef91de380246bc1b1063e189c92c86290f6e04fc47c82d70b4a04f435385df0d5a14f49468c1d0bae16f4a5c80bf025a16fc2fe831902b60c0436888530e3a15f445685a9073e0e5c2bb8939008a2ee446b816505d62572022c8ad084a10bc6968c9b1bca3a9c02292be92730e5c0ad85a90716150c8a48323127232bc65f86f5198524e63be88ef9cfe3a0c71b92231d01235e6588421196522ce4be8de112fd1ede77381b086df15f4266430187160dbc3b341b1860206c23c6cb2b013e0ee45af470b995626bc269899c8c0b49f4351823b89fe0b7a0d8c1b104763c142bb8b2705c916b65908c828b532cb45da88d6856327bc552423b856206c411d806109fe0b7c92c8cef0eaa1e341ef865684771c2c47785ad0362140429b82b10e023d2c16c8c430c0a07fc11d878d0b524d3a11dc2b103621c0411d86051166163c4f587b71dc6408c14a82a1074d1ede9cb896317c61edc68b822d176108ee11d823f01b203a40768b9e8c0b1c04454878d0cae126477d84cd13de2f3c3028bb691df16b40d885010a6e0ac416c870b11de47ac5d589318cea13349fc89391cf923be29b8e5f284a2e9c20c8675099a4fe4579470b8afa06c22d6c1b10b5a1c2a46bc93118d51746314820920fa) (q (ReplayFast.packedGroup 6 0x284c1a78b628ba3326c2e889448cf3358c31f8d8c8cb727a42a58b0c8c5f28f42a58c068c2f0a8c8684611962a4a8466c460986a60d2c50246058e161c822fdc03f2a05177e1ef86008bbb0e449be45d798ee3b3461f45d380a2125a2b4c13b19b1155e1988a2a85d315a42ab82e8893f510462e440d881a127c57844f1a37615049bf921b23b5127e20684f086870f8424f41b5a2b646fc0da83428b9f460474742578a9a028c12b45a787ae180203ac075163a1914589458d8b4e16321f8c3f10e8516be0e68e9e8b53127c7f5849c8b4f0d341a88b628b4b03b47c5458d95c60d2c578451b9d1a3a242158cb689131a841e143ef87de122460c435d86ba0da45918b5a8a13333c2198923198d13c61a989e8899f32d474584291d0d1226322864b17dd1046a45827083633ae40d8440d86aa0d4450943ef8c8e19145f243a5a2b642c41a1439f981a154c5ff439d96360d545214397963a0d5452242ef9112496401b42d9960e2c3456e86bf0f3109a635b862e81ab4b342a140758c92193460c40059a9603540028075280d035600281c5000a01d415582ef0a5e0014932800500ea35c403a800501aa0bac13482d885d733140fd820116d50b6603a8005038200e406a80350066008c16c92890cb6185c076824085b318a4277813b10222532134c0d5000a01d41d2935504d21bc206ac0d5000a01d41554283854e364a06ac00500ea173a002c5af05de14bc06a93fd05b207ec002865505de1b2c1619401026a329c9db892705050b6617780d5048e50049fe80050d960b0c09a8eff17863afc10442b198c2142450242978b6218920facead15c2335a06ac00500ea0bbc06a9259052e189c8dd82d905620b7c0fa850085630bbc14b91bb026a0fbc1588f0f082d0ac61ed8e5f081a0ac48ab80ad0c2d0b6692c82e505ba07d449382b1892e126432a8f4a852f10445d4828723fd0356002807524b222dc03a800501aa4964313813507de01d400280d50562189c493875509990a0e77f8bc31ad21a9c3f486550782125a06ac2ef0d8e035477f82830c5217c416f91ff027a2ea4104865524b50a0e8d582d90c55035616e85bd0c5217c2002c2ef0a5e0bbc002824728024ff403a80d505861b2c89881351dfe4acc2f7852122810356277800527fa0bbc14194010c4e035436581351dfe0a5c92c8eae852f4ff417781f30d960b0c03a8c3b04460c3c1ce8bcb11790a0e1778005048e500403a82c323da20fc58a400585de14bc00242279bfe08466f886f51bf5035627f84cc800b13bc03a82830c4e0014172938d05be496416488bb007203540fa89ea81ab01d4002938d05064964172862705be0b2445d8211007100161418627000a01d4177813d026a0bac06a92571aa2089c16c8cb9052d089e31380d524ae089c16e42eb8506189c03a84ef072e0b1416382d924b200e430082eb076e27aa1cbc005027a04d4141807505de0b741cb839f03f63f4c959439fa07a397c20b4397850613fc267428380ea0014a32839705ca0b7c16482830be20e7c3cf925711750e7e16f938d09de00e44f58b2b182213c2141c2df05ca0bbc314879f040e495c141883a872f01d400282ef09de04f409a883f072e0b646b5862b182218a46514397827a040c03a84ef05de0b74163839f0c520e5c30083f31182027c6bf439f85ba0b1c177839f082222421cfc2dd0d4a0bbc36394650bf62a24141c295207a19ea108c4ef1299001678784ef00ea0844172938d0506080c01c84db00090e5e20885f0850701d416f82c905ca496414188bb0bad0a0e03a82df05924e3417282ef09de0a0c2f8841103ea3374651428385ca18a42d88500842349ac14182d9058e0b1409a84ef00ea0bbc30082110c4e0bac1db829719450bae313813509fe0a5c26742118d4a1a8c20885f109fe04fc10889f302fe150a141c135027a01d417782dd0506080c0fd926b1ad6180427f8fd3099d0a0e03a82dd026a04f417792591ad62f0c3508227a96a189c277822719ba0f7c4984227a646133a0facb2b09e102fe14582831c5901d61cb80bf00ea0fac8044075817e0e5c92c82ef044e13fc0fa8f5505d60c9c03a936d074612242a04397873e0e5a221c2d71aa21a9a1cbc227072e110c2d983a288870e5c57280be872f02fc92c831f06320bbc1139431219e14ac27784430b1a0e5c3c385a505aa35a46ae851a8b4b00e4314852b02760b8c2d28c49187a17c405784f08b1b195c1d1c3a30de1110e62b80be844f402405fc39f017d07d627f85a882cb174ca5a40bf817e089c16d91ab074602fc113831905de07d40ef870502ca3b4419388fc83eb0c7c2d380bf044e0b6c16a925906320bbc29588a907460e5c61d8f0f124e140403083db0de2195424a8489064e460484887871ad64a8c5ee81d326da078c33c841700724fbc7548d6f1d421634000944103ea38447258db302c2110a2c6ccb5193e33445398c9318ea03f46ad40bf85de14ac05f436f932e31ba180cb3315b502fe2d3822705aa0c7c17783a31e1e404c2c68301040602fc1b785b30de10c062c6822706323c3c16a831f05de175c0fd8201060250c453e8cf50a37146c2a043018602133a2ebd3231cbe105c267458d844e0c6461d8c4d1e1e404c1cb82ef0b4e0b6c16a81f3063e0e2c31588a90cf617d4290858d13de) (ReplayFast.packedGroup 6 0xdce50a8a1e86db0db4196837486db0ab41b982c30a9a192c1b68535079227121bac2ad06e7192c2ee436d823a0e449a38391147e3ce4364884b0ea61a9a1abc54d0d2d0ba63058ab0855b01140ea42a38b0a490a14fc4250e6d097e01088dc8287080c0a142458c8609120a9c2cf02a505ee9928dd2808b08b40028a670aae0ab45e58f3910962094409800527fa01143aa817b251a097c14f9293250a118c1e282a30456103c280429f8aae2f2c3aa828913224df212fcf3910962094354829f26fa1c74a1a852d08ba0ba476c825f0aa628a49ff8b7a84bf317c192872082f7011416282ad00f242fc946875504be0d5c1d0888b0b7e3ce43578a1507664ff48d783a5000a107c1b6826f23060dd41da837301b6087c38f83a9080e05ea1b6d1af09fe16fc16283a5217e107c11b82350c020ea420383c308d605ec182d39f0ac505ee79c88531016150c0bd80ef01e20c1456185530b790c1679c884b0fde0c1414488531016317c43f856b051a2d1c4d68bf306da05142598dae874301143aa83b30d9e155c9fe86210d9a46bc16280050aae1a9c27f83a10a9e150482b90df078208dc86a878d08b50e8679c88531016180c43f425f9e0a0e841ca918304be1bc21abc045058a0ab403c90bf251a4ff43aa91af025a3ce442588130766155c5e5882510923b1c429880b07d247541ff888b25260f1444a829f26fa0c8c3b6800504860e2c35384fb04de460c1a380a1076a0d640b3821f1e821504338845d1db2075c7ee878b03120d5a27dd0bf045608dc76c860108ba101c24443ff97f62d4411489b887d3302c520924917f90c164a08c9112590ba65a989bb171605045fe42618cba0982156c22d27fa155c5558755000a299c1568f391092155c18282e914f50c16374864715d208c45a642ad800a3ce4428871b0aae0ffc79c88531016214438d83e909f60ab43da852d060913ee4248ec7109620943578c0523820d648c1822b0aa90ffe5168a3b055a28e21f4cc030f3a3052174d26f1399093e2ab8bca808b4ff4116824f0eaa001492c8a650a5a1b3c02283e90d5e1aa479c884b05d219341ff9487138e3ce442586a90c9a521c8d7812d0a924df44ac8f11045227221ffcaa912c6272a174cf3910a6202c92c86cf000a2994022852d14a20ba44ee924915ed0ba679c8853101621243fe8323000a107c2df838b0c96152435e82e90cde256c4eb89df0e2205142a987d90a26145c27d83fe8cdf3ce4429880b24921e7458243e98d5e155c35486d11096214c40583e90d221e9433789cc8f4b286c9248bd28d23469c5ec89ff0f490fa658489e124922c02127c5570d9e513c2ab8755000a496453286cf008a0cb457c8f3907d2214438d87b706aa27344e589c7139e3f0c127869117991ede79c885310162124763884b104a295416291d50a5a2c2c4f2924916050a760aa829c84830a2450e93ff16e5015e02b82408f4b193c9be47a381da1e9238fc56308da15020dbc1b70a851c2e1f2861b25ad159e2b3868c8bbf394c72a84291941155e5728336848310441da80d904810cde2ab8337028516f63ce8bd4881745647ed91c2866f155c19b83dd00090cde367855726a616f419b8955081648ec2ef45bd8d9e4d4c2de883e8aaf2b942ab45938d4a16442c98c1a8b733d8c97445578aae0b0c8f585bd0aae4ff4161822d0e3e16e479c884b10922094763861126fa28348ea8aee8c23225c8ea8b3c8b73184436785570b721c7c9fe85bd045a1494408937c8b730b0c171813d026a16e492c8d508c23184427f91ae8c23155c30886c90e1518461f2822d1e722124763884b104a155c9fe85250b7a1b3c15a871f0c4e19d49be8897167a162c334923d0c6637a48358e4e8b73189c2dc46038cba19846048f3b147d155e2ab8f05235e0b1492c86cf24e24a3409e80051aa2285c2b4c52d269d155e92c86cf0b7a01121f4c6af1e721b4c42585692336180a022c04503aa0ece296800485632bec9be404587660fa402280050a6a307c15885570d5626d45a78bf906622e1a2abd1e3108a217440586110462155c5a19249169118465028b7d24922e0a022c3e9008a0b24592838102b60c843d143b387d201141d988588ad3294c3278aaa87d30fa441d81d487d301140ea83b385920b1c00283e90a0214d40f48b2685b3068c1d9404585c6184402287b71506307c158856908ba21643aa91e30aae2244418836904360b622abc9670aae27d2418c89104621fb442286ab180e2f944188c1891232d5c59c8b4f16921aac588485987020c8415a88ac808b216430d804507020c8415a8891115b1e145928e2e9123186c02281d490b34b5c41fc3df16291ede3db9335107700144de8af9240e204629a832c8f6f184499a8005142e0b723d1c1291b251846366861105c51e7e4c3863d13091e668c387430e1d0d8e82f877c85770d8c45840df813a026406980df05751e3683a8f8104dd0aa67ce82a88f0f275455980a314b51df677f9136810f05d404343e7a4ca04ec28083e707ae237401b4767864e4a323aac53500091d0e57282ab20120b545f4472197021ed4501440b84060f74313840a8e3b2e041a78a328e1749642c783f10d4d1c1652b8ac3290e274236cc07905ba07ec5af46bf960e028c5eb46bd88f249b42a489dc8d4304f46b546098c12)))) (q (q (ReplayFast.packedGroup 6 0x127e16a81fb0dc21b6c7688d8686531a3434886a1000a0c8431d813b05c60b240ad8328874316f40cb43298c464e4c99f813b05c60ca429b8b4109b613bc6688db3093e05841d089788c77001409d91af0c751af62be868e8d434024346436b8412079437086db06d51a6e37e8ed08b9f0d041498e8e865f13242e7432986520cbc5694691800a0c8434686db0e851a3e9578e9e8d1b001419080050ce314dc0e5466f81ae454231dc63b12e1197e5518a85117e293231dca61150a29d41ad8a988c2f276c4e9461180ca01ac65246039bea12c46fd45eb87223d0214ecf3300ba07fc14e937884e7465c7ef82728bbb294c1528acc8bab25fc4b482a512dd174e16186c51e6604d4208911e8b233d8c9c08340853b16443658ce9053a00da2dec1a727350fa636583e88ad31b1437e86e48ac71b44428871b0bad14262848ea88a2f11a428b45559d82192431e8a568a4f513c3108785056a12ca28bce45273a150228aca9506a62752289c1350d4112ce33a84b2855b1b2415644b38d3e393a24ec9d5069e2a0a24dcac713aa492455e44898d56216a21ac8751f8d0c76563854b13a9079e82583a681bb14bc01681e70d8a03720f3d40105861b1418e80050a6618740f34411a70620f4928831101d205620f3c1e72702103e5b4938283cf0c4418781e700d90fde322864d14b10e864bb897512f625c41d0897287d30b3c9da43cba69a4af21e3d39101a90f06607854917dd06de9c881b701a90e962f58c3687430f2421a83f68707198493143758aa6197a1b9cefb093612720d8c1b1181e2b9c5e8436d83da1042174c5d309390ab68a0811f27050376161802b01ba526c7524025a93617540124287a70e35dc187426184020752122cfe510bd08061168201008a091400280ff18e604ec1f382d50a5a05bc0ae8b6e848b03fc100859b15f201140f98f391096204c2d18241878a4022100c0ff038a03fc3678005027614b405b4127a00e00a4811802681ff075411681270d5e03fc100913b078a05a409380ff0d5e080489d8f391096204c44a804d03e6209432a83c5276e001420f846f111227c4143822b05ba4494138420181fe049c002820107c205a685f80050caa05a485f82c5000a13a42768cf129563c5a118c23501dd080609380ff13a2423c10080051e72214c40588490a5a08c45bf924916f108c61a782308403423c79c8b47000a214c40592490a5a2cfa0b4c3c71e5503fe79c86af024e11bc2cd8b0f01fe001420f81690402296450a8e0d1e72214438d865d0d1a129c35788491d8e47040d2928504fe03f4425882522fe44ec355824118ca152c3f593ff11c61d12120c6af22763ce4428871b1096209432e8e0d250a1a3463280fd094e1f1c852420194ae05a600280ff0b362c3c79c884b10261aaca4382010b0e22540b485351589080679c884b0b362c3c35587550e0905a6357816881ff03fc79c89d10d5e28544e941698cba091207fcf3910961ea44e0816913a203fc4df416993ca275c1c189e6824f049c174824f03e605a43748fc30dd6049c13086ab0d5e3ce476b884b10a6160c2c3824110162f6c5f382c523fe379c5ea4169849e07cc130820102d21a5a100c59b179505a612781f31b1e0a22093c22d03aa093c15681f30c96098400286af1e72018c42985830d321a6c2c3880b05122744937836d058a049c0b491ff0f3a0fa20b4c6cf0ad1049e16282010d4e07cc79c884b1026168c1e288490ffa214438d86af1f8630245a389ad181647fc5f98127028a0d64289851511060d0437a83f502d2122461782350d1a1dec81184cb14c50db65bf94a317150ab6127826103e6192c35486af1e72018c42585870e0909863aa81d4849f155c1308aab031b0634022855704c2093c2938aed058a42fc35781d5045a1b444258849104a3b1c1568353147247549468079087628da156c22d0d5e1b444248ec7109620940ea90bf058a2e948ea928d00f210ec5d1418d8aae098479382ad04c2155c793855704c206341278b3b24d90ab61c8824f26f90636156818d0aae098402281d506da0b0c11682e3251a4df42938353217e28e479c86a11096212497d8a36831b01140ea82c3045a0ab413085570dd218ec373864115f228e479c82e310962154096876d0f8a336c30b818c86db14ac8d342ad808a155c546826184c20db402282ad072227ec1ba83531e721abc1b943758d5e0e8479c4261855a0db41e083a5251a0b0c171813d04c242fc1a986eb0dd20e443578f39109621244128ec7081e107c29a84b3142a44ec8ea83cb14520dd45238a2e89671abc5138c5b1461103e156836d07223ce41d2826106a6212c40986af13a228549488a18874b0114156839106da0f042078a0f058609841d2841f217e0b8c09e928d0dd61ba43578f39142a44ec42588490796209476391d517360dd45238b9c881f14d41d243ff8d5e1a3a130c36d055a0f043748391008a25849e086b310962144412871b16ba161c89d826114210f0602282778a56072a02bc05704ed0e961568391008a2a449a383c915090dd64248ec7109620942a98fc71e3a35241ac91d11db10db61b691af027a4a3485f824f055a0b0c1c8837526f90e865c98a1517290dce1b98a1c86eb0e4479c88491d8e212c4128a470c210db6156836d008a0e445438b7514ed) (ReplayFast.packedGroup 6 0x14e6f8809b013a027c95c8db91bd61264195890a803b005c6418ded1a0e20c423d87330ff220d4054887d048609246ef87b71bfd005e683847b008e051c00e801f00a6377c11c8dfd0b3a03641818ded015217e4399801727bd0c0e19d847b008e0fd41d58c39079e17043e48d050fa237ec435850b0a0609466468d7a8473034c22c417f8952129c6ff8d051bf5051e0698ef2820f44fc6fc40f1a0ea341a06cc0d30115029604882390df2090c6ff80a5051a3e6206bc3ab07fa1f6c396885e81a7034c2a180d701b2060433740d9821e37e40698dfb01ae051c07881011a0e0244083810d190637b4032803b088a09446fa8303186a35ec27394451b7203640bf80a51be21a1c39744e790621d8a0bfc10d1bda041c64180d7028e05fc06c818f109e05846a2430381a609446fa8dfb01ae067c0d181a51b7235ec6f8830323c1111608381011a0e034c3fe8dfa867f11ec39c8cba867711246fa41c188a23e9a069c0d301b6326206cc0d70d4a1a8c06c824304920702069c1070a06034c6f9810f1bf2320c28c8df500820eac22240d3821e37e406984a518a237d20e0c33f1bd5034e28180d7021e37e406985190a3a37d46bd83891de2320c6a68f0b0aee1f846dc817f067607049d143899de2094e641822582c213fc6a240d39be2034c06d80d919c637b413f81011a0e041c641803b0122051c078851d1af6068480e417b9de2320a06bc1070202341c0878df9044a37d425280d7028e036c06c80d31906338c6f683890bc2139c1298df302f637dc64c85031841094e06980db01b2338c6f6810f1bf212942a7814701e20eac129885e8a3f140c435425380761c9439687310f961fec41a80a7079e138426f82530c75139e6f68ddf0bf63f94054417b8772113c03085b109fe0fcc64c853f0a3a4db40bd438988de035c0808d07021e37e42398df708f650646f94225902208941c4445f89521c72112c0d718a237cc0878df908f6036c22f8dfd0a32051c3458aa30892320c2f08225095237dc6ff9139284d117e28c844709ce476a06bc10f1bf2036c06b80d91bf6129c41f810719c204346418d071bda09446fa845f0bc2111c28f8f070835147e223851f10ed17860a3810f1bf203c46fe885f0d16480222fc83f04a237d406b80d901b6043c6fc8ce11a0e11bc239829ba0ae37da128c0d701b2036c0878df91bf63384683845f1bee20ec06b80d901b6043c6fc8ce11a0e02440838c8300ca04346f681470bc2090c12882491bbe37ac14d8dff0ab206122f0c0d701b2036c6708d07020e320c0a385e088bf043c6fc810d1bda035c06c80db19c2341c0838c83094e0ec423987a5188a1cbc3e3845e8f4b03643d2483f9bf6040468381070ffb20fc3fe8df6907f041c641803b021e37e425381471ac2043c6fc80db107711bc23d883a8bf7320c2fd8dde90774a5c6f948318e4e217a408c1011a0d1ff6641803b021e37e4253814708e635823d2c24304a209246ef91811bd5051e0878df9028e37f42198830828f1ff408780db028e176408387a4828f1ff406d8811107637cc88a83b71b4205942908d7b028e0e260868dec828f37ec6ff80d701b2034c0a38d0700b60b44674838906731bd46f84147821e37e46ff86851bf6068c03384a90dea37c419c81471bd520ee0878df9085e20c60838c829023043c6fc87fd083e036c62885191be610542178023010a320a3fec41f021e37e42d68df508424e4c6f947eb911a37aa3dbc29b1bd51ed628e8d7a8f4b320c6fc85ad085e44546f9478d9e8a4ea441e4777a5ce313c8cf83590a9e164a373c4691139159e373865d0ace2bf22ddc6751cf90c7e18f87690009164e1c88c5e824f164c14a81268b2732a43bb9288825735d426488e920fe04aa18acce90629009e2c9809f01a603840e28027278e0f8c27b45938ca6080c2c985bb07c6001403942558c92486498382548f170dc48e7878b0d96500418c8f631c991e2e8e782cb06e20c647b1830e8ea714e400247458a6600122b7cacd157e2ad42b78745159e2ad459a886e8adf2afc55a85530a722a7456684d70e8a21cc405856e8e8b1c2456544859cf612146ce474386c229822e7c2c50b9d1cde2a98fb911251c861b7872118c6170c6384721886610c46d245718a9615c238fc09521fd1c7634084e08e233544a4b463f800a1c0a319c52f22960b5c6b845eba7b2157a2e6c2030aad161633a8aa50c4a000c9fc8e7d000a2a6435c86d10bd621fc4258851104a206c319858506be2a122c2ca990c7e2f045b68585120633042e6463f9532153c2c585cd0a1636dc9c885428c670d640028b91177e2f1c1af85870c7e27e431947058c7a08b494245dd88520002102c5dd151907f610281fd006d0006000807a8dcb001419046e3952a0d7c54146e184fa35622dbc6190b6d08f662b823c8db7119428046a187221a5a258c4b1265e221a2f8c5d92461178612288348963128c2388862893f10842f043298e9e1f4428584b1295204c216bc00506420ca4360868d0e860b5c00283210d1a0ca437185f122661b0416a850100c2127c77e82088be3461c8048ab90be11a4600281ca8c77152c48042d7a4b20b6c16b800506420ca4360928d027a244a2dec0ed20610ca692c832886d710cc2138cb086531a4400283210c461a84194806106d6)) (q (ReplayFast.packedGroup 6 0x29430181911b7202a40d4803d0126045c04c8ded01f22f8480e92e504f234ec2e04053800e41e46fc404f800e00762be8df88023001c6fc80d320ee41d46418065000e37e40828df30332069c0d681ab035236e46fd8df11af6024c0b08d45225a10046f6846f090e03e413f8df7075a12b439e844c800f014c00e8df5094a001c26580d30022159405e81c7009e01f464185ad018202740698053002202f40e3807d0182032c380838b000e013c00e8df50486143c136826b1bda40142fd40bd800e41d40d48d7b000e320c0b0857f1a8a10047688f4a80fb00442b28053003a37d425280070996034c0df804f190616b407d807d013b3d2c05e91751a8a11bc00f805b02c2137c6f98d7b0ff20eac0ac8f910a060ff203ec0d3000e014c00881bf009e320c07d8701071600746fa84a500d609b42878ddf04ca09ac04e404f809e1e5c7b94011800e41d400e8df501a6014c0e481a91af606b46fd850b034e36e404981ab1be2066478781cb1876129403580070996320c2d680fb02c23514200913508de37b40c2827f1bfe3e5c33e8f910021014e00e8df5094a01ac00384cb01a606540c88d451b72014c64185ad02c200f46bd81a900fa073c05480a30a0103463b0816a814b06a405240a98352067c6fd80a58a3a0f1a051c38b190603ec04980a327c644a46f88ded04fe5422051c05b01a6416424a8ddf03de0af4132809d9bda50bc6f5407d800e014c64180fb032236e400e8df5094a01ac06985770afe37ec378819f00fa37cc02d9059092a0af405d85fb1bda09943938c271bd501f600381911b7206546a28053190615dc6fd819f0aca05846bd81a9007a007426585ad022e024c6fa83ab01f6129403e901d1ac22f84396827908e24b943fd8ce11bee139426186631bfd014e83a8006803b001c83a800700a6351420081951e96195400e86f10afe1a4200ec00700a635140ca80d3003a06a429a81c8803b001c0298d4508023d2c32a8243032a320c00e8df3008203ec03280d31af642242238dfb1bfa129c0d1850f034e06ac6dc8df1012602746f6827f2659027612e82852a31014e641801d1be610bc07d81611af606a42908c8d0066014c2238dfd013a509ca838df71bfe11c4443932f08bd027664181611af606a4290815d003a37cc61a8c8d00a6111c6fe8391000e0264069840902a644e483f837b1bfe0ddc9d186810ad22b6a029c42f1df643ac54c8df7098a37ec2a984b0803b0edc27f8d4502c235ec2908c35087a499c99f8dff1e0e37f421986811545005e06981d0800f005c6f98007071235ea003c0531a0e034c0d4809d248e05740ac93911a8a00ac0898db90306028c641801d014a14f42bb8dfb000e37dc0638dff01520c2419c40a9a6960e6c0cb81c6814b06a40ae83cb0a6e34a2051c1a902b2007c0a3401d883e028c04e8d0700a606a40ac802b02fe057400b8df301a6113c6fe8391003a37dc06385c10bea2b5429d8d2907950076239801c814702749238d451a0e4e446dc81830352056408980171be610f48728efb1bf6001c6fb409d8a42341c0d4809d00a6055c015817f01ee37d403581a91ece3514021915b1b72060c0ab81130066007c01880a31be206743898deb051e0d1405240a38352055c015839b0b4a327204ec053220202a468380171be6014c04e80a30302351402183e90a0606a433f82cd186a37f492c80d31bea109c49a8df719ea01546418d3f0b82031e14a84c320fd02a668380171be6014c04e80a303023514021850301ee024426580d308a6320c03285210a3a37d42d68dfb0c0624d46fb809f077202a48808df1062a06941428061101a093490440a98302341c6a280430d960a3c0f6819701520e6c19e8f5e815337c462581a50149028e0d480d32802071a04ec0171be6014c92c809d07764de204ec05f22020c52029c0d3002e37cc0e88c830996028c6bd8053083e10cc2d68dfd076e30d42908f070831014e02981811a0e034c00b8df303a2320c01d8ded013a377c8418fe52991027602981811a0e034c00b8df303a2320c6f68061015237dc04f83b910be1c9439887df013a37aa054c0a31af606a468380d3002e37cc0e88c8308e6128c00e40a381a6005c6f981d104a502760f08b6a80a7034c00b8df303a2320c6f680530d1637f404e82251af5027622780d30145014e00b8df300a637f4227809c814706a400281c6813b034c8448dfb094e014c6fe80171be6074464180651bda341c07b8091099602742d6830b1bfe0a040518565015220e43ee84e30486377c23785b1264502a60cf81a31b7231f46bd40a38392072c0cc838b01a1027601d80f729922714395872d0f361fec270809d09c9014e06980171be607446418053018d02762b280a303960e2c1574053883e37b400b8df31a0e024426580d3190600eca64872d211210f43fd8603298e15940e481990356171413f8df0803b00eca6487250e6203dc0538d610302412200bc0d3002e107c217808b1905005e683847b078a132c00b801d013a4404029409d990602741218245228902768808df102fe320c03280f70122034c04e818119761cbc3e380a8813b44046f8817f1906019423d80f70122034c04e87f70fea1f8c054c2b704f20a3c14a880d002637ac6ff819d1bf621e46dc853f1bed027643185651849) (q (ReplayFast.packedGroup 6 0x260068d45000e37e406080e3022e36e404d801500c2036464180091bda005c6fe84330d1620244e98aa30486451c1ec8b1e802f00246f680d91906030400a8061001a351407181171b7204546bd80070b62005c427824304921faa00bc0a92721002606c800d1a8a038c08a8d7b018204141218009083e16b405483b7207a1052004c0d9020a090c64180c1002a01840068d4501c6045c6dc809b022a35ec00481131bf203dc021800701a6022443084730e4e37dc67a853f03c237ec6f584a7018e448c6ff8df1034a1c7a00ac0c1002e0054082cc83001a351407181151af6044c003884f0152323200ac2430142034c00a922f0499038e6fc80f7001a3514021800701b2320c0718df7213e482a071c0d9190603046fc80f7001a351402180a1000e003c05e8df50e92177206ccef1018337e46f98cbb0e661d2c7c88007001a3514021812f001a351408a81171af636e463e93910a3e37d205ec43d1df502360068d45000e140c29094831af500566418ddf000e4d0c6f6401381a6122c6b9809f07720bac0f7400f8a06027c00380d30122004c20f843d08a2112c2278df5190618446fc8dfd01f6218425287230fa20ff420180150b8203642618d7b0a3a37ec007907e8027140c0068d45000e004c05e946d0a4237ec6bd81a327123c2c394886102f5004e0098df9096e120c7f7401380260234641401381ee03046fa84a5001a35140218503000e353403d87650e461f441fe801501b235ec28e8dfb002636e40cf92ac8027140c6fa80c101ee001c0068d45008601ec25287230fa20ff400a80d91af606bc28e8dfb00d6024404f80d301c6130c077800f801e09e40098df081c737d42528007001a351402180f700f61c8c03580911bfe038c6f8828d0025038e003800d1a8a010c07b807b0e5a1fec39391011bda1d342ac8d4681b3001c6a68f0b0fc204c46dc80d78a7e37ea046c0d3011903062658ef10b5902f605e8dfb0182107c25f8efb01a6035c06c85071bf10366281800d1a8a001c06984a70a4235ec16c84d90196341c0c88d7281af107c77d8503097e034c241848b1bf2341c07b84a7019635ec04680a8819702440068d45000e034c08a81a31ef209e447440c18a8602f620f946c816300346a28db90306320c00380d31be6323c6fc84b7013315f427a4053804611b200ec449011500461c88980801b0264008800d0039013e0038970801b013c02980d32056320c00684a7094637eca368df680a7034c8158c831bea014c6fc84a5001a026627f8df280a715f4008404f8a6a0042006c00d00221594003805328ee403c431400d801a0654683400d809e00346f981810022063c0de81c51b7202646bd852b248d02a629085ac813315f408c819b190603cc0328091000e37e404c8dfd01521d3c04e814b094a128c2818df51bee10fc77d40a99bf2320c07980070e5e1c8c90588611bee107c2d6852b1df502760cd80070e9e1d7c4068f6d240a09e41b282e706460dfc6f840998336001c21988610e461d7ca22404f801a07046f9400d801a03cc027400d830200442b280d30132042c00693c31bf237d420f84a5067d02660c080071906323c00e408990c203cc885407f9906001c03f407d89764bd2029c0d308de11ec1da8d06809f3cfc641404184ce0d940b6403b8c5222a46fe4011802237e406984ff1be6014c296803b08de01048158c828083013c00380fb008251dc392872d0f961fec07183cd07a637d41d483ad088e37dc6fe809f284e117c2ce8dff1bbe34ac2f487e880a700446fc805308de01f2029c0111bf213fc6f9804f000e034c4ca93c319060104a3b87230e4a1d3c3e580e3079a37d400a83ad1bee3beca3685030a4237ec2ac814b1af5013e0698421085e37d40068c82807713fc6f980111bf2001c01d841f00a637d41d5807d0112320c020804f28ed0226069902a80fb13fc6f9847b0802341a029c539083e13fc6f980070892111c6418dfd008251dc39287cb00a611c414d4053800e268c1e9860b134100ee008803b1bf1013e70a87248077001c302401181a60044027803b26c6150201dc04f0a5a00ec2a0404f8022034c25b84f4807706cc9ce4027a0c62182008c46f000e042c27f8c831be601040088df52506038c3e7872d10c201ec68380f9225a37b2008c441001712e474f40078016341c0088c83000e37e4069857d004e072484481a91bf635ec01d841f0882112c6fa86031be6142c06b403b800e37e42be8691004f001c6fc857d0016341c0088c83007603cc0698181009e1a3c27b84ef01da128425c84b7097a11bc6fa8df71bfe029c1d887330e5e3e443e3808908c237f4940823d004e1bba027c0071bf2112c6f984411bea0eac22a8dfd083e06042be800b1a0e0044641885f0016341c0088c83007603cc0038df901a61c8c39287d10e6247940538dff08de12f427a4011800e041a005c0071bf2004402980b100163be4641400b800e37e402984871bee124c237804f002206446dc81951a8a045c0c081611af6219405480a527c644a46fd8df11bda12b413f80f90015014e02780071bf213bc00881951a8a014c64181611af6013c0038df910ca02946fd81a9013201f4014839b067237fa03ec0071bf200440ca8d4500a6320c4018df5089637cc1d584551bfa107c0b08d7b009e) (ReplayFast.packedGroup 6 0x37dc04b800701a6003c1858dff095e004c6fc80fb002a31442908dfb1af6023408a81a30ea23dec8fd93850e3e1cc413c82811be237ac6f6839b0566090c12e8c451a0d005600483b7082a131400085408027002406984b909e6034c00484b9091e0eba007c011190600240008df7001a351406980131bf212e4a1e80151af6005c68380f3001e37ec25681a3011a032c3a88db90ec24ab200bc4912459005600484b91bfa49640068d450022320c01e80011bee025c00380d30352439400b907f1bf609e425680151be2069411380291bda03e46094015801212e492c800101a6425c67392811541004e6fe8011190600242198a99002614846bd4013800e00446418dfd086600346a2803d01f601ec391874f0e4e132c92c800901a64e243f081a31b7237ec26280a711d1004600e8009801244fc0048011035237d4641801308564a0c6fe857d1f5a0d246ff8015091e02949f18210802b002464180131bea10ac6fe857d0ab5004e0068d45007a00640c08013000237dc6fa83b1000e009c0618d071eba064400a4009808200640c080091a0e064420f85ad0ef20212020c019030200246838df90022010c07d8040808700046fb80131bea4f9c3ed872d003206040048d07002200346a2800726e201060418c828033004400c81a9001a42d200cc0d3002206a40e3800d2801004e2818011001a428c64640119bea034c6bd80110026142c6fd9089030241d4683913f0011004e6fa80011bee0ec42558d7b0026010420280190b7e19d200ccdf5000237dc1d884ab1af6004c020840500321d443f184610cd237fa00cc0011bee37d46bd801300824f9c20f83b1095600440068d45022a01ac04b800701a6053409887e128f20b9c6fd8db91be21cec6ef8049003211843f2870d03ae3f146f5401981a6026c66f8001003101060068d45022a00046fb83b10956001c06987d30fae1f8c7858461029a04c43f0947905ce37ec6dc8df10136337c00ccfc5250100466bd8df5000237dc0068d45000e320c01e80410022016c9f34011808200346a28c83007a004c6bd8115000237dc6fa83b1095601ac04b8007083e16b42158dfd069237fc0088dfb034604c400c87510eb2074c3f187db08c21014940866d1ef203e40798ded1a0e097494f40419906004c6bd8df50a06142c6fd81ad0aee01049ce85ac808300346a2803d000237dc6fa800703ee37e407d807b0e461f1c43d4013801a35146bd8115000237dc6fa84ab000e01046fc80431be611d4683907919064a0c0098dfb035a15e403e804b21de016e3eb87db1e161cb46409388808735ec0208df908de112c895404188de00046fb847308e2341c6f9805b0ffe0bb40c08db9008203ec0bd4041833600346a28115008203443a840418336132c0068d45022a00046fb8df5095601ac04b8007026237ec0d68ef1190616b401e807b014602743914017885637d4290943c8023034c777400f898a15cc22084f68003034c0008d07001e12dc2438098801f003c6f9809f000e034c6fc8043002e320c03280fb28ee1c8c3af807f011237d425f94271df6111c6fe80111af602a4077821911d206640d58dfb1b7205246f884a7008102a60698007013e37e40218017011237d425f94271df6111c6fe80111af6003c6f98c8328ee1c9c053c0e91bf2320c07d806501a6029c6f881a1015205fc67294d91bd502a66fe8df9000e37b4345897e814f37f46fc8007054237fc340897e802332340d4815d0022054c1bd853b0ed24e8a044c007001e37cc00b8c8328ee1cb43fd87230fa21c9c07d8065008600046838505011235ec64693910352007c6dc8093014e067c6fd84c11931029e252800f1be6027c0698f9704f203bc2618dff0e3e198c1408deb093e37b4237923e81131294021807f000e003c6f98017190651dc391874f0e4e03ec03280d3026237ec29f82191b7209e4049819b1f2d01fe0068d45022604541284043801e37cc00380430e4651dc00b8c828087140c0078df30fa21d3c4358df50a3202346fd401781e200060078df3001a351400b85030002010c6fa913f1bf2002407b847b10d61294210818103063e446dc87f90b8e082a021c001003b034c00e4001802e140c0508091001e37cc0068d45000e034c64180f30086060c6dc8001097e0ef428c852111d237ec6bd8279011a04540d18f0b1ef21ca425a8f871bfe1e546fe40019906140c0078df3001a35140038df52506000439187d10e9e43bc066860327121ed2021cc8301e600346a2800f1be6012c00380d3001212dc2be80432506022423784f48087002400b800d1a8a003c6f9804b100614642378dfb014e45840464017801e00346a280171b72060c004913f0086107c77d9282808700340078d45002e36e40c18009227e320c6f9804b000e022423780b0802f02440078df3001a351400393911af6045429f8dfb0346005c69b82792a4637d430181310a161d647bc87db01e603d48778c831bda108c21c8dfc802f4e446bd853f1bf6068c0068d45022a019c048800f1be6012c00380d31bf203dc00b84a71bea12fc77d88e9083e112413c8f4d00fd005e21084a5002704c428587590fb643ba007c00d1a8a001c0098d07001e02f46fa94391bf2002407b81831b723bc464185ad00021c8c9c88d7b0652035a00ad0e11b71))))) (q (q (q (ReplayFast.packedGroup 6 0x11a4174409993a62b3407f839128020204549884b06a6204c5ba8a81235e07cc44a8ad6810f021c562809915020d2c333409981322aec04e854f233e274c87e87bf109a46642978ada813b0d8435d89f70dd6472204cc361010e2b142a987a10d3a4c82043c36107160b9c0438abb028a02641ad8a81013a153c2b08719057e16d204ed19f0133021c55d89d321fa1efc4268ec50a6e2b6a043c38b05ce14c40ea8ada80ff01fc04f8099000a2a1404f8743013a021c03f897105fa04ec2978747054e360c6c9409f810e452c03f407b85860c3c18881df00f62d2a04ecaa300fe17b40528a970146027c54e864514c21aec0028a850e8602740438aa10cba23cc1a592e714e902960528a4d013e021c03f85ed14c21aec0028a850e862a74465822b0bc62a82052c07f0bda29840028a8506a20a9440c8aa0814701fc2a485371535027e03f808d010d0276043807f0d562a74046c09b0555021e0468a61010e17b403f408d80fe02342978a98811b27140468005150a088439a408d8a6e01fa043c087011a2cdc54e408d84062bd2043c00500fe021c2fe808d01370c6c04cc52f05ad02365428aa3138a0d4c03f852f0a6e2a6454d88470b5e07349a486b90442152c1068c332071021e0028a85138a0d4c0f9807f010e080c54e8aa1262a152c2a68a9b0d362a5a043caa3010e197a03fc005154a02340f88a4d154601fc04d408d81322a6c55285cd011a2a7204dc649250a2a8204cc56503962a9454285db18ae29d2046c005150a2a942958a99011a172c53a408d954a166c4548f39131a2a8a043c65d154102061c88f3880fb0fac38b406b84861e1479c884b1026213415288db0d522bec558802913a601ac2ab8087027622ea035c20500a30b0c0678798807f0dbc0b08d6d085e357a01dcd91193e05846a7401d801218a416282df0dca47ac313400982760204162800500fa009c01f832f00fa009c01f82db058a42fc002843b0c4e19d4278803b006a397c2c88b17003a225c52a8a8f00122b4a01dc07d004e0b1485f843b09e2189c173803f05b63e9c03583230c021fa466e81e10d9600ec2c28051129900fe16290bf000a00fc523927080fb01f478286e5007e48ec83d808c807f3c1437282e7007d023685f860081131514056846706f501f6121806b217e0b6c10181fb0c5222a40448263046a18044548629058a42fc00280330de21c0c295807d0876088c33a84f11cfa0074821408985b638d416290bf0646460c1a38e1d024209ec01b878d000207647ee87891f66084c2df80070b7501fe55188c3150900fe7d382c50b7201ac03f88a90c4e0014041803f15a22b4c1ff8ac8807f0014035862700fe22a404182bb0cea0b1435886d1109621244128ec7000e37a401f91d5154100fe35886d110a2206c7278cd71c2e09f401f81f9053e0472041c6750a4e1a7c25982431bd2335c70b86e10aba33e203fc6270b36155c56a8aa515b61a7c33a86071c9e37a466b8e1704fa4d9a03ec2c5000a06d431488a91b360754094407b858a47b42c8403b8c5222a483e8e1d1c6a347c44d803a80d70b140028109056a01ec782825b04060d1c2e78629115201ac782938d00ba42fc09082c5087619d42788e7d129a4fe203dc0050b7a3ffc16290bf0dca04341bd87b080d716f47ff8111223633948fe402986aa00a2032c6192611016e3f481ed04e9013635f8a2a8097197439b404190da1c22009c013007b14e44c040138a5a004c4d586b3007a01044d9822d127a25942a9854b09f10106296801313561acc02486d1109620944098041083e098402591cf137608ac9498895009a07cc4f8947f009f11bc0c6404b8a5a004c4d586b3007a012436888531016012c92489648097010413082cb0a6a04ec95d404987220982020c52d002626ac3598049136601048c94049927a0122020c8130092004c13083911376010444a40498026263c01e8965069e01244d980ff0722252423c40498026263c4b2834f007a152c29689ab0d6608b4369855704061e7a021c539064231ca020c1f314cd00f60098535135d004e29a89770d5e00f411686d110923b1c00980410e124bdc4cf8eb7136d01061f2852d133626a43288eb70ac6269a009c22d0a5a0104021888f13521abc36888491d8e1994428871b1096209440988950026118c57e87072382159c40a948909ba075c19285591131010e02086af045a1b444248ec7007a14d429685390e124bdc92c899f136e098405b83d524761802020c6af045a1b444248ec70a5a269438489b0807b13542a4852d045a3c740098553135100a62a6864f0f65009e0188f12803b17040dd4019a9a2150200bc55326350056267836b1d0a10ac65940138c7a197438a40118b561402007d24b0b924f6c3ec4007800e4112006c1ab28c5002615283510716090c78282b503e630b412a40078cc219745684001801a00446418009000237dc0038441087a37e46f994770e461f1c443400d8022320c00480d3001a37cc027842f1bf212e480b400d80120edc0078503082a1314933800100fe00349c88546801b00242628dfb0022320c281943d1bf203ec6ff84a1001a00046fb8097000e35ec0d180131bda0a0437a8f751be20b9c9c68a7e802737fc00484c51bf6034c19c80ed222d003e0068d450022320c03280090002) (ReplayFast.packedGroup 6 0x8ba042c08500c6270c03185db138102160318c5701fe020442a87c51386090c30b850c80c7060407f864d00c60d541c881f326fa152c9fe8a8b010221543e285110051018e0c080ff07220d5432686970a963ce44258813112a2b0a027c04f03e6021407f864b0722018c056835506ad02b604289cb009e07cc3258fc301fe152435080ad1419018e02781f3010a03fc3258fc300c6278c056c6c90e1d018e07f83910c96013c0f9854d0d42149429183530d5e020403188530b06202c90f9249141102162378aed234e0214575820508de1aa41c987bd15f220a2042c64f08de469c576920680ab0ddc5b3403984ee00862968019007204ec2958501032e02d402a86c707662dc49ad8529010a0edc01040558a5a14bc00c86e5007204ec0cb80b50a5a1404778852b0a5e13bc313807f0022136c4a68521041d00e609d852d000a00648ad852d007205dc00c81d50a5e14ac592808500aa195405a83a11c461f9c94440858a5e14ac38192de80ab00641c0852f064214040c0852d04860fcc01080551a2a0a0c4048ca0807314bc0ea83210a561404011932507be0edc9578e232026069c042838701a202b401c40d18a5e4872066ce111c0a10c464440c787ba1882041c03705a251a200cc52d0106006406382c30d960d8c804852b0d21020e16180830a02496428940838032031c8ce8005058647b41f98ed10a5e14ac38140198a5a0062010c8d30a01006616182e3018e14bc16186cb0032195494a802101063cf4068861f0b32417c29584ef1f4e0332068c0050586037c28940cd899a01fa041c2c300324a54365852f0caa04ec004840b280500861618019252a1954063852f0d960b9c89892110a4201e40108317201204d4002949b0876000c7d38625049e105c2de8082804344c479e85ef0b310066161807913061b2c01080191e7a180200cc0211306180400c86cb05864a5401084ff0b2e07b48dd912704ea09c424b90090205032e74d8eb3085e335200cc0190d960b0c18b92952796008429589830a5206e437883990c0207b413a9415052643dc0e5402185864a5400c84ff0a561b2c01093cb062e0e6402bd0090395008616192950b2a00d4148401989fe4024295852f0d960064010863f1da1008601080568033260c88f82c302aa1b2c7ab92c5068200640f692a10c01031e16191b105864a54329820313063aaa010c02106d90316426808081874ff40e540c1859e17bc1f440bd960e080458040b789ae15c2058c48f09dd02b659285de8137182c56a400f8516003a046c20305b9012e384887310164922020c2030bd900f60d584c9070d004601e80b7008200444bc80290c8a221409d84fd05c60b7c28083e10ef6026c40b898110a202b201ec029002225e4306860b007a01fa020c973017a02c44b980bd011a012c0088979005225cc4be8489008102f600889790052191405b804b1302182c79c884b102612244bb813b018a1d543bd9352816f2564025801112f22214009807f016e183c07f82c30d5e3ce4428881b0052191434489770a5625d4151897b247647b430081dd12f902de4c08013000a25bc4ac801112f200a4322807f0d562ca4058c53712ed012e009800512de0d2c4b6835312b218cc002896f069625b41a989590eee2602008c04b0a6a0042025c04b130200a42e680050baa1c144be404b8a6e0046008804b011b14bc4ba404b92ee02344ac854b0052004429c807f12ee135c025897c811b004429c808c815b1b5479c86b5072225aa008c9812332212c4bb89810d52155c2e68011015a2562008c22f027624f416a80110a7a4a5437240ad92d219ac4be406b8636174a014c029152600ec0358a6e805300a43a98ada807700a456d875300522b6c549803b0a5e2aea054cedd0539026635e87d4807700ec562809913a60d4c054838f1c721eea054c02915b61b1418d82c311b60d6418780a706be2a02053c2c3068230a49c68f051ec605f402e843a8133140c0148adb0d8a0c6c16188db223e3ccc09b813308761042014c03b158a029c55d8553005202042c9884910a60d64763880b01322a4c9768f3b150231fc4e940998d9e00a441b80988053029c55d8a6f015200141008acd045a24f435780290da102a601d8ac513122a4a053c6cf0132029c54980a914de080456685570406466442587a914b2039418340a9814e2a4c36788db05860c6436593fd28020e44123813328fe4a547578d6b1dfe188433a90df15ae0a1c5f140a7814e176c18340a78d9e0262052c60b0af501f61a8807c8147165c10e409f8b1e16da04ec19b2889021e016825e80fb19248c2403b807614dc04c403b80760274549897f010e501c537403b807629bc04e8a9300d7021c4bf403b863600ec56d83910b9a2b3409d85010d5e0f1489d8ad68077027454988db14b20ad418d82c30a5604ec56d897f230e2aec1c88ec51096204c04f893d040e07fc80493a51a9600dc03e85b125e60494035803a813f2b341fb877a813b071404c853b0009026656d89d3013a2b3404c80ff07220204429880b013e2aec9248ac50eaa2a4c1a98b75150214d4004409f95b6027456680ff0102212c40983910d5e274c56b82bb112a07cc9fe852b1526399c562409d95b64664014c5cd14b20cdc0ff82070d52274c46d884d00522ac432883eb00fa)) (q (ReplayFast.packedGroup 6 0x24644a091b30f561fc429d892500c61a6c4964063812e02442a6918e80bb014c041809f015601744688053012e025431a882d0ee6018c44f80ad812602441a9854d0315018e46f85371255017603180af0c7a017405688a4815f229c496917922e23242055c09f0106254c055893311be02bc0298097012a22ac1a9854d1aca4b7c4a740af8dfa251a055c05300c602ac45580ad812e02541a991790ede1dcc41180d281571904499409f8106021448c89111236022604288df00ba14dc48a4083810a22e405a808311be02140478093012200c400f803305a605f45c2939f237e02240554083816a237c7688655236a02140478097012a02dc04f80ad0106220c29f833d28ba2e6471480bb015d02de23483db1a7a14bc28b40b591be014c32a91b521ae1504234809f016e035c05a88a712820d4c2a591790ed61dcc3b88ec7101e1f0c37b87750ad9035e46f8655236a435c2a08469011e035a05bc8df0caa46d486b854108d2027c04780b701af1ab435b88cd017702b41688912813f237c029808f012e0254455894712a6257c1a9854b0ede3594411894f0c7207f404f40b78a82435c46f80530caa46d405a88a7128245e42a98773126e203c29980b7124902d623488df0caa46d404b80951bae0d6444180ad8166195429c919d07da2fc42d44073816a023c0bb81c311f6210c0de84670461014e46f80850a6e315c039831b00e6014c04980970122346406c8dca80e7014c0398097012202541c080ad0176239447a83611c42349448782a51c760a3c7f440bb80e6014c05683810126025c048835f1b9e064469240ad8126239c48388f7069a0da47e087af10ea3ca42a7854080a701cc04980bb0a9e014c05688e7120e23dc1a68fc11fb2233a056c0530176153c03980930122025405688b523664d643d586bb0f2601f448240ad8126025405688e480a7014c05d853f0d8a023c049809125f204cc18d82c30bda340c9508cdd10cd014e05d853f00a502ee0398093012a02ec47388e523661ea43de937a817702ec04b8091012a035c483890f00fa1e3c76388211066243206bc0bb012602541a683330f521ef43d5882301ad037e048809512a601f448c40d7812e02541c7891b0c6a2462069c6370d2a1bb205dc0bb0a86035c06980d501b3064c97c40d381ae034c06a40d786c23ff206ac8f706be23d2069c091012a0c6c68740bb8a8601cc0488c591db63c5411e80e902ea384c36186c50d82057ca1388cd0176035c06986f51a12172469140d39a4e34cc67f850b06b902ee039819301a502be33088cc80a7014c04a80931b86210c0398857056a36fc06c8dba80a7024c04a88430986014c42b8dbf1f7a19ec6de829501be36ec36e868b1b81014e03984c310860404378848d00a602ea055c31b1a0501ce0558073255e023c0bb88fb012602540488d01046e02bc8cf934902ee500c3619408815f1b9c8d64073815e02ac071808f032e23ec039846901a9038e047812727321954768817104e6038c23482eb0dae280477f88c481c7025c0488d251a6a1bd437980e30cba037e06f891a81c7024c04a890d26b2246206fc35f121d035616d82ea815f14bc0578543035a0352057c0e30205027e04f88cc8157064405a80e5020a03c448d893301562a8c26880f506b20d841af8905258a243a055c19101ca0414078891b01260254055890f23661ebc43a855f0a5e24ea055c19101ca02d408280f1126602ac057808f012e467c40f89530a9e020c3208f59119a151430e80de81eb04140558093012e02546ec8dbf1ba20a6407a919f098206e46a140f1816a024c04a80f901e2041c0848dbf1ba20a647af41098126025c04a84d5121246cc3d588230c6a24b2083c0b5020e13541af8908820f024c04b80951bb236fc132825d08ae1bc46e38ddd0d06373436f8dda820b215c2a240f181e2244207cd40322f64b9a072c191016a025c04a8915128e0394a0189410cba18d48bd882311fe21c463d40e5922a024c04b809514f246cc3d588230c6a2502071c0e5012602540bb80f901e2038c48d890f0a6646cc1af893b0f5e10d2081c093012e025448a8941128e18d441687af236605dc53c40f981ca134407ac5490126025c048809501e2246c4a9890f0c8246cc23f87f30f5903c604980970122025440e87ed1f5e017448691b3123103960498097012a2444499892d0c6a20b43d7817723662422071c921123a249402e8aa281bf415c42b83b91c610366342802881af343469c85c91a5d034e9c7823f058e0b8a068c42500fd02b647086bb26b102163a988de80d7497c31a40638a961524452405d812e024404a881d234218d2028c02b00661b64193403b80762b54028801900d50146028803b15aa17b497c805d0d8a4332028c03b15aa17b497c86c5063643d416181ff01521644207403b810a2954028808110aa1f141a8803b06b202b41c6403b80a2018c2ab81f30102212c3c882c3068208ac417803a815b0a9401d40858b9a018e5648ad101021abc50a803a80a31e2c547400f80a208041c882e70d5e018c32682430b3602149fe800528020c6412382c303e65094104841f0a5a3f0c76b82ad0002074c5128a2f0d3216245b28553001e076a042c051106e0802028c0ad0102212c4098391010a19341218050815b021412186cf0642) (q (ReplayFast.packedGroup 6 0xfc1a3806905be4d4c04380c902e604aa034c3b70012013685f82c3009900fe1db90bf058608d4077803f009b0c6c36c403f876e255c1618237000a00ec004801f076e00149a9867310ce01341b183f308260dca01dd0bf058600dc6b4802f80be17b49a94023807600cc161802f0046291c1df9295083603ac06d80050a0204ec0e3403b800a024c01d82fd01163e9c8d790d280770214049808f058600ec06d8417082a14640b291390c560bd4281800521a60bdc18d82e7001222a41b780cb002200fc66884a7012d00ee042831b00d200740498005293601a41bd84c7098a128404282f705ea023c18d82e7012a140c209807700761c840538009012f025c04f8c8a814f181c014409f8082032c62e8cd7034604541458fb101fa440464f4097808210cc21780fb0196381c74e803f1abe068c14594b0812b1064037871680ef033426384c5097e0b9c281841300761c8404a80771d2e170c74c409599a6170c6684077864610c40658eb51d6201dc715833d1bb604649538ff919f501de14581d90c5a402a034c08501260bdc17a808f06360b0c00282e70f46105c20a85bf0a06146404a8f0726f244e431580cd0cee025c0348db3086231b2034c077086201a40d180ca80ef22a4668406980d210c40658eb51c5612d4611877f1f663c2c38f8077029d025e02082e71d3232f474a8da5051612d40d1801100ee3baa04ac00501261e8c20a85190a06105c2df808505ee0bd4047831b05860b9c75d94b523d644e433b809521e60104454836f019638947218e070346129c0ec80fd25910256217842d06de322c66a81e30346129c66b80bf1926308c0ec8fb329d61c7c63a80fd1fc2327a049c093082a03ac04a806d0a010256049841912ae0b0c2f783168127255c1618521062e024420b80ed1251023e86d9127011e02461618521296a179c9a2408f800a043c25c949b06f615f49d14089a3fe163c1044085810a255c89390db01120014a4d80c10586023c3f482dc811f00143a340859a960212044c2c30bde0c3a042c9eb010a02243118419082e038405485ec811327ac1618f06810b27ac161862723d618a2041cc4d28dd01f677a8c5280e70044035ca6b156e2b040a287a10aa61a7437d404d84c62232023d259008e0f942804047808e153c1f28535127a0f742968541036e018c234846b077a519c03582db009a186c505404d8cea1a7c6908485009901ae29a852d008e153c2a08063073e0f742348bed127a11743858ad50d3e162c318882b1016126a031c52d026a04f466e8cef05ba018c0354047826a04f429a893d0a5a011c66e8cef00fa0b72023c3e50a6a14b449e83dd0b3601cc023807d80c6072a039c5350a5a24f40f44047875214d420f85430a8230cc7318469077a2fb4a338e6b1a3a011c1e887cd0e661fe40398e750436129407b847b19762b7c26f40739dbe34da035c93d00cb14d40e540638632001492c83e5142e1404366813d026a110a02eca450cba290a029c57f03950106020805310950106035804080a71fbc031805d00ca014c496864b012e024429a8925079211f4269895280c701740328053125a192c0208063045a025c04889410a923ce4425876d0fde45e42408241114d014e02e804100c60e2c02981d480cb017402080630716075402989530082018c1c581d50d9e024404a808110961e4403e88ed0caa019438186f080cb0104031838b03aa024c04a808110961ea48d9890d01221e4403e88ed00ca01cc45340658082018c1c581d501260254040884b0f5246cc48682cb01221db4409805d0c8a08b41a98065119a1b2435385830b3e0f1415c818680cb0174020806307160754040822d0a5624dc428881b054614d4492405d8082018c1c581d500ba252c040884b0f22037c2e688ec80bb0104031838b03aa0174062882680bb0104031838b03aa017402080630716075404188cd129e020442587a900ca0b2c8f54083812e025431c40638082018c035c6d50d5e0102031c8b91096209403185511096010403585cd0aae0b140f981ff0106251c47880410d52254c62b866b1155020e47880410d520254073893302a21854455406b921e0104425806b0f22024404a85cd27fa07cc478834d04b2190c4a9406b808217343d4890f010601ac4704083812602541a6833505822412035c093012a45ca031c84b104a025c04a863511a101760208097012a35e40404053810245f48bf4041810a22e4020805d11be014c29b88ea80a7014c04285650395017602e88df00c645e429b88c680c71dc43e18063115e43f402e406380ba0d4c02088df00a602140478093012202543628029054a01f415a87930f820e341ac831b05863714188830f014e456202ec053113d0106020895300ba0104042806300cb024c04a890f2366246a031c041012e02543d5882322fe18e446688df00ca253a020c05d00a6025c04a80630082229c035809e8083024c04b80950a9601048bc876f0ed6208c7d7863523662432020c08511be025c04a890712320d3c3498d6506d20354020891680c7017404b809500c618d441687730f5e020c04f80ad0111027e02980850126025445091b31145020e04188df010a244434d89148107025c04a8635105a1ebc46f8093236629e434d890880c7021402e88df00a6024c04a88a7121a) (ReplayFast.packedGroup 6 0x16c9498895078a07cc804824e801f4ff4123804e800300ec10080811096204c1c8800100c62252000c06f0c8a003c01d82010102212c409839105ce166c36793fd2802091c18c81f3284a08244468c790b4600040e981e50036387431086c900c239041bc80710f061f6c03b86591faa01b203bc3911c3a0204428871b014a387c28285d91c3101c6040884b102631e4173821480df003c01d82010102212c409839100c6225458c406383e64ff201dc03b001f0104007403b949600ec031804916e9018e52482610722166c01d8063161e4df2031c04118ae016c13080811096204c1c8824f123e0a2202dc00d004900ee374859b004a003402082610722020442588130076299c067870e802b1d8400a4057801a002202ac035010d0026002800300123322029c0030d19014629c8002802f24f4012400d8a72003400b805103a9005e02b8535039614b429a80551d6e015c03186ab00a62c3c006801700b60c748cd8807093501a643688071126492402e405b817a196c8398b0c802f1bac1ce839713aa0d5405e80171619014602a8eb700a62c3c29a805707c214040968013001a14b411682611e722124429884d1d8e202c03486eb13fe014402d875d147501a611686af161e1b4c17882291689018e60c8c17180e2fe4317801680b701449be924913fd014e02b853507c2072c0b4800d0a6a015475b852d00a609842b7405380ae015475b8013001a14b40298a8314e21274198405787c2402202ac05508aa015c23483e10a024964031862080af1ee431040558a6a0f84296805520ea015c034845a80af14d429684e9090e23542a040558a6a0f842809259001a14b409d813d026a1b340e580550caa05a4a46805b05dd01561f08501027a496409a87110a5a04ec0068d830a6a2c3ca2780550d523ce4130884b14a62afca4389cc80ab19d4094869f1b6d014e55e8261156900361f0800d09d6015c029800d09d213b41f0852d280204f409a93fd0632015475f84550e2101561049425005a01547264053801a13ac1f090090a0204f409a81cb27fa07ec02782ee801b003432a834320ea0f84037805308b614e4063406f801a19541a180b307c24edc2808135087501a6a138541098a2352006c00d0a6a299c061400d87c214d429c850124b214b48ce82c302760b6c09a81b7148e01a472f907d0c420c34006845b1e1e1072034c36719b90186161824727fa0c6483e914080bf401c8aa81ce80a70f84296844113d9014610086cf0d52288c05e874117ed013e18c878b06e21b2403d404d80060b5a020c535004900fe29a80028077013c503402f808e000a015c5ff0135009e5c7865d17190096002800303a9008e3238232803f001400182430f0a29c454a800504860ad431488a900060d8471e92710701006e1548c22803301041fd401580823fb2001c07f003215f400a802305b6007c18d8003003613340028629027e155c3298785056a1742011c0030a01007e00a831b000a10da00cc003000a015a00ac0030036001404c82fd223d000e00f8ee9003e1b2400182c3000a005400c802305c2017c08f86a7004a291a011c0230029006600c8023863618a200cc0610d920b0c82f80512476009c01b4015803e006c00182c30146008c364905f04760bec2fa82f7000a13fc00c801500c2009c1f98b4b024e014c768401985860062011c6c905860c6c06e8bae803f0b0c27f82e30586007c001802b05fe0d8a00fd3930006006c002801f004600ac17b803b00120b6c017403ba726007c001802300560bdc17f801b0586001435385ab235e00be2ab86750d3e1b8c28d402b858608ea011c01b063615a44a685f3023e4be200fc6270b6217b200cd03505c5005682f800526124d4c90886010caa260a001c003058627f2001c0230636006c00c86cb0d920be400f853d000a000c14b93930d7a15dc00a85090cea00aa00fc01f00321b2433a401f8b66008c18d80190d920a5c17c86cb2726006c29e86f10b0215d4284801f005d00661618be900460c6c03090cd0586018482f83f3003200fc29e402f802a00ae37a81f4804f0184002802d1822082432a898a80470b0c00280230d924504188949b05ba1b24161807105863b3c0284023a726006c1618023062246a43629499052e2534a1c853d0ae61502011c2c300461b14189883d0bd9008e01180092719008e00290d3000a501c853401f87220c0200dc03b004e008c1db89570586001400f801b293635a459880368037008c1db80050586255c00d8027007600ac0348091082d00ae00f83b712ae0b0c0028bc900c200ba00fc3b70036255c16180050056007c0268217267e1e8c18b85e7165d013600d83b712ae0b0c002804d00d303b43d184131d4501361db801f0586105c00c8089251900ee01183b712ae0b0c353802300360edc4ab82c3000a148410b933f00761e8c2f7858f269650c418d853d0ece00fe32a908a804f008c00d83b712ae0b0c00280270b2e07ac20c84170f46148418b403b842e03ac0ac4027876e255c00ec2c30d4d006e1db8957000a00fc00d80270075006e00d804d098e0b0c03784f080370edc85f8957003a17b497c81e5003501361db923b082d00fe1db803f01b6006420a403f876e255c002803f01d60df481b8179046e00ea01fc3b7009a42fc4ab82c3000a)))) (q (q (ReplayFast.packedGroup 6 0xb60028047002e4a34164803300421b343be401b804207a49f78542802f001400d8c57002e003402c8021008e1d9c0ad80010eaa00440168031006a0104031805b028a07a467e4035807a00843d38807019500c662b8090805b001400b801b18ae0034066401b802e0014006804701821d5400086ab0022195c00d83a318e5005e002800d008e03043aa80010d56004401080170036299c1f38c730276360c16a8b6e8037006401e801b00e229e4045947100dd006e01e80190042006c01680ab014e51c4054402d807a0064025806927fe019200bc02d001a011c06080190002008485f82c518ae01e400b803100660f5c2ca84070786056c280845d08d60b6c18285870042004401a865d0c6220ac40580ca806b008405580611b3201c2018c03702fa00fa016c02d03f6005c01883e700aa00d4044c00d1629016e02d807a80bb03a4792405b8aa6010200eca7909aa01b200dc01b003a1d5c02d40578006018a027c139009d00fe2a292dd0a85005e0128005008e009400080ad002e1d540424017804a001400680210032315c00b8099012a012c0474017804200642c38c57007a005c01f822b262e20ac405856b0f3a154c055403f804a15949fe80212666001400682c500f2006416e8c5706820d641ca826f0172087c2a0845d1baa18c200bc565004a00141628079251a008416e91af025a006400893fd18ae00f402e8017016a222c353803f06820d1c1ca816704de02840c48773101e032a01fc021025a08dc2d384fb104e20ac3ad880b02c61e740a280aa804b0084044803f000200640568c57004a0b2c06485870d56315c01e8841108a208c76380570d7200ea012c019011200fc056803f0002161c3558c57007a028c420884510463b1c16280570d760092051cc570191022601f80ad00021aac62b803d0112028c1a988290186315c00180210a6a02ac0348070818700fc0568c57007a000435580a301120d4c0308361213900fe101803e804314bc06180010a5a0084057802880430ecc29580e10042072a070c0c30a5a14bc07080050c5202ec15a86e51c69030e297852d01c21b94296852f01ce14ac8d580c314bd039e1d9813b04ed03968ea801881c70d7c85740e18a5a000a06fc0bb1dc101fe210807e81bb10a403f40db885e01fa06cc43300fd035e215807e817f0fe403f40af8c1a01fa023c539008d027e00180b2812f197412540579102474c8e0403f805e49c201ec057017e02442a68099015e00fc008809f1b0605143aa809706420d8401e8d9280af015c0068005000602fc0088049007600e41ad8024817f14ac057c0d900321974057800d000a000c05f904701ae01ba06cc0890a9601c206bc54b003500060008ace805f000401740278002009a034c00100d1007e000801e808f000402340d580024dca02ec00100b9034e00083c0819f000456a40cd80021e1a065c001093503260008514818f000430440c580021032061c0010361030600083ee817f00045d04075800201d205ec0010b1902ee0008784816f000460f40b580021a7a059c001164902be00091e2815b000433c40ab80023002054c0011685029e0008b7c814b00045fa40a380022eb204fc0011671026e0008afe813300045eb409780022e5a04ac00117dd024e0008bde812300044ea408f80022882045c001146902260008a44810f00044f4408580022b1a040c001163901ee0008b0c80ef000457840718002303a037c001169101b60008b7680cb00045c7406380022b72030c00116ad016e0008a0480930004541404580022aca020c001160d00ee0008abc8073000454a4025800229c200ec0011455006e00089f48033000456c401780022d5432e8b568027000458e865d1635000600085cd0002004c00b801908de194462b8029045a3ce4428871b004a0f8c00d85d713a100660098c57004a005c00e8565065a14b44e485530f01005e2aa805b002e0d54527919910a6202c00e879d0051005e00e854b240d00060008017139a315c00940178002466400b80290716212476388510e36212c15d88c9003a1aa4a43822d00322b2a00bc001151a466442682bb002600743548c570e7e2732009c0130b9a005c4de8025001a00742b28017065a08b42e682b08027000453d80130002273400e8025001a2aac2a486af17960bca009c025000229ec2968013156a176c0a08a8d106e29a200ec025000200a40208abf0b9a2944324800d003a272c1968355240d00760208001002e2afa00dc9cf1d6e271a000c2610002192c1c880811096204c012801d0036019200eca670ef6501a00dc8370002192c1c880811096204c02d804503e622542d0858323960e44007801d147e49bc5c440018002080441b80010402500409a805b048e006c127860b0102212c40981f3112a2544497843a8003006c322860b00b6000407f824f010207cc42588130b42160c4a8801d8d920072000c2610586020402088491d8e212c40980010092016c01c801b0c16018401d8b9280c3462444a404980b6006c30581d501020b2c4258813009222540f99187049d013e36d86a680930754040884b1026016c00d86450c16012412781f312a2168436485832811012602d800100722f5435981d50596006c8c48241244100ee5ea8bdb0abe2dca00dc05b17d6012479c884b1026) (q (ReplayFast.packedGroup 5 0xc06280010d5600f437687c5003e021c01a800f006d000e009803500420064018800300f617ac02040038026000c00780190062006c01a835f18ae02f400086ab2432008c00b401b806a003400086ab01a6038c0404019801e315c05e800300ca14d401080a7001a00043558a79005a007481340138006003c01280130086031a009c00f004a000c0068021004e00f492c8033005614d406980190cba00e400d80131e624e541f340138032197401a835f0026003c02f8e888037101c21e801a807300d40109333266100ae01a800f004a009c019835f000614d400bc0cf001a004c00086ab01a6005c1ba83a50056024c23b82688067000c00685350059009e0138085006314d40014027801e009400680010d560084018806d014e009c4344031806a0d7c01a80010d56427200fc00d006a000401f801e800700240078003070218a4454804f004200ca006c0310076003c0128039001a013c454862900a63962018c00f00760094006803080770034010804d001e02ec4548629024500e6006802124ca04ec27e804d05bd00c600183808027004c0108039007600c4117403b802604ec932800f201200ec0098c57009e004c62b800f0006389a021d00924ca04ec007803b8a6a0f9c77b816f02ea4aaa01cc01318ae000401080cf0072029c05f90090a6a00341e28a7901aa00b4036864b023615aa01cc0cf001e00ec05f8535007217ac042403b804200ea018c04d0047003c5338043064e1b2401840138046004c01a800f004a012400780c701820004355803d294100d600780388047004c0078035004600e401fc00f016e031400080bb01220d64355835f009201148c1822b04ad008e0078013018a0004355809b0102021c01187c5001e01dc01bc0bb19b500d600980b7001e031401e80010d56007c06f8076803f00a401e86ab001e486401c4013807a0004007800d006a031400f8013003200a40578096802701d400086ab0042010435c801311e5007e006803f00fe00dc0078035018a00f400086ab00ea3c04007804b00ea00042d181f3003d013e007809e807f00a401a8037007d012e03b836100ad00fe03a800f018a00f400086ab017646e201ac035006f00344544035806a00343144035801e00940068021000602cc1c08033809a3962016ca790a9201b200dc5010d92013c58a4017819e008404c80a50156152426a802b0705003e00b8319000a011c00793a9289e188433a80b51cf9003e00b8319280e003ca0080890009005e0028047001a008400b86cd005a00c43aa801b01820b1406780331d8e2084072403380422014065403194ce0f9c63982d50f31) (ReplayFast.packedGroup 3 0x2762003c0150006004c2df800f002e001c72d40178b7e005c263867c802f003c6a58ca10b7e394c06e915d1ca9005629c800080270004009853900070014001838080270004007800d0032017472b80e902ba364c0d1806704f2005c37f81e700260e9c0c08c5719420a5472d84b500220a9c0ca91491a2a37240798015013900660008745002f003471140138002200403e400f80021d4c000805114ba000429c800280130b7c1c28008801b14dc00040099dea0a0a001c001000a18cc3384001804200040018955008e050c1f8804d0119000e0008047005e003c05d82b500120c840278612800300340608013001e))) (q (ReplayFast.packedGroup 2 0x160008003001e187400986c1010600a472c9259063e00347eb81cb1c5e119434585f708823952001c0210006003c0058e510002003c6a58ca1001a00a4002943d0162394c06b85e51cb1002e001800f1a96328400680d101b6394c0058e54800b003c6a58ca1000a395406c80dd1cb2394c2f88da10b7a) (q (ReplayFast.packedGroup 1 0x13400080510006001c009800f001a004498780010e8a0c7c03540038002000c299800d000a001c0078072800b0004001800f0a660044002800905c9) (ReplayFast.packedGroup 0 0x80210a72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34912 : (runProg 6 (evenMask 217) (s34912,get4 s34912 0) p34912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h90 h94 h106 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u110 := (R u126 (R u109 (R u106 Z2380 106) 109) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),(R Z4975 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1789,(R Z5814 u120 120),Z1789,Z1789⟩,⟨Z2668,Z7597,Z2668,Z2668⟩⟩,⟨⟨(R Z166 u20 20),(R Z3974 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1949,Z6807,Z1949,Z1949⟩,⟨Z2884,Z7771,Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4350,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1378,Z5279,Z1378,Z1378⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6920,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨Z652,(R (R (R Z4766 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨(R Z1601 u127 127),(R Z5569 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u80 Z2500 80),Z7222,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z5010,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,(R (R Z5869 u117 117) u120 120),Z1819,Z1819⟩,⟨(R (R Z2714 u84 84) u120 120),Z7654,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z4067,Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,(R Z6839 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7820,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4487,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5419,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2224 108),(R Z7000 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3341⟩,⟨⟨(R u7 Z722 7),(R (R Z4856 u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,Z5636,Z1650,Z1650⟩,⟨Z2582,Z7262,Z2582,Z2582⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R (R Z5051 u117 117) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u108 Z1849 108),Z6723,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 Z2780 62),Z7707,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4148 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5173 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z6861,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z499,(R Z4659 u117 117),Z499,Z499⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5478 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7088,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u80 Z798 80),(R (R Z4907 u20 20) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1704 65),(R Z5694 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z7341,Z2619,Z2619⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5090 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1894,Z6750,Z1894,Z1894⟩,⟨(R u63 Z2830 63),(R Z7743 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4195,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5231 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2053,Z6889,Z2053,Z2053⟩,(R u108 Z3116 108)⟩,⟨⟨Z548,(R Z4738 u76 76),Z548,Z548⟩,⟨(R u63 Z1560 63),(R Z5518 u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2431 109),Z7152,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3443⟩,⟨⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1749 106),(R Z5739 u117 117),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2649,Z7539,Z2649,Z2649⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),Z4982,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1797,(R Z5843 u117 117),Z1797,Z1797⟩,⟨Z2674,Z7611,Z2674,Z2674⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3990 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5118 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,Z6813,Z1956,Z1956⟩,⟨Z2891,Z7781,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z366 71),Z4379,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,Z5292,Z1386,Z1386⟩,⟨Z2206,Z6962,Z2206,Z2206⟩,Z3319⟩,⟨⟨(R Z674 u16 16),(R Z4802 u76 76),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R Z1605 u127 127),(R Z5577 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2515 57),(R Z7238 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5026 u120 120),Z969,Z969⟩,⟨Z1825,Z6149,Z1825,Z1825⟩,⟨(R (R Z2718 u84 84) u120 120),Z7677,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R Z4110 u120 120),Z270,Z270⟩,⟨(R Z1205 u20 20),(R (R Z5141 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6845 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7830,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4518,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1458,Z5434,Z1458,Z1458⟩,⟨(R Z2241 u105 105),Z7009,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3355⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4872 u76 76) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z5643 u117 117),Z1659,Z1659⟩,⟨Z2593,Z7271,Z2593,Z2593⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5059 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u108 Z1853 108),Z6729,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2787 62),Z7724,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4165 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5178 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2023 71),Z6867,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,Z4666,Z514,Z514⟩,⟨(R Z1499 u125 125),Z5492,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2362 62),Z7102,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3413⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4912 u20 20) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1724,(R Z5699 u120 120),Z1724,Z1724⟩,⟨Z2632,(R Z7353 u28 28),Z2632,Z2632⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R Z5096 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u109 Z1902 109),Z6756,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u63 Z2836 63),(R Z7749 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4218,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,Z5240,Z1355,Z1355⟩,⟨Z2057,Z6893,Z2057,Z2057⟩,(R u62 Z3192 62)⟩,⟨⟨Z620,(R (R (R Z4751 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨(R u63 Z1566 63),Z5526,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7158,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3449⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z5744 u120 120),Z1754,Z1754⟩,⟨Z2656,Z7566,Z2656,Z2656⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R Z4988 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,(R Z5854 u120 120),Z1805,Z1805⟩,⟨Z2683,Z7625,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4014 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z6822,Z1963,Z1963⟩,⟨(R Z2904 u64 64),Z7800,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4427,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5300 u120 120),Z1390,Z1390⟩,⟨(R Z2210 u44 44),Z6976,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3323⟩,⟨⟨(R u80 Z680 80),(R (R Z4834 u76 76) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5593,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z7246,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5038 u117 117),Z1046,Z1046⟩,⟨Z1834,(R Z6549 u28 28),Z1834,Z1834⟩,⟨(R Z2740 u61 61),(R Z7690 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z291,(R (R Z4132 u20 20) u84 84),Z291,Z291⟩,⟨Z1210,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1210,Z1210⟩,⟨(R u7 Z1995 7),Z6849,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z7835,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4542 u120 120),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1470 u61 61),Z5448,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u108 Z2274 108),Z7020,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3373⟩,⟨⟨(R u71 Z745 71),(R (R Z4890 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5661,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z7276,Z2602,Z2602⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5066 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u108 Z1859 108),(R Z6738 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2815 126),(R Z7733 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z6876,Z2041,Z2041⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z519,(R (R Z4710 u117 117) u120 120),Z519,Z519⟩,⟨(R u62 Z1515 62),(R Z5500 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2406,(R Z7128 u28 28),Z2406,Z2406⟩,Z3424⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1736 u42 42),(R Z5705 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2640,Z7365,Z2640,Z2640⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5100 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1925,Z6763,Z1925,Z1925⟩,⟨(R u63 Z2840 63),(R Z7754 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z334,(R Z4243 u120 120),Z334,Z334⟩,⟨(R Z1365 u28 28),Z5245,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2078,Z6898,Z2078,Z2078⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1580,Z5530,Z1580,Z1580⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z7181,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3456⟩,⟨⟨Z859,Z4960,Z859,Z859⟩,⟨(R u106 Z1758 106),Z5796,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2660,(R Z7588 u28 28),Z2660,Z2660⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z4999 u120 120),Z943,Z943⟩,⟨Z1815,(R Z5860 u120 120),Z1815,Z1815⟩,⟨Z2694,(R Z7645 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4038 u76 76) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5129 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1972 u110 110),Z6833,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2945 57),Z7811,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),(R (R Z5307 u117 117) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2220 108),(R Z6995 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3333⟩,⟨⟨Z705,(R (R Z4846 u76 76) u120 120),Z705,Z705⟩,⟨Z1639,(R Z5621 u117 117),Z1639,Z1639⟩,⟨(R Z2556 u117 117),(R Z7254 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3547⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z1070,(R Z5043 u117 117),Z1070,Z1070⟩,⟨(R Z1844 u44 44),Z6718,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2745 u61 61),Z7698,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z295,(R (R Z4139 u20 20) u84 84),Z295,Z295⟩,⟨(R Z1232 u120 120),(R (R (R Z5161 u20 20) u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2010 71),Z6856,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u106 Z484 106),(R Z4610 u120 120),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1484,Z5462,Z1484,Z1484⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7035,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3380⟩,⟨⟨(R u71 Z751 71),(R (R Z4895 u76 76) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5689 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),(R Z7322 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1101,Z1101⟩,⟨(R u108 Z1864 108),Z6743,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2825,(R Z7739 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1322 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2048,Z6884,Z2048,Z2048⟩,(R u108 Z3105 108)⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨(R u63 Z2411 63),Z7138,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3430⟩,⟨⟨(R u1 Z823 1),Z4923,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5732,Z1741,Z1741⟩,⟨Z2645,Z7383,Z2645,Z2645⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3903 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z5108 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1936,(R Z6796 u28 28),Z1936,Z1936⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7762 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4320,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R Z2082 u120 120),Z6910,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z637,(R (R (R Z4762 u20 20) u76 76) u84 84),Z637,Z637⟩,⟨Z1585,(R Z5555 u117 117),Z1585,Z1585⟩,⟨(R u80 Z2489 80),Z7210,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3498⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4967,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1773,Z5805,Z1773,Z1773⟩,⟨Z2664,(R Z7592 u28 28),Z2664,Z2664⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),(R Z4976 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1790,(R Z5839 u117 117),Z1790,Z1790⟩,⟨Z2669,Z7605,Z2669,Z2669⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R Z6808 u28 28),Z1951,Z1951⟩,⟨Z2885,Z7775,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z363 71),(R Z4358 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5281 u117 117),Z1379,Z1379⟩,⟨Z2189,(R Z6922 u28 28),Z2189,Z2189⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z657,(R Z4769 u76 76),Z657,Z657⟩,⟨(R Z1602 u127 127),Z5570,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,Z7224,Z2507,Z2507⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5023,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,Z5957,Z1821,Z1821⟩,⟨(R (R Z2715 u84 84) u120 120),Z7660,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4071,Z267,Z267⟩,⟨Z1182,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1182,Z1182⟩,⟨(R u7 Z1981 7),(R Z6840 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z7824,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4494,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5422,Z1447,Z1447⟩,⟨Z2232,Z7002,Z2232,Z2232⟩,Z3351⟩,⟨⟨(R u7 Z723 7),(R Z4857 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),Z5638,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2586,Z7265,Z2586,Z2586⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5052 u117 117),Z1076,Z1076⟩,⟨Z1850,Z6724,Z1850,Z1850⟩,⟨(R u62 Z2781 62),Z7710,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4154 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2019 71),Z6862,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z500,(R Z4660 u117 117),Z500,Z500⟩,⟨(R (R Z1496 u94 94) u125 125),Z5479,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7090,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R u80 Z799 80),(R (R Z4908 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1706 u105 105),(R Z5695 u120 120),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2620,Z7342,Z2620,Z2620⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨Z1109,(R (R Z5091 u20 20) u84 84),Z1109,Z1109⟩,⟨(R Z1895 u45 45),Z6751,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2832,(R Z7745 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z327 71),Z4197,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5233,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2054,Z6890,Z2054,Z2054⟩,(R u108 Z3117 108)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4747 u76 76) u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u63 Z1563 63),Z5519,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2452 u127 127),Z7153,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3445⟩,⟨⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5740 u120 120),Z1750,Z1750⟩,⟨Z2651,Z7541,Z2651,Z2651⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z4985,Z917,Z917⟩,⟨Z1799,(R (R Z5847 u117 117) u120 120),Z1799,Z1799⟩,⟨Z2677,Z7613,Z2677,Z2677⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3994 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6816,Z1957,Z1957⟩,⟨Z2897,Z7789,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z367 71),Z4380,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R Z5294 u117 117),Z1387,Z1387⟩,⟨Z2207,Z6963,Z2207,Z2207⟩,Z3320⟩,⟨⟨(R Z676 u16 16),(R Z4813 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1606,(R (R Z5581 u117 117) u120 120),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z7240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨Z1828,(R Z6193 u28 28),Z1828,Z1828⟩,⟨Z2729,Z7680,Z2729,Z2729⟩⟩,⟨⟨Z287,(R Z4111 u120 120),Z287,Z287⟩,⟨Z1206,(R (R Z5142 u20 20) u84 84),Z1206,Z1206⟩,⟨(R u7 Z1990 7),(R Z6846 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7831,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z436 u105 105),Z4527,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7011,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3357⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4873 u76 76) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5647 u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z7272,Z2596,Z2596⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,(R (R Z5060 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u108 Z1855 108),Z6731,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2789 62),Z7725,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4170 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,(R u121 Z3060 121)⟩,⟨⟨Z515,(R Z4679 u117 117),Z515,Z515⟩,⟨(R u62 Z1504 62),(R Z5495 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2364 62),Z7121,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3415⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4914 u20 20) u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1731,Z5700,Z1731,Z1731⟩,⟨Z2633,(R Z7356 u28 28),Z2633,Z2633⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5097 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u109 Z1908 109),Z6757,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2837,(R Z7751 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨Z2067,Z6894,Z2067,Z2067⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1569 63),Z5527,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z7164,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3451⟩,⟨⟨(R u65 Z853 65),Z4952,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1755 106),(R (R Z5747 u117 117) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2657,(R Z7568 u28 28),Z2657,Z2657⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z4989,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨Z2687,Z7630,Z2687,Z2687⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1966,Z6827,Z1966,Z1966⟩,⟨(R u57 Z2933 57),Z7801,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z387,Z4434,Z387,Z387⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨(R Z2212 u44 44),Z6987,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3324⟩,⟨⟨Z683,(R Z4838 u76 76),Z683,Z683⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5604 u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7248 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R Z5039 u120 120),Z1049,Z1049⟩,⟨Z1837,(R Z6557 u28 28),Z1837,Z1837⟩,⟨(R Z2741 u61 61),(R Z7692 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4134 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1229 u84 84),(R (R Z5146 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1996 7),Z6851,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z7846,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4543 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1471 u61 61),(R Z5450 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u108 Z2276 108),Z7021,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3375⟩,⟨⟨(R u71 Z746 71),(R (R Z4891 u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R Z5676 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2605,Z7285,Z2605,Z2605⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1090,(R (R Z5067 u20 20) u84 84),Z1090,Z1090⟩,⟨Z1860,Z6739,Z1860,Z1860⟩,⟨(R u126 Z2816 126),(R Z7734 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,Z6877,Z2042,Z2042⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z531,(R (R Z4711 u117 117) u120 120),Z531,Z531⟩,⟨(R u62 Z1516 62),(R (R Z5503 u117 117) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2407 63),(R Z7130 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3425⟩,⟨⟨Z811,(R (R (R Z4918 u20 20) u84 84) u120 120),Z811,Z811⟩,⟨(R Z1738 u42 42),Z5719,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2642,Z7367,Z2642,Z2642⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5102 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1928,Z6772,Z1928,Z1928⟩,⟨Z2848,(R Z7757 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4244 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z5254 u117 117),Z1369,Z1369⟩,⟨(R Z2079 u120 120),Z6899,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u63 Z3229 63)⟩,⟨⟨Z631,(R (R (R Z4757 u20 20) u76 76) u84 84),Z631,Z631⟩,⟨Z1581,(R Z5538 u117 117),Z1581,Z1581⟩,⟨(R u108 Z2485 108),Z7185,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3458⟩,⟨⟨Z864,(R Z4962 u117 117),Z864,Z864⟩,⟨Z1761,(R Z5798 u117 117),Z1761,Z1761⟩,⟨Z2661,(R Z7589 u28 28),Z2661,Z2661⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z956,Z5006,Z956,Z956⟩,⟨Z1816,(R (R Z5863 u117 117) u120 120),Z1816,Z1816⟩,⟨Z2695,(R Z7647 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1974 u110 110),Z6834,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),Z7815,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4459 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1424 90),(R Z5308 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2221 108),(R Z6996 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3335⟩,⟨⟨(R u7 Z716 7),(R Z4850 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R Z5622 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,(R Z7255 u28 28),Z2560,Z2560⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z5044 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1845,Z6720,Z1845,Z1845⟩,⟨Z2772,Z7699,Z2772,Z2772⟩⟩,⟨⟨Z296,(R (R Z4140 u20 20) u84 84),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),Z6857,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4611 u120 120),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1485,Z5475,Z1485,Z1485⟩,⟨(R u108 Z2285 108),Z7046,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3382⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1695 65),(R Z5690 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u122 122),Z7332,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5071 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1867,Z6745,Z1867,Z1867⟩,⟨Z2826,(R Z7740 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2049,Z6885,Z2049,Z2049⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z543 u76 76),(R Z4734 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1554,Z5512,Z1554,Z1554⟩,⟨(R u63 Z2418 63),Z7145,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3434⟩,⟨⟨(R u1 Z825 1),Z4924,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1743 106),(R Z5734 u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2646,Z7390,Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨Z163,Z3915,Z163,Z163⟩,⟨(R u7 Z1132 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,Z6798,Z1937,Z1937⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7767 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4322,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z5264 u117 117),Z1375,Z1375⟩,⟨(R u57 Z2097 57),Z6912,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1590,(R Z5556 u120 120),Z1590,Z1590⟩,⟨(R u108 Z2497 108),(R Z7217 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3500⟩,⟨⟨(R u90 Z895 90),Z4968,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1782,(R Z5808 u120 120),Z1782,Z1782⟩,⟨Z2665,(R Z7594 u28 28),Z2665,Z2665⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z4977,Z909,Z909⟩,⟨Z1791,(R Z5840 u120 120),Z1791,Z1791⟩,⟨Z2671,Z7607,Z2671,Z2671⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,Z6810,Z1953,Z1953⟩,⟨Z2888,Z7777,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),(R Z4359 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,(R Z5282 u120 120),Z1381,Z1381⟩,⟨Z2200,Z6926,Z2200,Z2200⟩,Z3317⟩,⟨⟨Z659,(R (R Z4780 u76 76) u117 117),Z659,Z659⟩,⟨(R Z1603 u127 127),(R Z5574 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z7225,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5024,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,Z6001,Z1822,Z1822⟩,⟨(R Z2716 u84 84),Z7665,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z268,Z4079,Z268,Z268⟩,⟨Z1197,(R (R Z5136 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u7 Z1984 7),(R Z6841 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7825,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4499 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1449,Z5429,Z1449,Z1449⟩,⟨Z2233,Z7003,Z2233,Z2233⟩,Z3352⟩,⟨⟨(R u7 Z725 7),(R Z4870 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),(R Z5639 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2587,Z7267,Z2587,Z2587⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5054 u120 120),Z1077,Z1077⟩,⟨Z1851,Z6725,Z1851,Z1851⟩,⟨(R u62 Z2783 62),Z7713,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4162 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2021 71),Z6864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z503,(R Z4662 u120 120),Z503,Z503⟩,⟨(R (R Z1497 u94 94) u125 125),Z5488,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7097 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R u80 Z800 80),(R (R Z4909 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨Z2623,(R Z7343 u28 28),Z2623,Z2623⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z5093 u20 20) u84 84),Z1112,Z1112⟩,⟨(R Z1897 u45 45),Z6753,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u63 Z2833 63),(R Z7746 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4199,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5236,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2055,(R Z6891 u28 28),Z2055,Z2055⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4748 u76 76) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨Z2454,Z7155,Z2454,Z2454⟩,Z3446⟩,⟨⟨(R u65 Z847 65),(R Z4933 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1752 106),Z5741,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2652,Z7547,Z2652,Z2652⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨Z1802,(R Z5848 u117 117),Z1802,Z1802⟩,⟨Z2678,Z7615,Z2678,Z2678⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4002 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z6818,Z1960,Z1960⟩,⟨(R Z2899 u64 64),Z7796,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4407 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨Z2208,Z6968,Z2208,Z2208⟩,Z3321⟩,⟨⟨(R Z678 u16 16),(R Z4814 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5582 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2524 57),Z7241,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z5036,Z1032,Z1032⟩,⟨Z1830,(R Z6493 u28 28),Z1830,Z1830⟩,⟨Z2735,Z7687,Z2735,Z2735⟩⟩,⟨⟨Z289,(R (R Z4130 u20 20) u84 84),Z289,Z289⟩,⟨(R Z1207 u20 20),(R (R Z5143 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6847 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7832,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4539 u117 117),Z440,Z440⟩,⟨Z1464,(R Z5439 u117 117),Z1464,Z1464⟩,⟨(R u108 (R u106 Z2270 106) 108),Z7017,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4885 u76 76) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5650 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2598,Z7273,Z2598,Z2598⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z5061 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1856,Z6735,Z1856,Z1856⟩,⟨(R u62 Z2790 62),Z7730,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4171 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2035,Z6872,Z2035,Z2035⟩,(R Z3069 u127 127)⟩,⟨⟨Z517,(R Z4682 u120 120),Z517,Z517⟩,⟨(R u62 Z1509 62),(R Z5496 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),Z7123,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3417⟩,⟨⟨(R u80 Z808 80),(R (R Z4915 u20 20) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1734 u42 42),(R (R Z5702 u117 117) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,(R Z7357 u28 28),Z2634,Z2634⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨(R Z1920 u117 117),Z6759,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2838,(R Z7752 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z332 71),(R Z4239 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,Z5242,Z1361,Z1361⟩,⟨Z2069,Z6895,Z2069,Z2069⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u63 Z1572 63),(R Z5528 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7165,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3452⟩,⟨⟨(R u65 Z854 65),Z4953,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1756 106),(R Z5748 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2658,(R Z7578 u28 28),Z2658,Z2658⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),Z4996,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1813,(R (R Z5857 u117 117) u120 120),Z1813,Z1813⟩,⟨(R Z2689 u20 20),Z7631,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,⟨(R u57 Z2935 57),Z7809,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5303 u117 117),Z1392,Z1392⟩,⟨(R Z2213 u44 44),(R Z6992 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3326⟩,⟨⟨(R u80 Z689 80),(R Z4842 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1637,(R Z5605 u120 120),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,Z5040,Z1051,Z1051⟩,⟨(R Z1839 u44 44),Z6713,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2743 u61 61),(R Z7695 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z293,(R (R Z4135 u20 20) u84 84),Z293,Z293⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5159 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),Z6854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z7848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4602,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1472 u61 61),(R Z5451 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z7026,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3376⟩,⟨⟨(R u71 Z748 71),(R Z4892 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R Z5677 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u122 122),Z7290,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R (R Z5068 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u108 Z1861 108),Z6740,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2818 126),(R Z7736 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1316 90),(R (R Z5185 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2044,Z6881,Z2044,Z2044⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z535,(R (R Z4712 u117 117) u120 120),Z535,Z535⟩,⟨(R u62 Z1520 62),(R Z5504 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2408,(R Z7132 u28 28),Z2408,Z2408⟩,Z3427⟩,⟨⟨(R u1 Z814 1),(R (R Z4919 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5721 u117 117),Z1739,Z1739⟩,⟨Z2643,Z7370,Z2643,Z2643⟩,Z3645⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,⟨(R Z1127 u94 94),(R (R Z5103 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1931,Z6777,Z1931,Z1931⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7760 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4315,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z5255 u120 120),Z1372,Z1372⟩,⟨(R Z2080 u120 120),Z6900,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1582,(R Z5539 u120 120),Z1582,Z1582⟩,⟨(R u108 Z2486 108),(R Z7205 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3489⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4964,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨Z2662,(R Z7590 u28 28),Z2662,Z2662⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5008 u117 117),Z958,Z958⟩,⟨Z1817,(R Z5864 u117 117),Z1817,Z1817⟩,⟨Z2700,(R Z7650 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4050 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u110 110),Z6836,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),Z7817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4471,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,(R Z5310 u120 120),Z1427,Z1427⟩,⟨(R u108 Z2222 108),(R Z6998 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3337⟩,⟨⟨(R u7 Z719 7),(R Z4852 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),Z5633,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2576,(R Z7256 u28 28),Z2576,Z2576⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),Z5045,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u108 Z1846 108),(R Z6721 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2774 62),Z7703,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z297,(R (R Z4142 u20 20) u84 84),Z297,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5163 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),Z6858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4614,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1487,Z5476,Z1487,Z1487⟩,⟨(R u108 (R Z2293 u76 76) 108),Z7048,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3384⟩,⟨⟨(R u80 Z788 80),(R (R Z4904 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u122 122),Z7334,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z5088 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u63 Z2827 63),(R Z7741 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4182 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2050,Z6887,Z2050,Z2050⟩,(R u108 Z3114 108)⟩,⟨⟨(R Z544 u76 76),(R Z4736 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1556,Z5515,Z1556,Z1556⟩,⟨(R Z2423 u45 45),Z7147,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3437⟩,⟨⟨(R u1 Z827 1),Z4926,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R Z5735 u120 120),Z1744,Z1744⟩,⟨Z2647,Z7391,Z2647,Z2647⟩,Z3656⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3939,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1947,Z6804,Z1947,Z1947⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7768 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z5265 u120 120),Z1376,Z1376⟩,⟨(R u57 Z2099 57),Z6914,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u109 Z644 109),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1591,Z5557,Z1591,Z1591⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7219,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3501⟩,⟨⟨Z897,Z4970,Z897,Z897⟩,⟨Z1787,(R (R Z5811 u117 117) u120 120),Z1787,Z1787⟩,⟨Z2666,(R Z7595 u28 28),Z2666,Z2666⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),Z4980,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1794,Z5841,Z1794,Z1794⟩,⟨Z2672,Z7610,Z2672,Z2672⟩⟩,⟨⟨(R Z190 u84 84),(R Z3982 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5116 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,Z6811,Z1954,Z1954⟩,⟨Z2890,Z7780,Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4371,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨Z2202,(R Z6961 u28 28),Z2202,Z2202⟩,Z3318⟩,⟨⟨(R Z673 u16 16),(R (R Z4781 u76 76) u120 120),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R Z1604 u127 127),Z5575,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),(R Z7228 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R Z5025 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1824,Z6029,Z1824,Z1824⟩,⟨(R (R Z2717 u84 84) u120 120),Z7668,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R Z4107 u117 117),Z269,Z269⟩,⟨(R Z1203 u20 20),(R (R Z5139 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6843 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7826,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4500 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,Z5432,Z1455,Z1455⟩,⟨Z2234,Z7008,Z2234,Z2234⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4871 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1654 u94 94),(R Z5640 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2590,Z7270,Z2590,Z2590⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,(R (R Z5058 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u108 Z1852 108),Z6726,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u62 Z2786 62),Z7716,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4163 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5176 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z512,(R Z4663 u120 120),Z512,Z512⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5490 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7100,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3412⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4910 u20 20) u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1713,(R Z5698 u117 117),Z1713,Z1713⟩,⟨Z2629,Z7348,Z2629,Z2629⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5095 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u109 Z1899 109),(R Z6754 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u63 Z2834 63),(R Z7747 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨Z2056,Z6892,Z2056,Z2056⟩,(R u62 Z3191 62)⟩,⟨⟨Z599,(R Z4749 u76 76),Z599,Z599⟩,⟨Z1565,Z5525,Z1565,Z1565⟩,⟨Z2456,Z7156,Z2456,Z2456⟩,Z3447⟩,⟨⟨(R u65 Z849 65),(R Z4934 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1753 106),(R Z5743 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2655,Z7550,Z2655,Z2655⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4987 u117 117),Z935,Z935⟩,⟨Z1803,(R Z5850 u120 120),Z1803,Z1803⟩,⟨Z2680,Z7616,Z2680,Z2680⟩⟩,⟨⟨Z194,(R Z4013 u76 76),Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,Z6821,Z1962,Z1962⟩,⟨(R Z2900 u64 64),Z7798,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4411 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z5299 u117 117),Z1389,Z1389⟩,⟨Z2209,(R Z6972 u28 28),Z2209,Z2209⟩,Z3322⟩,⟨⟨(R u80 Z679 80),(R (R Z4823 u76 76) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5584 u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z7243,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z5037,Z1044,Z1044⟩,⟨Z1831,(R Z6541 u28 28),Z1831,Z1831⟩,⟨Z2738,(R Z7688 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z290,(R (R Z4131 u20 20) u84 84),Z290,Z290⟩,⟨(R Z1208 u20 20),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1993 7),Z6848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7834,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4540 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1469 u61 61),Z5441,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7019,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3372⟩,⟨⟨(R u71 Z742 71),(R (R Z4886 u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),(R Z5659 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2599,Z7275,Z2599,Z2599⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1087,(R (R Z5062 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u108 Z1858 108),Z6737,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2792 62),Z7732,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4172 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6875,Z2036,Z2036⟩,Z3071⟩,⟨⟨Z518,(R Z4683 u120 120),Z518,Z518⟩,⟨(R u62 Z1510 62),Z5497,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,Z7126,Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4916 u20 20) u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1735,(R Z5703 u117 117),Z1735,Z1735⟩,⟨Z2635,Z7364,Z2635,Z2635⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1924,Z6762,Z1924,Z1924⟩,⟨(R u63 Z2839 63),(R Z7753 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4240 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R Z5243 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2077 u120 120),Z6896,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3201 126)⟩,⟨⟨Z626,(R (R (R Z4755 u20 20) u76 76) u84 84),Z626,Z626⟩,⟨Z1574,(R Z5529 u120 120),Z1574,Z1574⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z7179,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3455⟩,⟨⟨(R u65 Z856 65),Z4954,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5750 u120 120),Z1757,Z1757⟩,⟨Z2659,Z7580,Z2659,Z2659⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R Z4998 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,(R Z5858 u117 117),Z1814,Z1814⟩,⟨(R Z2691 u20 20),Z7632,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5127 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1971 u110 110),Z6832,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2939 57),Z7810,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4447,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5304 u120 120),Z1393,Z1393⟩,⟨(R Z2214 u44 44),(R Z6993 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3328⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4845 u76 76) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u80 Z1638 80),Z5606,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2548 121),(R Z7252 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,Z5042,Z1054,Z1054⟩,⟨(R Z1842 u44 44),Z6714,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2744 u61 61),Z7697,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z294,(R (R Z4137 u20 20) u84 84),Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5160 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2007 71),Z6855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7852,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4607 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1473 u61 61),Z5452,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7029,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3378⟩,⟨⟨(R u71 Z749 71),(R (R Z4894 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5678,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u122 122),Z7292,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1100,Z1100⟩,⟨(R u108 Z1862 108),Z6741,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7738 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2047,Z6883,Z2047,Z2047⟩,Z3104⟩,⟨⟨(R Z540 u76 76),(R Z4722 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1521 u26 26),(R Z5506 u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u63 Z2409 63),(R Z7135 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3428⟩,⟨⟨(R u1 Z817 1),Z4922,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1740 106),Z5723,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2644,Z7378,Z2644,Z2644⟩,Z3647⟩⟩,⟨⟨⟨Z159,(R Z3895 u76 76),Z159,Z159⟩,⟨(R Z1128 u94 94),(R (R Z5104 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1935,Z6794,Z1935,Z1935⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7761 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4319,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5259,Z1373,Z1373⟩,⟨(R Z2081 u120 120),(R Z6907 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1584,Z5540,Z1584,Z1584⟩,⟨(R u108 (R u80 Z2487 80) 108),Z7208,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3491⟩,⟨⟨(R Z887 u20 20),Z4966,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,(R Z5804 u120 120),Z1771,Z1771⟩,⟨Z2663,(R Z7591 u28 28),Z2663,Z2663⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z5009 u120 120),Z961,Z961⟩,⟨Z1818,(R Z5866 u120 120),Z1818,Z1818⟩,⟨(R Z2713 u120 120),(R Z7651 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4051 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1976 u110 110),Z6837,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7818,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1433 90),Z5418,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2223 108),(R Z6999 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3339⟩,⟨⟨(R u7 Z720 7),(R (R Z4855 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R Z5634 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2581,Z7258,Z2581,Z2581⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R Z5047 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1847,Z6722,Z1847,Z1847⟩,⟨(R u62 Z2777 62),Z7705,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,(R (R Z4146 u20 20) u84 84),Z298,Z298⟩,⟨Z1235,(R (R Z5172 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z6860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z496,Z4654,Z496,Z496⟩,⟨Z1490,(R Z5477 u117 117),Z1490,Z1490⟩,⟨(R u109 Z2336 109),Z7061,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3385⟩,⟨⟨(R u80 Z794 80),(R (R Z4906 u20 20) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7338,Z2613,Z2613⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z5089 u20 20) u84 84),Z1106,Z1106⟩,⟨(R Z1893 u45 45),Z6747,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2828,(R Z7742 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4183 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5222,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,Z3115⟩,⟨⟨Z545,(R Z4737 u76 76),Z545,Z545⟩,⟨(R u63 Z1557 63),(R Z5517 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u109 Z2428 109),Z7150,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3441⟩,⟨⟨(R u65 Z840 65),Z4928,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),Z5736,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2648,(R Z7491 u28 28),Z2648,Z2648⟩,Z3658⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3947,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1137 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1948,Z6806,Z1948,Z1948⟩,⟨(R (R Z2877 u117 117) u127 127),Z7769,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4343,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1377,Z5266,Z1377,Z1377⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6916,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u126 Z3303 126)⟩,⟨⟨Z646,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z646,Z646⟩,⟨Z1600,(R Z5568 u117 117),Z1600,Z1600⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7220,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3503⟩,⟨⟨(R u90 Z899 90),Z4973,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1788,(R Z5812 u117 117),Z1788,Z1788⟩,⟨Z2667,(R Z7596 u28 28),Z2667,Z2667⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34912 ok34912)
