import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34317 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 1116998268757737496) (lf 6644097059) (lf 6644097059)) (node (lf 15638012103) (lf 9150485886046581620800) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8560199058696801173524) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 109960357789828) (lf 3359103) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 7527172387765978988572) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 1035947768579670106) (lf 7449862223) (lf 7449862223)) (node (lf 130857723052202) (lf 7674638252865355120666) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013707411) (lf 14630469639) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 125357748158536) (lf 12953526455) (lf 12953526455)) (node (lf 1827015) (lf 8560081958509419560968) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 936849888971980842) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1026930675263766600) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 8043735273822407524396) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338127) (lf 7453232280287582666764) (lf 6510338127) (lf 6510338127)) (lf 3277079))) (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1876101) (lf 136347495825432) (lf 1876101) (lf 1876101)) (node (lf 120410416455883) (lf 8265060189303468556360) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 8560009908611962896406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 100064618266648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1008892085954936860) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 828739306377019400) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7674593220167616217120) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 16643981319) (lf 10537312403) (lf 10537312403)) (node (lf 4094124077) (lf 136353669906516) (lf 4094124077) (lf 4094124077)) (node (lf 1843401) (lf 7674755336560062316552) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 936857586492899398) (lf 2105581) (lf 2105581))) (node (node (lf 990879889489084564) (lf 1035951068658057312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713432342661) (lf 8043618185729653817398) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212113) (lf 8191264172823892541452) (lf 123710025212113) (lf 123710025212113)) (lf 3211553))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 7084324429206577840156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114897932) (lf 1026930673720262728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273498697) (lf 1044936278686892054) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 10470088732) (lf 647199) (lf 647199)) (node (lf 1499315) (lf 105565330604086) (lf 1499315) (lf 1499315)) (node (lf 123159329751240) (lf 8559955857719852957704) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129454063665) (lf 8191237162221244547104) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282224791) (lf 837769595309211702) (lf 12282224791) (lf 12282224791)) (node (lf 11732417493144888000542) (lf 7084369473998944649260) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 122610245001371) (lf 7674512144379207122956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 8560226107782356140102) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 12214255640) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 8486421108292781178934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3211569))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8486322014807327686684) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1117004865827897420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 8560289131788860375062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 12214951990) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 126456320278586) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 828750301493461000) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 918836583665713163) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 8043645201829859950636) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 6493947545257412608012) (lf 6241820701) (lf 6241820701)) (lf 3260685)) (node (node (lf 87045020344130017658339344) (lf 1026915279751708696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874311) (lf 8265060181606887161914) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134604255219359170628) (lf 8781397857995132813332) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 1859747) (lf 1008916274136809496) (lf 1859747) (lf 1859747)) (node (lf 114912455598217) (lf 8486421113790339317824) (lf 114912455598217) (lf 114912455598217)) (node (lf 108203214782563847118798918) (lf 6125012669280108625942) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 106507) (lf 3506559) (lf 106507) (lf 106507)) (node (lf 401455) (lf 9150485866255372320796) (lf 401455) (lf 401455)) (node (lf 16040730831) (lf 1117018059967430756) (lf 16040730831) (lf 16040730831)) (node (lf 7584194661) (lf 909828290133966874) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 15033171975) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 116561923440716) (lf 136352328261814) (lf 136352328261814)) (node (lf 1630359) (lf 999900281473581064) (lf 1630359) (lf 1630359)) (node (lf 17249018103) (lf 1044936280431722544) (lf 17249018103) (lf 17249018103))) (node (node (lf 85837127663780156267462668) (lf 1026932874287022156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042054213) (lf 8412697176895033917484) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321435) (lf 8781415867995595816972) (lf 15101321435) (lf 15101321435)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 105563585773596) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 9150503904843137646664) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 7305658333195195957270) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 109960223064088) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 102266124582956) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 7674476113383164837896) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449927759) (lf 7674638256163890004000) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670533) (lf 819749693805658123) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 14630649946) (lf 4094009373) (lf 4094009373)) (node (lf 16711950549) (lf 8781587002582412951560) (lf 16711950549) (lf 16711950549)) (node (lf 974943) (lf 936859785516154954) (lf 974943) (lf 974943))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 8043645207327418089526) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321377) (lf 8781650055176219508748) (lf 15101321377) (lf 15101321377)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 1117002666804641864) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642341) (lf 8191237156723686408214) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 837755296490422283) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 6493929528659879837704) (lf 5704933443) (lf 5704933443)) (node (lf 13577312604388730732592) (lf 8560181050895361425440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143619768329) (lf 900819990092513334) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187618913386528) (lf 8264961094718503436332) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999920078253801626) (lf 5682272791614206427148) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 8560226109981379395658) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 13690830872) (lf 14966579351) (lf 14966579351)) (node (lf 13490512067) (lf 8412697182392592056374) (lf 13490512067) (lf 13490512067)) (node (lf 15504023779) (lf 6272613642368306118676) (lf 15504023779) (lf 15504023779)) (lf 3277117))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 11068532865973856059404) (lf 7822257242551085383708) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 9150566961834990714964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960227) (lf 8560009910810986151962) (lf 16040960227) (lf 16040960227))) (node (node (lf 3288604689) (lf 12886007872) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 112163071557696) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 8191075019440519381000) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 1071957877524906022) (lf 958549) (lf 958549))) (node (node (lf 120409073901723) (lf 102262098051083) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 864785693971841068) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 7674539165976971395084) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 106113677910173) (lf 864791188308672536) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 954865383100809274) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425541) (lf 8560081965106489327636) (lf 128108474425541) (lf 128108474425541)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1008918473160097816) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 8265123235300205346880) (lf 14027399305) (lf 14027399305)) (node (lf 131407277777123) (lf 8191048005539336503318) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 116557292929035) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 918820093407363100) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 936830094205911060) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 7453376403172240179226) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 126457528238156) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16577716423) (lf 7453367386077380771848) (lf 16577716423) (lf 16577716423)) (node (lf 141303956185273) (lf 8560181059691454447664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 1035944471588290644) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 9150593961442522431532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008928926708908190) (lf 891813890684928012) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293467))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 119857237147676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 8486457146985404858440) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 7231916392896497319958) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828892453707914) (lf 123154362794008) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11216124835161333678096) (lf 116559775957036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 6124985639985762959368) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911023) (lf 891813892027105312) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 954857684640038923) (lf 1237015) (lf 1237015)) (node (lf 532535) (lf 15033303136) (lf 532535) (lf 532535)) (node (lf 52232909905995) (lf 5903624713299868942348) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 7674737355146901635140) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375612447) (lf 136348502524016) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 6493929535256949604372) (lf 15101304993) (lf 15101304993)) (lf 3326247))) (node (node (node (lf 1155205) (lf 3342703) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 774704905331245084) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 954875278705459276) (lf 121509793849485) (lf 121509793849485)) (node (lf 108807751488355205487820872) (lf 8191246163922941165590) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1695879) (lf 1035913685262712860) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 136351656640566) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 7674521149379438624776) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 8560289137286418513952) (lf 811091) (lf 811091))) (node (node (lf 1261025489527668744) (lf 954863185621057590) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 141300197630113) (lf 7527109346167288709164) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321755) (lf 7305586270103599759372) (lf 6510321755) (lf 6510321755)) (lf 3211529)) (node (node (lf 53328528793629) (lf 15301640216) (lf 53328528793629) (lf 53328528793629)) (node (lf 13893165251) (lf 1026920778115612726) (lf 13893165251) (lf 13893165251)) (node (lf 1892579) (lf 7305631310497920057364) (lf 1892579) (lf 1892579)) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577771) (lf 7379562406379015110684) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 9150593983432754987092) (lf 5436465223) (lf 5436465223)) (node (lf 15906660523) (lf 6494019610548032061466) (lf 15906660523) (lf 15906660523))) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 125357211287616) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 7305658325498614562824) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 7453376409769309945894) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539944263818) (lf 981890277923356683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 8412616112101741101100) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 6272613637970259607564) (lf 15101304989) (lf 15101304989)) (lf 3326223)) (node (node (lf 105563922088092) (lf 918836583665713176) (lf 105563922088092) (lf 105563922088092)) (node (lf 12101532530700077006856) (lf 1008908578629353530) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 130307766132933) (lf 7453367392674450538516) (lf 130307766132933) (lf 130307766132933)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876131) (lf 123152819290136) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 7231844335302459260950) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 1105944) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 8412697168098940895260) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 5682227753418909384712) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941677) (lf 8781587012478017601562) (lf 1941677) (lf 1941677))) (node (node (lf 83418980732527781374738436) (lf 15435874315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550750362) (lf 123159530176596) (lf 12550750362) (lf 12550750362)) (node (lf 1108007568218308758) (lf 7674737322161552801800) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 893021) (lf 936856486981271620) (lf 893021) (lf 893021))) (node (node (lf 121506840682645) (lf 1008926169741606923) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 1116987273641852972) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348640) (lf 7305793435686459179020) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473693))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 10469900316) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8412724213885960978504) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 882806692101259286) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 9060614168) (lf 385041) (lf 385041)) (node (lf 11879694508) (lf 126455380754476) (lf 11879694508) (lf 11879694508)) (node (lf 123709085556937) (lf 7305577260705321746440) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 1044936279357980704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256524826167014998022) (lf 1026915279751708683) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 483383) (lf 136354743648356) (lf 483383) (lf 483383)) (node (lf 12765570287955624935450) (lf 828743704692031500) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3187075) (lf 8560289157077627813956) (lf 3187075) (lf 3187075))) (node (node (lf 253975) (lf 981870486713761816) (lf 253975) (lf 253975)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 17248821409) (lf 7453160227091591118868) (lf 17248821409) (lf 17248821409)) (lf 3309867))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 7379517370382741323804) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 8486511192379956658252) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608659657) (lf 8560199059796312801302) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927837191354269830) (lf 11543085067) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1515669) (lf 116560715481146) (lf 1515669) (lf 1515669)) (node (lf 1728707) (lf 7305604282303086018568) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 100064618741814) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441808032) (lf 837764096207568940) (lf 140750441808032) (lf 140750441808032)) (node (lf 6510321749) (lf 8781325796003048243212) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 53330676293661) (lf 864785690750451736) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8043645209526441345082) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 8560009907512451268628) (lf 1859747) (lf 1859747)) (lf 3547567))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686285) (lf 8265006121918684200988) (lf 11879686285) (lf 11879686285)) (node (lf 6375989323) (lf 8412724223781565628506) (lf 6375989323) (lf 6375989323)) (node (lf 16040681643) (lf 8560054946807259938842) (lf 16040681643) (lf 16040681643))) (node (node (lf 3422740499) (lf 13691314252) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675685277846) (lf 112163608428616) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 990909030104334484) (lf 8560054936911655288840) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 8560226090190170095654) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 918844284206678088) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 8043699245025388494892) (lf 15235375299) (lf 15235375299)) (node (lf 8265136760400524181660) (lf 8560009903114404757516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277077)) (node (node (lf 123158188531868) (lf 102262098051096) (lf 123158188531868) (lf 123158188531868)) (node (lf 110514274869385) (lf 8043681241621995257920) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062977070778040516) (lf 7674737328758622568468) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 918844280247222296) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 7822338327135587500096) (lf 13490512009) (lf 13490512009)) (node (lf 56631493189671) (lf 8560226080294565445652) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1117015860944175200) (lf 14027448523) (lf 14027448523)) (node (lf 129757540335786) (lf 8191147086930162090010) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 126457259802696) (lf 16711622839) (lf 16711622839)) (node (lf 2023647) (lf 882806691161735176) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583272) (lf 1044936280029069354) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 1035937874518523976) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 8265096202707324796972) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338079) (lf 828755799320117260) (lf 6510338079) (lf 6510338079)) (lf 3293463))) (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 125355869618308) (lf 94568469331996) (lf 125355869618308) (lf 125355869618308)) (node (lf 13893214411) (lf 8412634141893413404744) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 8781370837496880168982) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 100059182202891) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 7231754255613330292744) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 8560036935707285307424) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108525670547) (lf 16644104312) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 123159932829786) (lf 4094124061) (lf 4094124061)) (node (lf 2040033) (lf 8560199052099731406856) (lf 2040033) (lf 2040033)) (node (lf 2105565) (lf 999907981276201030) (lf 2105565) (lf 2105565))) (node (node (lf 990879889489084556) (lf 123154362925152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212065) (lf 8781559983183671934988) (lf 123710025212065) (lf 123710025212065)) (lf 3244321))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 7379472334386467536924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 9150611991234194735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642343) (lf 7305793441184017317910) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 10469212171) (lf 647215) (lf 647215)) (node (lf 1532083) (lf 109963377180726) (lf 1532083) (lf 1532083)) (node (lf 123159329734856) (lf 8781316786604770230280) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577312605488510992464) (lf 8560172043696106668064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819742003734659206) (lf 837769590141796363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 7379517379178834346028) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 8560289158177139441734) (lf 3260675) (lf 3260675))) (node (node (lf 14966595743) (lf 12482723864) (lf 14966595743) (lf 14966595743)) (node (lf 12027736542807803314182) (lf 918834387058524214) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778806339) (lf 6272586620770541846548) (lf 6778806339) (lf 6778806339)) (lf 3244337))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 819740901605031964) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 8265123246295321624660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425608) (lf 6125039693076896153626) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 12483354682) (lf 2214731785) (lf 2214731785)) (node (lf 3691307031) (lf 12483166266) (lf 3691307031) (lf 3691307031)) (node (lf 46734814781461) (lf 7231844327605877866504) (lf 46734814781461) (lf 46734814781461)) (node (lf 135255098540210) (lf 936849888703545382) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 102814874558611) (lf 918836587893719098) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 8265006130714777223212) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 828747003226963980) (lf 6241755165) (lf 6241755165)) (lf 3293453)) (node (node (lf 87046200935750735069642768) (lf 1035922479140667416) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453641) (lf 918836586081779770) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604257418382426180) (lf 7453250299084138692628) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1026930672914726936) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 918839884616663104) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 7231817313704694988822) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 221195) (lf 9059893259) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 7822338307344378200092) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1117019159479058534) (lf 13893198023) (lf 13893198023)) (node (lf 7584194637) (lf 936849887898239002) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 1044936277747367944) (lf 2023575) (lf 2023575)) (node (lf 16712130793) (lf 7305793455477668479024) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736230924) (lf 1026932871938015243) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55531042086981) (lf 8486484153190006341676) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195727) (lf 7231916387398939181068) (lf 123710025195727) (lf 123710025195727)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 109961632350236) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 8043735289215570313288) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 7674593214670058078230) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907278172292) (lf 112159246352408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695672337) (lf 105564659515436) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 8559919828922833928200) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 8560081971703559094304) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295474325) (lf 837764092583575563) (lf 14295474325) (lf 14295474325)) (node (lf 11658630518499585654812) (lf 136354072559706) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16711950537) (lf 8560289124092278980616) (lf 16711950537) (lf 16711950537)) (node (lf 909407) (lf 999913478834339920) (lf 909407) (lf 909407))) (node (node (lf 2214846491) (lf 125351842578443) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 7527172402059630149686) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490641) (lf 5682272796012252938260) (lf 141302345490641) (lf 141302345490641)) (lf 3227943))) (node (node (node (lf 1122437) (lf 3244399) (lf 1122437) (lf 1122437)) (node (lf 10994466657705893576714) (lf 8264916049926136627228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 8043735291414593568844) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454227529) (lf 8560172038198548529174) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695883) (lf 864776894657298443) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 828744803935240200) (lf 5704933395) (lf 5704933395)) (node (lf 974965) (lf 8560199065293870940192) (lf 974965) (lf 974965))) (node (node (lf 18143619751945) (lf 900819990360948790) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 819749697698054188) (lf 106115288670369) (lf 106115288670369)) (node (lf 990912328639266970) (lf 6124994649384040972300) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3482023) (lf 8560289163674697580624) (lf 3482023) (lf 3482023))) (node (node (lf 999887088878043286) (lf 14227767320) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127007083520195) (lf 981884781841825846) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876195) (lf 6493974571253223391252) (lf 1876195) (lf 1876195)) (lf 3244351))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 11068532865974057410572) (lf 8043618171436002656284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898083468) (lf 8412724220483030745172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960203) (lf 828753601236353050) (lf 16040960203) (lf 16040960203))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 116561118134336) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 8560009900915381501960) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 900825487650652224) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 9150449846254446313516) (lf 13624713411) (lf 13624713411)) (node (lf 14832853149) (lf 8191048000041778364428) (lf 14832853149) (lf 14832853149)) (lf 3244303)) (node (node (lf 123705863954589) (lf 900819985864507416) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259970569) (lf 8412697184591615311930) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241507) (lf 891813891221798932) (lf 15638241507) (lf 15638241507)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 112157702848536) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035209) (lf 8412697187890150195264) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643271) (lf 6125039690877872898070) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 123154362793995) (lf 1269899) (lf 1269899)) (node (lf 385063) (lf 9150503880653881835548) (lf 385063) (lf 385063)) (node (lf 16040714439) (lf 101165808132128) (lf 16040714439) (lf 16040714439)) (node (lf 7315497005) (lf 7674755346455666966554) (lf 7315497005) (lf 7315497005))) (node (node (lf 46730922074131) (lf 15301640203) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816351084699) (lf 13691125836) (lf 102816351084699) (lf 102816351084699)) (node (lf 14966907031) (lf 7674728314962298044424) (lf 14966907031) (lf 14966907031)) (node (lf 17249018041) (lf 8560226095687728234544) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 116557293158484) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 1026915280557473836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 909828289194442764) (lf 1843297) (lf 1843297)) (lf 3326235))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 123155772080156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 954873079682203720) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 7305703369191469744150) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980775231620) (lf 123151744958475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333661712) (lf 119858310889516) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 6493920521460625080328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407076245678) (lf 909828290536620064) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 30238247673875) (lf 981879282806915083) (lf 30238247673875) (lf 30238247673875)) (node (lf 532527) (lf 136354475212896) (lf 532527) (lf 532527)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 8560181070686570725444) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 10469212184) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 8412616117599299239990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890896033) (lf 828744804740546580) (lf 123709890896033) (lf 123709890896033)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 9150359765465805717532) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 8265123241897275113548) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040712) (lf 8560181045397803286550) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433759) (lf 85770967580700) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 105565599039546) (lf 1515699) (lf 1515699)) (node (lf 14295916739) (lf 8191029983444245594120) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8781695102167609573408) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 7822257251347178405932) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241869909) (lf 7453160222693544607756) (lf 6241869909) (lf 6241869909)) (lf 3227913)) (node (node (lf 53328528793625) (lf 15435874328) (lf 53328528793625) (lf 53328528793625)) (node (lf 15503777987) (lf 1116992771199991862) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 7453205263087864905748) (lf 15504007363) (lf 15504007363)) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234445) (lf 7527136358968959959068) (lf 11611234445) (lf 11611234445)) (node (lf 6376005711) (lf 1026937270790029396) (lf 6376005711) (lf 6376005711)) (node (lf 15906463915) (lf 828755800259641370) (lf 15906463915) (lf 15906463915))) (node (node (lf 1812111379) (lf 13422362635) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 126456722931776) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 7674593206973476683784) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 7674737338654227218470) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 1008911878707740736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161600707) (lf 900814490990870572) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 828750301761896460) (lf 14832804045) (lf 14832804045)) (lf 3178773)) (node (node (lf 123156108132508) (lf 954865381221548056) (lf 123156108132508) (lf 123156108132508)) (node (lf 114912455614661) (lf 1026922977138868282) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 7674728321559367811092) (lf 15906709733) (lf 15906709733)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 1417349) (lf 1117015860944044056) (lf 1417349) (lf 1417349)) (node (lf 99739700883462732043010058) (lf 1026926275673751616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777063) (lf 7305631311597431685142) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 196619) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 981870488190664732) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 5903588682303826657288) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 8781650062872800903194) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981044251920580612) (lf 15436177510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816283967642) (lf 125358553464916) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843413) (lf 8191246156226359771144) (lf 1843413) (lf 1843413)) (node (lf 892989) (lf 999906881764573252) (lf 892989) (lf 892989))) (node (node (lf 121506840682637) (lf 1008926172627337306) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 7379535399074901999670) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457250336) (lf 7453376395475658784780) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3506533) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 136349911810076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 1008916275210747976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 891813891356016662) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 7516389387) (lf 647185) (lf 647185)) (node (lf 12886352046) (lf 11543642156) (lf 12886352046) (lf 12886352046)) (node (lf 1008921229322191048) (lf 7453151213295266594824) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695761) (lf 1071957877122252832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256632915856673923078) (lf 94565516541959) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 483359) (lf 15435956326) (lf 483359) (lf 483359)) (node (lf 12765561280206010400794) (lf 7231790286609372577804) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195139) (lf 7674755370644922777670) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 1026906483658555416) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 7822338321638029361206) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345375905) (lf 7674521155976508391444) (lf 141302345375905) (lf 141302345375905)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 7527091322972686172188) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1008918474234003532) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 8191291199919214952470) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957193) (lf 11543863340) (lf 1140957193) (lf 1140957193)) (node (lf 12349489300) (lf 119859250413626) (lf 12349489300) (lf 12349489300)) (node (lf 1728659) (lf 8559982879317617229832) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 7305703377987562766374) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 100063074762763) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027619828400288) (lf 7379562415175108132908) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510321741) (lf 5903651734897633214476) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 53328528744465) (lf 918828887084204056) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120453701) (lf 7527172404258653405242) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 8781370836397368541204) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 9740205143287027277830) (lf 3473789) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15906250925) (lf 8412580074508629049372) (lf 15906250925) (lf 15906250925)) (node (lf 7449731147) (lf 1008926170815397978) (lf 7449731147) (lf 7449731147)) (node (lf 15235375275) (lf 8781415875692177211418) (lf 15235375275) (lf 15235375275))) (node (node (lf 5570224147) (lf 13690830859) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 7231916385199915925512) (lf 1827027) (lf 1827027)) (node (lf 2023655) (lf 8560289140584953397286) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 918844284475113544) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 8265060173910305767468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 8781370831999322030092) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 1335331) (lf 900825483422728216) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 8265042170506912530496) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 8191246162823429537812) (lf 1892455) (lf 1892455)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 954873077803057176) (lf 1400995) (lf 1400995)) (node (lf 14027399365) (lf 8043699256020504772672) (lf 14027399365) (lf 14027399365)) (node (lf 61029808136231) (lf 8560289130689348747284) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13422895236) (lf 3408255) (lf 13422895236) (lf 13422895236)) (node (lf 3288719403) (lf 8043681221830785957916) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1035953266137808996) (lf 14027448519) (lf 14027448519)) (node (lf 130857051963562) (lf 8560081968405024210970) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 14630469643) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 13422690376) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826967) (lf 891813890416492552) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583272) (lf 1071957877793341482) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85837127663781805736280084) (lf 981896878281670732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 7453250294686092181516) (lf 6376087631) (lf 6376087631)) (lf 3326231))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8486421118188385828936) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 828753600967917590) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 102263641554968) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1026906484464451612) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 7305541231908302716936) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 828759099197227040) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295408787) (lf 16643981323) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 125358956118106) (lf 4362575917) (lf 4362575917)) (node (lf 2040009) (lf 8191291192222633558024) (lf 2040009) (lf 2040009)) (node (lf 1941725) (lf 1044943977549987910) (lf 1941725) (lf 1941725))) (node (node (lf 990878240020267148) (lf 123152819290123) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571875973) (lf 7527136373262611120182) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321425) (lf 8191291194421656813580) (lf 15101321425) (lf 15101321425)) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1035937872975020104) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243913) (lf 7453367393773962166294) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 116560447045686) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 7674737335355692335136) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18143619768341) (lf 864791193073483830) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575921) (lf 7527091331768779194412) (lf 4362575921) (lf 4362575921)) (node (lf 999920078253867210) (lf 8559955859918876213260) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3285391) (lf 8781650087062056714310) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 12885426200) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 8043735279319965663286) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6778806307) (lf 7305604288900155785236) (lf 6778806307) (lf 6778806307)) (lf 3309873))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 11068532865974057410602) (lf 7084387479601361141788) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8707800064226900869260) (lf 8412697198885266473044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093896) (lf 6272613645666841002010) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473609) (lf 12482723851) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 136351925076026) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 7305631303900850290696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991349) (lf 999900283486847014) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 981886979388424203) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570617411) (lf 8412580083304722071596) (lf 5570617411) (lf 5570617411)) (node (lf 15101305051) (lf 7305604284502109274124) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 87046201075363972919820304) (lf 94565516541976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259986953) (lf 8043735281518988918842) (lf 57729259986953) (lf 57729259986953)) (node (lf 13134604257418583777348) (lf 7453277320681902964756) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 109958679560216) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 8043735284817523802176) (lf 13490495625) (lf 13490495625)) (node (lf 108203214755541699262988326) (lf 7305604289999667413014) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 352267) (lf 1105931) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8265060165114212745244) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 666607519493423112) (lf 14966972619) (lf 14966972619)) (node (lf 7584194605) (lf 1044936278955327514) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 123158993305676) (lf 4094124059) (lf 4094124059)) (node (lf 14967005383) (lf 1071957875511640072) (lf 14967005383) (lf 14967005383)) (node (lf 16712130745) (lf 7674728336952530599984) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223397525) (lf 112159246647372) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412128261) (lf 981879284283686956) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 8191147079233580695564) (lf 14967070927) (lf 14967070927)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 112160655638556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 8265096218100487585864) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 8191102048734865047574) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918820095354028164) (lf 116557292929048) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 5534689829625983565832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503521126143398363182) (lf 8781442900588476366880) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408773) (lf 918828887084204039) (lf 14295408773) (lf 14295408773)) (node (lf 4362559543) (lf 125359358771296) (lf 4362559543) (lf 4362559543)) (node (lf 136354475966664) (lf 5534689831825006821388) (lf 136354475966664) (lf 136354475966664)) (node (lf 210014640652382) (lf 1044949475108126800) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846487) (lf 1117018060974129252) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 7822320307239519846454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025113761) (lf 5903633724897170210836) (lf 123710025113761) (lf 123710025113761)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 10994520702001000833034) (lf 8412490002516081475612) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130305886871749) (lf 8265096220299510841420) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 7453376400973216923670) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 1008892087498440732) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 7231799291609604079624) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 8560226086891635212320) (lf 974947) (lf 974947))) (node (node (lf 1261025489527685140) (lf 918834384642424839) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 141300197695665) (lf 9150404810258172526636) (lf 141300197695665) (lf 141300197695665)) (node (lf 999919527894007962) (lf 6272568601973985820684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 8781695136252470034526) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 14630469656) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 8412724203990356328502) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 828750302298767380) (lf 15369789635) (lf 15369789635)) (lf 3309887))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 8486340029205837201436) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 8486511196778003169364) (lf 1695823) (lf 1695823)) (node (lf 16040960171) (lf 7305658335394219212826) (lf 16040960171) (lf 16040960171))) (node (node (lf 5436219409) (lf 12886040640) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 119859653066816) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 828753600028393480) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 7674728331454972461094) (lf 991351) (lf 991351))) (node (node (lf 6862900449933387776138) (lf 918839882200645643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 8043681230626878980140) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 8559982881516640485388) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 123708011454623) (lf 100063074762776) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 981886980865081402) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676963) (lf 936849887495585812) (lf 15906676963) (lf 15906676963)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 1417379) (lf 119854284357656) (lf 1417379) (lf 1417379)) (node (lf 15638012041) (lf 981890279399964736) (lf 15638012041) (lf 15638012041)) (node (lf 128108608643239) (lf 6493974572352735019030) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 9060614155) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 8265096193911231774748) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 101166881873968) (lf 16040845519) (lf 16040845519)) (node (lf 1941733) (lf 8191291202118238208026) (lf 1941733) (lf 1941733))) (node (node (lf 46731190542357) (lf 15301959780) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550815914) (lf 136353133035596) (lf 12550815914) (lf 12550815914)) (node (lf 16577716375) (lf 8191237149027105013768) (lf 16577716375) (lf 16577716375)) (node (lf 16712016057) (lf 891820490707484740) (lf 16712016057) (lf 16712016057))) (node (node (lf 121506572230797) (lf 116555749425163) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342723) (lf 9150611975841031946284) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 936849886958714892) (lf 53332689952801) (lf 53332689952801)) (lf 3375389))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 125354795368476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 8486484168583169130568) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 7674638250666331865110) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 139275) (lf 125353386082328) (lf 139275) (lf 139275)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 828743704423596040) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 936849888300892192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 981879286095626284) (lf 30238650343447) (lf 30238650343447)) (node (lf 532511) (lf 126459138850916) (lf 532511) (lf 532511)) (node (lf 12765570287955625001034) (lf 6272559594774731063308) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303889002688) (lf 8191291225207982391364) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 253979) (lf 774704900767711256) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 8486403093894271664182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821457) (lf 7231799298206673846292) (lf 17248821457) (lf 17248821457)) (lf 3195179))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 6863008536317934354460) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 981896876469731404) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196222757368004680) (lf 7674755344256643710998) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695903) (lf 85769423388683) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 109963645616186) (lf 12416606357) (lf 12416606357)) (node (lf 14295916691) (lf 8559964864919107715080) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 828755801064947750) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50031738724379) (lf 981884780365135883) (lf 50031738724379) (lf 50031738724379)) (node (lf 140750441873584) (lf 8043618180232095678508) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241869901) (lf 7674521151578461880332) (lf 6241869901) (lf 6241869901)) (lf 3260681)) (node (node (lf 35736342732825) (lf 917528) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503843527) (lf 7527136375461634375738) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 7674566191972782178324) (lf 15504007331) (lf 15504007331)) (lf 3506497))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218155) (lf 7822284264148849655836) (lf 15906218155) (lf 15906218155)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 16040878283) (lf 7674611231267590848538) (lf 16040878283) (lf 16040878283))) (node (node (lf 3422724115) (lf 13422911560) (lf 3422724115) (lf 3422724115)) (node (lf 828762948696850582) (lf 12885819456) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832803989) (lf 8560036922513145774088) (lf 14832803989) (lf 14832803989)) (node (lf 16712130791) (lf 8191246172719034187814) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 1008911876090232843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 9150485875051465343020) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 7305631306099873546252) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 1008911880453079196) (lf 981886979388424216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512069) (lf 7527172407557188288576) (lf 13490512069) (lf 13490512069)) (node (lf 15638241477) (lf 8191237155624174780436) (lf 15638241477) (lf 15638241477)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 1876141) (lf 125351842578456) (lf 1876141) (lf 1876141)) (node (lf 12175202411205714526218) (lf 7822338331533634011208) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805324288199) (lf 7674566193072293806102) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 80999653353768227677749252) (lf 1138712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 9150566931048665137180) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 6124949611188743929864) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 828753601639006240) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981046450943836164) (lf 1106032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816283967642) (lf 126458065109076) (lf 102816283967642) (lf 102816283967642)) (node (lf 1745097) (lf 8560181037701221892104) (lf 1745097) (lf 1745097)) (node (lf 761917) (lf 1044942878038360132) (lf 761917) (lf 761917))) (node (node (lf 121506572181645) (lf 119854284357643) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 7527109351664846848054) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401323032608) (lf 8560181039900245147660) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 6715389547731715719196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 9150593976835685220424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243941) (lf 936849887629803542) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385035) (lf 136348502523928) (lf 385035) (lf 385035)) (node (lf 12886352044) (lf 136350985551916) (lf 12886352044) (lf 12886352044)) (node (lf 114912791199944) (lf 7674512142180183867400) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129722695729) (lf 7305793446681575456800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10256632915856606773254) (lf 94565516541963) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 450607) (lf 136354877866086) (lf 450607) (lf 450607)) (node (lf 122610379350219) (lf 7305577262904345001996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3219847) (lf 8191264204709729747014) (lf 3219847) (lf 3219847))) (node (node (lf 778271) (lf 1116978477548142616) (lf 778271) (lf 778271)) (node (lf 56630151028807) (lf 8043699250522946633782) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397716005126304) (lf 8191029990041315360788) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457325))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 12550758563) (lf 7822239228152575868956) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117020816129425608) (lf 8560226081394077073430) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 12214919222) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 87421711769747) (lf 1116992772206690358) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 7527136367765052981292) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 6125012663782550487052) (lf 6510321693) (lf 6510321693)) (lf 3195149)) (node (node (lf 53330676293657) (lf 981879282806915096) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259987013) (lf 7822338323837052616762) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280644) (lf 828753600833699860) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205))) (node (node (node (lf 9195012228) (lf 3506557) (lf 9195012228) (lf 9195012228)) (node (lf 130304007577741) (lf 8486367050803601473564) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 130857723248842) (lf 828759098794573850) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 119860189937736) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1728711) (lf 7305703361494888349704) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 8781650069469870669862) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477275) (lf 954873081225707592) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 8412634126500250615852) (lf 1613893) (lf 1613893)) (node (lf 53332690034767) (lf 828753600296828940) (lf 53332690034767) (lf 53332690034767)) (lf 3211543)) (node (node (lf 2886000675) (lf 981890277923356696) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 8412616123096857378880) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029942616135) (lf 8560181044298291658772) (lf 61029942616135) (lf 61029942616135)) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 981894675969933336) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 8265060184905422045248) (lf 128107132035269) (lf 128107132035269)) (node (lf 65427854647335) (lf 5903651740395191353366) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 8265042150715703230492) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 9150621013826612281444) (lf 14966989007) (lf 14966989007)) (node (lf 1941613) (lf 891813891624452122) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 14630871130) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 136352864600136) (lf 16711688377) (lf 16711688377)) (node (lf 2023623) (lf 936849886690279432) (lf 2023623) (lf 2023623)) (node (lf 206716307161204) (lf 936849889374634032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85837127663781805736280076) (lf 1008918476045942860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55530505183301) (lf 8265123224305089069100) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393756454942) (lf 8191120057635816423436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490073))) (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 102265050841116) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980291) (lf 918844282663174216) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 7231871356900223533078) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 105557411430411) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 100067101294636) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 7453115184498247565320) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 7231916398394055458848) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 16644137080) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 126458467762266) (lf 4362575901) (lf 4362575901)) (node (lf 15101239497) (lf 8560226073697495678984) (lf 15101239497) (lf 15101239497)) (node (lf 17181802716) (lf 1071965575314260038) (lf 17181802716) (lf 17181802716))) (node (node (lf 990879889489035404) (lf 1117015861950873696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821471) (lf 8781587004781436207116) (lf 17248821471) (lf 17248821471)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 7822194192156302082076) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323595) (lf 9150620998433449492552) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500755017) (lf 7674728322658879438870) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 819740897712504843) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 119858981978166) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 8191246169420499304480) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13745439023113) (lf 864791188308672523) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362477601) (lf 8043600165833586163756) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253867162) (lf 8781316788803793485836) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 8191291228506517274698) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 13422362648) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 8265096208204882935862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024067) (lf 6125039689778361270292) (lf 6913024067) (lf 6913024067)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 7527109337371195686940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 981901274516242516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080077512) (lf 7305631313796454940698) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957257) (lf 12483387450) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 109964048269376) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879316) (lf 7674566185375712411656) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958565) (lf 1044936279760633894) (lf 958565) (lf 958565))) (node (node (lf 120409073885339) (lf 1026922976333217803) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644359235) (lf 8486367059599694495788) (lf 6644359235) (lf 6644359235)) (node (lf 14832853205) (lf 7453178237092054122508) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 87046201075363972919787536) (lf 837769590141796376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307766132963) (lf 7674638249566820237332) (lf 130307766132963) (lf 130307766132963)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 954875276826345496) (lf 15235080355) (lf 15235080355)) (node (lf 15638077641) (lf 8265096213702441074752) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118569510) (lf 7453178242589612261398) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 614411) (lf 100064618266635) (lf 614411) (lf 614411)) (node (lf 385067) (lf 8412634117704157593628) (lf 385067) (lf 385067)) (node (lf 16040714443) (lf 666609718516678668) (lf 16040714443) (lf 16040714443)) (node (lf 7315693645) (lf 7305793443383040573466) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 15033524320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959775259) (lf 125358016593996) (lf 3959775259) (lf 3959775259)) (node (lf 14161600663) (lf 7305793433487435923464) (lf 14161600663) (lf 14161600663)) (node (lf 17249018089) (lf 7674737344151785357360) (lf 17249018089) (lf 17249018089))) (node (node (lf 88521223397517) (lf 112157702848523) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1008900882047959084) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070879) (lf 882806691430170636) (lf 14967070879) (lf 14967070879)) (lf 3277083))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 116558702215196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 8781415873493153955862) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891447050372) (lf 119855827861528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914795126800) (lf 112161729380396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 5903624711100845686792) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 882806692772347936) (lf 16040911055) (lf 16040911055))) (node (node (lf 954848892909928580) (lf 918828887084204043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532539) (lf 126458870415456) (lf 532539) (lf 532539)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 1071971072872398928) (lf 17249018081) (lf 17249018081))) (node (node (lf 270367) (lf 1117019160485757030) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 8043681236124437119030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305041) (lf 6124994653782087483412) (lf 15101305041) (lf 15101305041)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 8486276978811053899804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 7674737329858134196246) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433735) (lf 1026906486276390940) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 12214730806) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 7305586267904576503816) (lf 1745107) (lf 1745107)) (node (lf 974931) (lf 8781587015776552484896) (lf 974931) (lf 974931))) (node (node (lf 1261025489527685128) (lf 918834384642424843) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 141300197695649) (lf 7084387488397454164012) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810525) (lf 7231799293808627335180) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 35736342749213) (lf 15033171992) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503794375) (lf 1008906379606097974) (lf 15503794375) (lf 15503794375)) (node (lf 15369789603) (lf 7231844334202947633172) (lf 15369789603) (lf 15369789603)) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 837755300114546716) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1008922872280514644) (lf 5436465227) (lf 5436465227)) (node (lf 15906660555) (lf 8560036932408750424090) (lf 15906660555) (lf 15906660555))) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916741) (lf 7231871349203642138632) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 8191237165519779430438) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 954868679756480523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 8265042159511796252716) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 8781343810401557757964) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 123708011454621) (lf 864793387331960856) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532530700077023300) (lf 8412724206189379584058) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15369789637) (lf 7305793440084505690132) (lf 15369789637) (lf 15369789637)) (lf 3408201)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 15369347235) (lf 1026943867054456856) (lf 15369347235) (lf 15369347235)) (node (lf 8560226109437932765320) (lf 8412724209487914467392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 135805726957799) (lf 828750302432985110) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 85770966892568) (lf 1663115) (lf 1663115)) (node (lf 909359) (lf 8412670146501176623132) (lf 909359) (lf 909359)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 8560226083593100328986) (lf 1941709) (lf 1941709))) (node (node (lf 10182728842672787832836) (lf 15436144742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550815898) (lf 119860995244116) (lf 12550815898) (lf 12550815898)) (node (lf 16577519767) (lf 8560172030501967134728) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315186360) (lf 909834889216999492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521223348365) (lf 1117009264881107028) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 1035922479812231212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457348688) (lf 1044936278015803404) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 126454307012636) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 981894677446475848) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 8560081966206000955414) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253969) (lf 126452897726488) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 125355869110316) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573325) (lf 7231790284410349322248) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 999900283084193824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84022336846697872777953286) (lf 1008900880973791243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873583) (lf 15301738596) (lf 3959873583) (lf 3959873583)) (node (lf 12765570287955625000986) (lf 6493920523659648335884) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 900805692213133336) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 900819988549009462) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101206689) (lf 7305586274501646270484) (lf 15101206689) (lf 15101206689)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 12550774955) (lf 7084369465202851627036) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 8191264178321450680342) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 11543085063) (lf 1695919) (lf 1695919)) (node (lf 1466517) (lf 112162668904506) (lf 1466517) (lf 1466517)) (node (lf 1794259) (lf 5903651732698609958920) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 7305676356389798494246) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 1008906381149601846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441873568) (lf 8264979109117012951084) (lf 140750441873568) (lf 140750441873568)) (node (lf 6241869853) (lf 8559964867118130970636) (lf 6241869853) (lf 6241869853)) (lf 3293449)) (node (node (lf 53328528777241) (lf 16643981336) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 8191075026037589147668) (lf 1859779) (lf 1859779)) (lf 3522881))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 8043645193033766928412) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 1117009263874408532) (lf 5302214727) (lf 5302214727)) (node (lf 16040878251) (lf 8191120065332397817882) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812127763) (lf 13690830855) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277862) (lf 136352327729216) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14295802005) (lf 7305676339897124077576) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 8560181054193896308774) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 105560632983563) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 7822338316140471222316) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 7453205258689818394636) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 123158188531870) (lf 1035930175722176536) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 8560172037099036901396) (lf 15906676933) (lf 15906676933)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 15369347205) (lf 1117018059967332376) (lf 15369347205) (lf 15369347205)) (node (lf 12175256455500754599946) (lf 8043699260418551283784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608413863) (lf 8191075027137100775446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 94560952975371) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 8412724189696705167388) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 6493884492663606050824) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 7231871362397781671968) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981046451145187332) (lf 1138800) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362575931) (lf 14227996756) (lf 4362575931) (lf 4362575931)) (node (lf 2040021) (lf 8781541966586139164680) (lf 2040021) (lf 2040021)) (node (lf 1711431637323710524) (lf 1071964475802632260) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 720662262378037388) (lf 119856096477274) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840344261) (lf 7822257256844736544822) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321437) (lf 7674755338759085572108) (lf 15101321437) (lf 15101321437)) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 6862963500321660567580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 8486529204579442917448) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 999900282413105174) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647179) (lf 10469212167) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 123159329751244) (lf 8191020976244990836744) (lf 123159329751244) (lf 123159329751244)) (node (lf 62129722499121) (lf 7674728328156437577760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 94567329038380) (lf 12282159251) (lf 12282159251)) (node (lf 450591) (lf 16643981424) (lf 450591) (lf 450591)) (node (lf 122610245066907) (lf 7453151215494289850380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 8560199086184591867974) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 11543085080) (lf 10805829787) (lf 10805829787)) (node (lf 12027628456416746422278) (lf 8265060179407863906358) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859683) (lf 8559964871516177481748) (lf 1859683) (lf 1859683)) (lf 3178801))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 8043600157037493141532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1026932872743518284) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355080093924) (lf 8781587010278994346006) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 12214255627) (lf 3288473613) (lf 3288473613)) (node (lf 3691405351) (lf 125356808634426) (lf 3691405351) (lf 3691405351)) (node (lf 14698569875) (lf 6493974564656153624584) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 864793387331960843) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 7822284272944942678060) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 6272586616372495335436) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 53330676293649) (lf 1008900880973791256) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 8043699252721969889338) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418583777378) (lf 7674593213570546450452) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227973))) (node (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 15906218125) (lf 9150449837458353291292) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 1026940569324912730) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248810) (lf 7305703371390492999706) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 123158724870216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 7674638242969750470664) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 891813892698193962) (lf 2023607) (lf 2023607))) (node (node (lf 51129505521691) (lf 1008916276754251848) (lf 51129505521691) (lf 51129505521691)) (node (lf 42336097181763) (lf 918828889500385324) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338139) (lf 7305658327697637818380) (lf 6510338139) (lf 6510338139)) (lf 3227927)) (node (node (lf 3422871587) (lf 1026926274868150296) (lf 3422871587) (lf 3422871587)) (node (lf 114912455614601) (lf 900825486107148352) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029942616103) (lf 7674755343157132083220) (lf 61029942616103) (lf 61029942616103)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p34317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c3bcc84d0ef11dae02e80c500ba1dac430877f20f204da85cc6b9095d42de1a381e0a16b023481850b38fc61d3a858c05d011e1d2484650af886212f23b4c0c50fee1da282ad05503cd42b61b1841ea1570d2c0fb5007a00e03127f1c28d1fc542a63f287f790e61fda853c09505320362852c05d018a1d9c438874f00ee00147f25009818a402409c47e7818a1d9c3b5887110c21d3c3f38075000e0efa851c0c50ece1dac43888610e9e1f9c1df800700ed4286034829b01b1427e1f484aca12f06d40459096a13b035c15c509b910a1cb284cc2e30f5d425e07b909585c640c2849c03b01414246072847720e94236237805d06c64232847c05d211b0f8c1e0508b81ca11f43009074a10b42140625089901212ba843d021013942163b5875300ed420e06a83fb210316dc26047718ee2031283fc4f70a5941f602e8149027141ee06982b8a0f30b7411d50778ea6203283ac3e50e8301743a050578292415a839c76701893f967f2822ea0e304ac27c4abf865e2afa3e1c7530f8541be071807b80ba01ea836c14901c60a1c3d7506b80ba00fc1f58074a0d30d1c15850678b2a12ca7fac34305751ebe02e9015104a1ebc1168013000a3fd280ac05d0eae1e0c80a5007a00e08ca832c33912bd418e805878c8e7b0064062873d0e751ee641287b88fbf21843ef47ed8f9e1fb2810d021018941863b480c48e8b0c3c062874502ad3e1606284ad1f0a1d9a3bac03d00ba038c0bc80750eea045a3e9c7d30691417e02e80db013a01d482ec7530ebd416e07b813684930c3c1244fd780d23f5a82cc08d0491412637290488f8f21dc3e3505780ba038c0d681e1026e415680587a2a0a701948094765901e1f3c3b247638f7220943b1505185360aea814c09104f240a23e9c8670fa51d1e3a3880ea09f0a6c11d47058e0a1c7c432887710e941361e785188e0f1b94383474d8e9a205a7ebc29b1fad412e7dc8598a0931bb4382504784f2069a40dc8771035219e43488668edf1dbc062504582220b6a821c6e50dda1c1e38384c70aa62194273881190ee2042820c4791fc140fe0f78358a07b18fc7b847758eea21cc3a8503b8912036281cc4950b213f6e0638fdaa06f092c3dac0c50e7a1ed23d9c8710f65020e0258082a06b21843d550338f461d4e4308752a0570184815503180be0314804813ca05f16dc0fb502d80923e2a815c03d00e51d76439875c9fbf3f7c157502980a202aa813c7a9204b21cc3da5007a00e1eaa80cc0612031408e0d5817b018a027c810c76710e21d6a801c091008e02aa3d3c047009206923a4c7ed0e8f03143a487708e731e9c3d787390e8e1d3c3f59002a03f1dac0624741818a1d9c3b587390e821d3c3f39003a00601da80ec8610fcd406e3d788250fd540660fe822ea02f0d8c1e3501580e6000c09b47c1813a0ab43ae88730f81404e024807ca023025c807c48301b1403680480c4a00b4014062500b90c21dfa804c77f200f21843b550058eda3e9409b47c58e8e1f12801c0070781400604881971fb51dee438877a9fff01cc7eec0c51fba1d3a3c7c84d0f1d3fc67f887a69ffb06cc09b4ffb90e21e9a3c5c8730f151f8e43887e28ff703143a2c78b0e7b21cc3b4400b82b21e2c3c7873d0e8a1da43fd80c50016106a7fcc79f03c505c604981709fef03f40a147818f0221343d64ff5826e01cc7f9c77b1fe321c43a74fef83c23fb608b8feb8f423fa643987749fcf1d1c3d74fe58f5e03143a3876e82eb024c0ba4fe383fa08b20bac10502e93f861568fdf818a1efc7eec8710ecd3f6e02780aa9fb32aec3218ab89faf080c11d48578d8a1d2e3a588569efb01347be4fd5812605d2107c20d041e1b8a3a6c74d10d93f4e2ae81d70b313f4637786470e053f3e16082da9f9b3e7c01b4fcb840a01441114fc98b2e3f1e408887710513f1637287069f8715a4393485f90be1b52409c8691025206640c88830f291e1e3a687869f8301541114fbf910620627dec5730d360e9c23048818d2e15a4214846090a71cb436188811106214a7ddc5971f73219c434882a9f6f007c01983ae9f6b081c7d9c20506353ec6289850d021d020e032841501053ebe391856f06aa07e22d9c3710b653eb639786669f5703540f94fa980d61bec1eb4fa78fd23e9642687808c3b01ac24583d70c2618743714fa38196034401b4fa18d121b9c2f288378e3e20dc43488789f3f081c10486e29f3b1c54296407f80ca104403f4f9b892a03627ccc56f08cd3e5e23784b09f2b019403e4f9380ca103403f4f9181fa04ba7c7c69f0e4d3e362d68f829f1701940404f8986960aea7c3c7e31f0b21c440445bb853a1aca2d9c097091610ba2d5c5bb0b661c9a2d0c5ab0b421c9a7c1c4870981168e0e181f103e61ccc2d187269ef7025c1b58f7a9f03121403583f306d20f5a7bfc1c30b5a121c2c84f7d80ca102403f4f7b8886120c2174f7989b2136c7bbc221043200da7bac5770e4d3dce105825e9ee31b9438285df1edf219441ac87710693db61328f6b8e3e1ef442c887a9ed31a7c7b3c56f0e4d3d9637086d9038a0be27b1c5510a6d3d864318f5f910622027aec6dd0db218d431782a304753d6e37286f10e0d3d6626984d5006d3d5e34682a90d913d56105829f04853d4e1548f518d1a0992381c6e50e053d3e25184a718b9) (ReplayFast.packedGroup 6 0x135c2b285890a89463607f81bf031a05b28c5c223058a0b6a8c4c0e1008610e405051338d2a44ca8c3c16d02e204342a251858572035c25e5181838646028c1c5b50e4d43a6208804a8f6f0b8c12787b71e8f402c09e4f3d8bb243a279dcf3d08e611f479d4f3d9e8e11c479e46278c42189c3715181853a03628bfc5750e4d45f61ba83730dc545ee0e0902e8103023414780810ee2005c8bcc7ed077d440613c90008e8b0234147874481030234147830f01013fc67f8822e833b013c0cb9101033a16ac8b981f8a2ef16dc2615175a15a0eba8b9c3510e4d45c624283d6a20309f4880516f869a1c9a898d131046145b62018f8aa2d70fdc1eb5169807601ca8b3c339049d459601d83e9087201d48b1d05d013d45860e48142a2bf1a5c341515d8d2e3dd27fcc77b1ff1456e2e585f8a2b30a7415c47b580ce1ed28abc7b72016416a8aac0d303e1454e148901ea2a3035c25d514f8b5a07d28a6c5730e4d452e187828f0f121ecc8a48013049d452618781b502ad451e164831aa28b09ec34186df05b5450e35991418ba21a0a89fc35f077d1f3e3e787b0a27b078c04f913b8eba1e8289cd0ad076544de14385ff226b1adc35651338b961a0a898d01b078944be2e88634a25b3fa408c512ba066078a894c5eb0dc544368868116a24f03cc08b5125803e3e52891c439013d448638a8308a23f121425d511d8bea446e38a8666a2331dec09c511784fe1c9a0cec19d08b202b288ac5fb0cc9444e1b483aea22300d41d8510f9f3e088a886c77b0ee5442e4188ff8a11320c48444fed9fda078a831c13920c60562884c75300ed441e249836907ad43de87b8142a20b1804881c35f0781440622d80aea1ff124c06c50fd8d12212287dc36907ee0eca87cc6970e4d43de08382daa1eb1a6c7ba50f38bea0eca870c75f0eee045a867c75300f5430622b80aea17b0da41d950b18f72092a856c36f06da1b8a84fc05104fe117c0575097836e20c2849c875105e165a848c7ad211f3e9409e508b82923ff283ec7150cc941ce027819721c10bf637f82f685eb0bd436d82fca0db08cc834d01b0781419e07b813c8ed701a43b5400b811e002a3e0c0890f81417e04490bc9fcb01847f2500780c2401a811c0dd2045405e0479090a0270a1c8454faf88ee42c239cc0630e7118761b8861c849302341244f5381ce427a441c47320cd21fe144906890fb023c856487b8526425a43cc479202d1dd6079877490ef022482f48738aee3eba438c1ad219d21a603590c090c306b483e485f835a41b242ec471211d2166044909280ef017403b407380ba01ca03cc05d00f101d602e80748bc31b9c2f045e38dce178a0abc08b02ad08b6030822c81430224050424b811a092a0acc08b02b1056e045815a8787018c1e143c180c60f0204ec08901391076047841c877f018c1df43c780c60f1a1e2c063078908c60308230846b018411a422f80c208ba119c061046504f602f813c8273017c09c413b80be04ea09bc05f026d106e047841a813f022404f44e98dd213a2275c6e909d5139e37484e6849f0234127441f811e107a272c6e909c90936046824c90a30c947a945e58dce17922eec6e70bb9177e37385de909f019c809484d90d2217a424c87710b9200e43b88028f7721dc3dd479790ee1e5a39fc8610e7d211643088448eef21843bb483190e241ca39bc8710e6d1fd643888488fb321c43fa47d78fb21f5a3cec7d90f3920be418882e904320c441048179062205a403c831100d1fce41887f28f3720c43cd484190b22102402c85910091fc642c87f09073216441c46d591061b5241ec88310791f3e3e78850908f1f3c42348278f9e209a407c7cf101d1f863e787e0904b2094427432b909a0caa3d2c84d0f491cee439873a8fbb21cc3ee471f90fe1c7a43ac87d0e3d217643a871e8f9321ec38f474390f21c7a36ac85d0da90cae3e4832a80331d0c00c473f8e7e006239dc73b00311cde39b8018a1e30c3c0da828f06813f8e0308fe29ffb03dc02f8ffca1d706ac875504f80d2413a217c097085d02ce04880b2815f0244057423b80d208ea121c069048508fe034823e847b01a411e424180d2090212fc09504bd3dce04a8f7287af01ac1eb414380ce050a056c091015902ae04880aa81630244058416f812605ba0b6c09302d905ce04981729f2701347c94f5580d23d52877c69b0e4d43b60e08ff780ce3fda875c08b01e605e40ab50e98bae00da3dec8590f7940ae072902aa1cf0d3c393869b0445438604880ad015607cc87081f09ecf1ccc7b350e580ce07040a150e3851203a41a382ac80fb011c033807ca1c31ccc7b4477f811606d418780f700c20a4c0fe82e30efd437e34f8460a0b706d403082e320b543762d890db8b721c9a86cc1c30b5207ca3bfc24f0f6e21843bf813ca1af164486ac4d70a95434e34c82808f9b20943e650d18e460d523d5c7ab10c21f2a5d0cba1065e2ea23d7c1b90f5d1ffe3e787fe8f1321c43c450cf81e2051409b50cd8126071c85f50cb85360ae23dac1c101b11d9e101822281031ed4127404b80ca012c04040c5818a1ae43b388710f7e0ac2864c04700fd431e2db81f28edb1db406250c580963e52861c0471f29430624280d8a17f121c06c50bda042028252aca5506622992042c04d010942ee14e82baa0f3)) (q (ReplayFast.packedGroup 6 0xc5a97bc56b034d4bd614a822ea21312b4884880ca5e7011c7c547df8fbe1fe2978cfa307ad4bbe24983d6a5db174434252eb8c3e49d2974c0d503ed4b9e1b5842ea5cb03cc0c081588a7f14fc7ea52e3841e08ea3b1c30f04c64b8c0ab800300261d8a971c7910f1e1ee43b08249000a0272970c53302b51d8e1428762a0cf06cc83352df89b20de437152dd851a08d296dc05709ee0ed296cc19124254b5e0dc813ca0c706cc07b8179028a418a96ac069047a00b406c52d390ca20d42ee48199032061a968c6ef0e054b3e26792cd8dfe1b8a964c68f25914b2e26b8545076e1462964c3870c9a1772963c6d109cd178e36884e30bc54b162148468a5671724959520b8bf2016490552c38aa215fc29a52c18d3e02a414040b380a602ca8a0c097012a450295fc66125754af66768edd07be3b7a95dc7310e2d4ade95b88e69fe33fc403b52b98dca157494a52b78672238295ac56f0e6643e2959c6590bf14ac625186c2a55f025c049856b0a914ab69568d550866353a956c435086e391a849c4a521254aae37082daa55349042cc52a785720d6a952c81709c94a862bb8466a52f032c0648097012a1c8494b51f18d661a126e4c8491b8721948244dab812e025489948cfa50a0c1c4938dc911ce236c47092a3123e0324016823b0696087495086f10dca233c343869f118a0c8c6d58e071b82370c424891510ca47c26e1c5630aae2612467c6f1012e025416c8fc510ca20d46d588cf0c921a242ef85bf0d0536ae6e1830f1b554a8e048809521a54a8616c8091012a024c0cf81a506961c94140529f8122024c2ba812b034936ae04880931b554a568e287429b93098494a4dc3812a370c94f817b0302372294fcdc30122025469a81791ae147762ac91dca53b1d0c43391e0a52b025c00e8095005a4a528eec6e510ea1d0c40b91dc9cc7131c2734dc1812e024c2b38dc09c0f00ac00e812e9b8313442a54dab9b820b8c6d58e0703063522308c6110dc5370604880931cc637040c18d5ca5371f243a586c290af215c3e44dc3812202540498d5f1cca060c6e152998196032404b8095252f450c34046c78f921d2c3635295a266088a949c649123d1cde0fe8736a523205c4368f5aa51f1304233528d8afe14da945c09701264352944c03b00ea417442c52878e9a139a942c02b018e050a941c18302f235a2940c0c90571478e8f18742a413482427247058dca1c1293fc29f041608f293ed06b1fe604da93dc29b24e949e602980ae84272c6c584838715f5084610882130dc549de04682850edd49d6101823ca4e711dc1b183c72152107a8b5c36922d549c61a582b6a4df11ec1b18605078d49b607b9008a4d7023c23c8830a4d30a4c0de901ea4cf037c0748c9aa4cb15bc2268726a4c7070c06c5261890a12f292fc29904da4976102825ea4b719343248c44a4b31a2441e52578c86191c31f8c409edf19242f28f6f0e05479e26b91e69313016489c4979930225e41c4898893030e2c1c28980a4ab10d42198d3aa4a71b14928c74b10d546868d083bea49f1a1434b842e9bc30a1c1458de0a49b00ec21a809ea49714cc20d476384c602743b19058a49318ac12152478ec2027a922c1b301ee055a921d05d013949064178874a47f039c2379008a47b16cc91dc6970cfd48e607880f71a5d48de0858fd4a46b1cec3a8500980be4022919c059006d48c62e986fd0dc548be23f85fd078148b635c82b0876f122c1db522b9b7a14046db500d835a403409d52298ab2165c414882b1022219c27584e707ba1b3c38152278a3614841d7427d84fa02ba912c35703321c9a911c2c9062948862bb80a9034d487e24a85baa43b3d7c396521b94d20c9c5eb483d8b82177a419c60b107a20ca444c82f111148663988726a42f15b48e1521589ae151a909c0ff02d90ede1b883d6875b0eb401183b6a4231f24907c74b0d914836029844f24170dac1d75209902e21d2903c72f0e4d48162bf85510b31463e214918ea407204441a85dd0da21392900c4d109f147e62b486ed0b9610a42a291f90cf947fe1d384f8a3fb1bfc28c51fb8dfe0be28fcc6a10af61cb28fbc6dd0bf201641b683aea3eb0b0c8f9c257063547c63248702a3df172c33e51ed8e6607bc1ab51eb8ad210a42a251e98ad6479e0b38546a3cb15fc29c51e39026139a8f0c6ed1f89477e414882b1022477643384e70d9e3f128edc1dd0b3910f6252868b0879476609484f88b9f173c2e68036a39715748e551d789a215128e0c553238107ae0f580d884cf0aa413351d584ae19fa8e9c2570629474612b91cf85860c528e6c08f0112129421e51cb8116022419391c983b2061a8e3c81d238b219c7e251c38e661c9a8e0c4c70a7546fe03087eb203a3f9c80f800f045d46f6047847b106146ee04880d8a37315a42a551b780a602b2708c1b9036a06f470851b58eba1f928d9c3c1216601da8d8c05f10f23e9c09e48718082017c06e91ad10e246be3bd875aa35b060c04e51ab85120d1c1a051a9807e03941f58076a34f174433e51a58ae2069a8d1c03f07be0f048d0d0b300e9366e6d186051b35467e2b2856f02de007c056519d808e02b22c6c58d09ae15128cdc1c5020a05b28ccc69f08d1465e35a85fd0d5944ee04e913b03c5465608582c302d9464e0e28142a32306e41718136a31f) (q (ReplayFast.packedGroup 6 0x1a7415c40f9850e016c830876f25fa1cec7f386070c0603e407d822d0daa04cc4318703117918de31b82d92631234e14990988c6f1d241ec80d111a618dc1f288f98982380a31bc74907b2034403588f88c6718dc36b863291a71d241ec80d100d6234c47cc4c11bf1234e3a483d9026a0f7c9808df311a623e4333531b819a07da47cc63b026a0e9c49188f92092156c7dd48d3826a234a98cc74907b2034498c84c11bd94c663a483d9026a01ac29684f724534c0487951ff9c72052475750f39e42399e1ef8f189aeb00a400d90f291a7248c91488fe8e930f6409a806b00ca1d244698d05265a35d483f8dea9aeb1d24032806b11a634140338e3b028e4c624c6c98d1cce06046ba498d830605e46b248d391a60fa43a4849b094212a425383d9026a01ac033931923fe263483f922b9c86052475e498d819a01ac03480670052006c0f981f7031a06641a7898d0e4e1a5c1d88e431dd621ec747498d8e4e1a6c4c651ffa632234c1f483ed0e920f6409a80cd00d6019c915930703e607dc1a7931b028e394c721852d09de47fa98dc74911a64c64033922b260e03340fb834f03e60fb41ec813500d632dc6fd8dfd09f614b48ffd1ff0aea4c2e2f88726a457052c0a4922aa60f01ac0338e1b24db051c6e851ff819a00a400d81f303ee15d41a784f90e4e1a5c1d85071899e15cc8ff500d8dda1cb24d8c4290cf9264e1718293201925ae2a0859091a701ac3a4806500d233c40338ccf093612a406688d319ca07cc0dc82e3052621ec66c818f031a329465c808901e240c2469c3d9026a01ac3a480650a5a019c66784a7263605140eb8cb90256234a44ac69f015211aa3a4c49b0952129c09a83e107c60f6c4d8904910ca218c43688111ebe20bc4b589930ab213ac27285990d9e13243a4814511711d2644a806900ce019402d8cc70e5a06bc14986050e920f1a4b5c96b094e0f84250898d07b24c6c267813513624124436882f1fa6234c2b99071074e199a4b5c135094e0f84250898d07b60f8c1ec80cd00ca342c9998d1720fe33044b584f32636051499781f7069e43e24b5c3d912d53bf62ba907099af0d8c20d4979836649b24b9c0cd004a3dd40b7496b826a14b24a2c5670e4d233602d82e30526223c80648a99152326c0c08cd69153060c0bc8c98826b03340328979026a251438a88a9119a25ac0fb897307c60f6c68184f70e7a4c6a4b9c71526164c6a4b5c3d900d60194014801b12e634144b5932c92e70f64032802900360f8c1ed8d0312d74c1c1d948cd8e2a01941ec870f019a00a400d897303ee22c439e930b07c60f6c6708d0303aa13dc1d79329119925669968d0492af25644ab48a9a48e1494066813503ee251438a806900ce22a44a48e9d05c6385a4a2c13512f222642929247128a25ac06681f726623bf4997533b80d6019468283e11a154ce603580652671251606681f712922514998932ea67333041f08cb8a66f15642cc5335802e00148d9533380d6019c0328cd507c2333a998c06b00ce0fb41f18e5302923b22997c06b00ca33ac1f08ce4a6570fa47214ea180ca340a65bc06b196e0f8c1f48dee996f01ac032891199720f6c65b473d80ce019475041358a3e4c7c09a85250052006c4bc932b07661c54478806511fe1cf44884959894e256239ec3891a0504d64bc931f26561c54014801b0a4a0ecc99788f0826704d4099873ca65f01ac996c3e307d23c52995d30712154ca69928f74a64f1d3c3f183bea36b46d404f53258052006c2f883b2860b1be418292baa6470f8c1f08d2aa6431bdc38b531f8dee0c1c95d531b91624c6625388b8a60f196c47884a71239491e37c83032611468e1af91a28f871f0c1574e61829222624bcc8990a4a25e47304ea19b663a8465a909180ce019477dc14519953a860338db300ca33826d9cea10292052c6d94ea19b9a051c70b4983a12208d2468cf7511a126066688145197925e606880cd0b22147c28189811df61c543899301060e25e44bec56921f125e603580690052006c1d79247260e3b347628ebf1d424c6c300897d13064c144bc530780d6019c0a493191151491e035806519ce349c68c8d1307ba22a24c0c0d1019a1644297851f00d6019c014801b03ee07cc39881770ad61c9c9808307260e37b40cb818d0d2a0ecc98f8f211c7a36547458f190076036c07b81b307be05644be878f1302491a98fc0651a0d4c1e03380651a0e3d360a38e3c9e8b052475b4e618a4a398498f4efb81a213049834e618a4a226403280d10e2a3bec73084c11a493986183806b1cc205247688ec707ca23c2730c06b00ce39847288e1f07ca22a2669c06700ca334c7a28ce89df7033477d4f45828a32fa77ec90b03ba23a277dc30703ed3bd67a28efb1dea17f477e4f459e9a3d0c2ff8f449e9b18043028f4ca63f4c04795496b866225aa4bfc56b02ce06824a2c95703ba2512454c97f115207744b5531d8292052c6dd531b9d7e0fac76653199c9e0f9472e53178aea15dc1d75315a60a22d2989c0cf05754c4613682b6a61f15ac393530d85920bfa985c06b00ce019471d8d0502923ac2984c06900ce0b0417d530780ce019471e8d0702923ad2982c06b00d24c0e2e48634a603034426052ff8eaa1fa41f183bf000e01d28d5c1af23554bf61438fe4a5f71ce411752f98592) (ReplayFast.packedGroup 6 0x39847644c8d87b24d0247cc0d11be922e6114806f00d63c5416c8dee8997193c45c42d58b9217e2114c06f00d6019c1ef83e305aa132c11490f3195a38e2114c3e307be01bc11488f91be508a626585b5045215bc1f283df00de323439383df00de0f9426585b705aa0524761871504520f646614c8d87b2019c725871519861c9a274c2872045132e1f183df00de0f6426582d909d1132e1ec806b24510b5611483e507c60f7c100806f07b203440358cb105aa43cc260847d099513a69808df285ab08041ec806f07be0f8c1f28229196211f406884cb098237cc03783df07c60f9406883d9040211f41148cb10996130479b857b05aa3232265c1bb0b26148c28d88bd115a4124432881109d2132c2638ddf827232fe2c388270f090b569a2806b00d2019c37d85190c6a13c438a82d50e9a22f2658c57b01a2019c71c8e471b6a392c38a88bd098241242da8865102232c428d82d5915a0b549a286fb09d213143714cb18cba146c65f4cad829216dc757422987c60f7c03783d90452034425e8df284530f8c1ef806f07b20b9411448cd81c605244664c8d8e2a323247cc3e307be01bc114c2d91e3101be1ec80d10052006c9a1806f075e13dc1148cad07c60f9447c8e02995b01941ec802900360ebc27b80d1267232f447cd227097521e62fa83b080df32b416c820126860f649a3806f0ade23e443c83e5267a380a43cc43108fa01a4032805b197a32c466084430c0232ec43c83631b771f94648c7f7083923e603783d90a3635d2114d34b195903e607d935080df4d1c100934308fa32b41ec806900ce4d341f288f90e2a4c046dd8ddf192206ec7ce8d4108ba113c22f8dff06c64d446f3808f050e03941f2805b2032407c037901d01f20f1c009822920613e761ec93010e2a10c49a78de701f63e749a8d16f26253e762798f9ca69f036c01d80691bbe016c00d8027050e417c13085f5044523e606888f8a69b019406884c119794d1e9a1806507c60f8466085f5268d1d1e3a384b0a68f4d0c1f18cad07c2019466087150c6d4d0e656806b26864d1c6fc806b00ca32e41f68dfd26971c541ec85f50ccd4d263b888270b0d4d1e16c8cac8c131a8c304474d8e9a41229a2c06b00ce1b7436b8518a6870f6499485af267937ae39387130a5932b66f583d9195a0344260933d85c2460a90ec5b7260137ae0358065243a13dc65a8deb07c637b290ec06507b248749a1933d1a0d4d0e90e83d907c635d499d521d80d63c84032806b243a3412656c3d900d61c8c2799345268632b46f5534580ca13cc3918cad19694d0e1ec8029003613cc1d7845307c64cf61f28d751e5942ae37086db0a3140660728287106240243a7800300e53ce60fe8fe49d8f0a3480c42e181a20b82694c1b9213132b6014801b1e71179e2b783ae85c3115425e420185c20f6410085af0b6a034487c84bc840332b410080650bce0b6468445e784020b846568ec71a520f642cf85a70bce0f6c032802900364cf48558d02a67b0194393933d1a2e4d0638a933f8d2a199a99ec4f72229179e7638cad00ca08041708d071a52179c69353259a4210dc654531582ce4be22f3c7150b4e167c1ec872705aa140c27d85e69a530f64032802900360f841ee8d131a4a13dc1d791150b4e34a2763ccad05c208041ec806b00ca00a400d8d191a36169c76383e72156343a763c065195a01ac68d84fb195a01940358d1d05c2346c10083d91d8d4c362a98e629d8f01940358d050e2a169c2cf85030e4e0b542f3c6e30bce199a656c2e1040232b428d83df07d20df41ec80d100d6019c98685a50b6e16bc2da8e511d8e05244568727071212f434d88b4a61b01ac16c90f2a43b0f6403583e307da35d47924cad85c2080465685a70b4a0f64035802900364874855932d1e31487616c8200a22b00a400d83b30d360eba877ceb507c63ac275fcebd07c63afa855c4f71e730ecc65f83ae9bf73cd42db8ec0997f1a6c6944cad80d632b416c8f22995b0f641f183e5195a16bc2da851b01a232fc79c8f1b0e2a1c9c6fac4bd19871a6c3334cbf8052006c1d990ef075d32b679a8f4b09ee35d2646c3d90cc9269e381921d10c5268637f930c8c6f0f64333420184020b8631b890a840308040358065197237ec0338db70b5239846e8420187b2034410083e307ca0b847018e0506cf169426042e18c6e242c1ec820107be0f8c17042e581a212f2170c51b05c235d46fa42e18a3616946ba8df2857f3fcc43042018402148c09a420180ca32fc31b806507b213ec28182010a36167c2d285a7262908060328cb507b2269c9948cbd267211c41f082bf05c24454449820113410b86066806501d603b465790ab19650afe0338065037232b2100c065040201a46588067195a323402d82e105ca330c15f8610840301940348293196107fe10081ff0da90b9680f901d078e00541b3836520620b9499242e18c0a0a5480f901d078e00541b3836520620b9417093258e061b544315315997a32dc99c93250e4d18de03285930e9218dc98a932919794cc63f4901d1f4a407c0068138a6530f6498053158b264c5298cc3dd1a254c5616c80d107b2019431b87490982341a7e8c8bd1f8a3f4482486eb116e18ec32693149353191c32689a89a53009400d86079eea04ba099c6050d6634a207dc0cf0cce)))) (q (q (ReplayFast.packedGroup 6 0x1bc24d81cf243a44744494cc3819a006c0f881f3015a16c422f91c29127224c6618147198601ac0348d7f1dee3d04788828701ce34a26bfc06b00d20fb47798f0f050e03946944cc380d6019c72783ed1ca532c624d806f039e32c46618d1b828e226267bc2dd2241336615483250691330e03580672656393a658c3d92439329665283e907d63d02652cf3107da3cca449c0cf1f1116ae2d584c0857f437498d41cf80de126c0e78111260e22620e7c893039e0afc0d7849b00de052c035806900ce32947798e4f1e1e0ab6156902a994b126c037814b01c600f424e8cb0857f073c24d80e300de00f40358067194a127415f8e3b035a330a15fcca5093a126c1f683e9057e073c037814b01c600f41ec8cd901e206b47f6449d8b26127266cc06b00ce00a400d8e431ca61c5498b80f8994b073c449849b00de01ac03480671de6393c078931306860b8c82b42bf839e126c037814b112d0ab607882be839f224c24d806f0296038c0358067039e393c0d6806700d6393c03488d31de5073e037818302ee126c0a580e300d60f64034806700b6006c1f483ed194a38ec7148d511c86394c05680ab08ba1c54227826101f239347198293011e11bc815874f0eae20c43e281cf055932960128177019a01bc24d83e907da32940b78183029601ac1ec8069003603c40d68cd91dbe35fc7758ef7015a113c78a806b00d23bc40478cf70e2a03e476d8ed7050a48fa67bc029003615a4678c4f3075d336624d806f052606b40a580e3213132960bc81770296038c035806900ce016c00d898d1cda3a1c7068e8f015a06b422e844f08be3a449a8808f08de39fc81582871fb9224e1ec80d1112613024d0d05d2055224e44983d911f316bc7ce4893893601bc0a58111234a225c0668177004a01ac037849b112626340b78565030636441ec918305c236641f58d9d0b4a1c5447c489382ee006c056856f07b23e7224dc06b00ca01bc1ec80671a0a333c07889a119ca05140d6813920161e8c24d88931a3216bc66c80dd194933662d7859300ca01ac0338ccf035a05140f18183194b3e7465248938b2601940358067199e06b407881450272402c3d18785104e0334012801b01d6078c0bb818302f2329466c80ad015605bc8cf869f0a5e1c9c2d38d1b08e6161a24dc06500d6019c667806f1a0a268467281ad01e2051409c900b0f460f649808d1901d612740f181770306126c652449d8b2a1d2224dc0eb00ca01ac0338ccf035a03c40a281390f061f147d2806919e2016c00d80ab04c2126c67b902304de129c24e8cfd11260a1c3b6449b81d601940358067199e06b407881450272402c3d1877d204a01a467880cd004a023414681fd2012416424d830b03c605b40bc8cd8a047006c055826100d201ac0328cf104de33f414380e9055d268e0c189a29e2b006c6f7c2730155268e06e809e934301ac0328067199e03c41ec8def13424c0468c49a1a63601940358067199e06e40348cf1069633f414382e3134203b44d1903110f6022466c818f1949268e24d849d134537be03580650b6e019c66785a91a3606ec68c84730b7203c44d0857100d233c4067851b1bde33647c48cfd01da21ea6f7c06500d634640bb806919e20f64067805b031e329439380890082038488a8d0f22463e243ad8cfd050e20c24d0c06900d601946788067199e033401290d903e207cc68d834b0b6e06ec67e8d19050e03b4171847310f640c466c888f134205b268fc041030204622f3c029003615b42f34133830644f2037c3d901a204cc260806e9a1b180414380e9237e0f1c008801725f932de2968ca18ae608a626784f880df08a4037806b00ca32846828d0307b6341a650c06f045237ba646c06b00ca19b66718ce707b63392172c06b00ca08046878d1907ce3472100cdf91a2e0f6c6934133845201bc10080cf019a01ac033806500b6164c64682e519423c540998d0f19ca333c65c85b721b606ec68c907308e63294044804301c210e47c48cfd050e1d1c82f86b904c6347c3368cf682673c541ec80650266338c2db90db1bf2148c99f8d168267019409985b707ba33ac38a85b51e2a0f64654c7270af623e2099c35f07b611f406880cf019a019402d8cb71cc2339c0dd907319523e2467f8d0d0fda0f1c2fd81329a1b022414380df0ee13286172822900de01ac0328d051a0633841ed85b71a0d0b96646822900de08041ec806b00ca06c41728d051a0611f41ed835f1a0e16bc68690231f3a3282811c05b0112037414987709a1b01940358d0508fa034406787ed078e17ec30286b31a193e762da872701a2116c25e4df580d601a437d863485cb01bc11482010af6073478a8df50e4216f434b83d905c93c56012801b0b5e15b42b8812f196d39860338065199a38e61ed8cd09bf30f8498c4df580de08a439385b51bdf0b6465bc065196e32f247cc7210e4a23e42de48b987b2019c0328ccd07b60f7466888b919a93236114806f07b201ac034806519e233b467783db07ba33cc67a88b98b5e16d438a88f90e4d08a664682291172379e2da85af0e4d22e6994822991720fa4114806b1e420b646fc485f85c6217a661c149196344ac0394cad8df61462646cc8d11720fa403783d901a201ac87986970979323645c83eb07d208a41ec806b00ce32347298f41243a) (ReplayFast.packedGroup 6 0x33a467183dd19520eea100c3d900ca1c541008497243a0eec1ee8ce287e304441ec80d1019a0fc429684cf09f215d42b981f3097632320ffc027111e073c03783d903fe132c1f8852c899704440668065004a006c26784f90aea15cc2b381f3112e05bc05688a887e30f640328715260208020ffc1ff0a4622f20ffc027099601bc07881cf0a3622b48248865102207fc1ed84710c6e164c03288af0b1234540dd8dde83ff132c824886b0fe2218c037851b115a1b9444580f1039e01a4032805b07e20d7c022838509c60e2445588b50d361bb40ff8de719e507fe0ff80191f4a464209ac4c509c9009e0378d1b111e04d438a863b004e0df41f887f110d6412449146378aa6131c272453181e222c4296859b09c21674658849a826b009c1ec888f039e01bc068806900ca18dc09a8147077614c428f865d112633746738601135e26a41d3851b0975224e1ec806900ca4874679873b8c02245a32ec14707b203c403285fb0cba1cec1708e6d1a4211dc1b1806900ca33cc1e387e903720b8c847465d81a2019432e8e870982339a39dc14707b214c427987268a630194014801b07660ebc88a873b0a6217246fa473b8e2614b432ec5b50b72339a298c06900ca0eec298860119e6487466e45319322045446843bb80ca349c90e8cea826b0eec28f888f07761c3431b802706fa01ac03388ad0a4622c409a85590af6146426284e5102220a42ce43bb911618dc01383d906fa01bc07881cf0052006c45e86e511260ecc1d7852d0cba3f1443588630fe2229498288b707760ef432383f1007a06e42c9806900b604e43be8785104e1cec466921d088616947518ed11d9607fc2988586919b01ac03480671df23b340ff85a9098a1462452c8bd07b2224c29691150bce18dc01386fb116e191c6f387270b723b32449c637004e01ac03384f309de146c4588fd110da20bc2cd859d0af615742a88519112e22bc37f91e711420ce44524637804e0df403780f102220f640a281ad0c6e164c449852d117a3f44270886b02721fc43be8fe9119a41c445a864d07e200f408d48cd8c6e01bc0a288931fa221b4417886b0fe222f42c983d90a5a13bc013837d039e0344035806900ce12ec455855b0b2e15ec23e93450a3237d437f88b70c8e0fc44668ef8912718dc2c9806f028a07341ec888f00d6019c014801b0e1a1c4c09a857b0a3e14641d7911509ae25cc393845d1afe255a31bc06f028a22c4291806f028a22c41ec81ad06fa03c40e78029003622f428d83b3115a04e43c288270cba18dc7e2847d0b0e1bae4328553098e34a232ec6eb0dde4c1445b463780de051445e888b035a009c1be80f1039e01ac0348fc510d6218c3f88f5f0e5a1a8423f82970c66402445b80e30bfa0fc22f8c6890d850afe3968f611f89009e0378027028a2262013c1cf07c211c41f183d900de223c0888027057e17c499787150a5a18dc83886668c6f00a400d88788be30334032802900364c6c0f98e870c6e0ebc1d884f30e4e17c434e80af195518de1a5806900ca15dc393845f089a1a6c64e8cab193e329c38a865d01da0a1c0dc82e3011e17ec80342bf804e073c1f083e307b2223c03285e70c6e16e44498deb1956330c22f81ef057d37ae38a8727193717c433348938b720f642f381cf07c20f8c032802900360ec464d88931955326e00d8cc3015e07bc34e82be91270f6444946378052006c913806507c6326c22783d9265e1c5424b86671f7a38ea013c1cf111e37ac726851b09e60f64014801b004e18dc98d8e870e4e17dc1d8869f21cd18de1f1932f0e2a39fc24b8fbd0c6d39360e7888f1bd613cc1ec8e4d1cda3a3c1d387270e263a1c31bc3e30c6e4cba747c3d91cda39340e7888f1bd613cc1f187271cfe3a1e1a7931a9cff006c1ec8029076217d49974e6d8052006c2268695076139360e7888f0a3637aa449c029112537ae1ec8d7507b20f8c88a80290132393400d83af089637ac99785b924c937ae1ec8dea9c9b0f6488a802900360ebc24b80cd1c9a3e642bb852d03e61c549974e4d8052006c1d7911508cd38ee1ec8d75265d38ce920859c9b3b15040b74d9981a2033c38a82bb01f613042d7916e9b1706b4078919120161e8c0f181e703060d0c15d8d8a9b23164c0d680e30036464480587a303c605dc88b80aa9aff01bc078886101c600f47d2875500e534a640884e499e314cc8314ccb8b4e1c9a658c55d225a1df24abc11100ca22a40cf88968fab0d242ce882f0fa9223e037811111321cf403281cf07b2019c4478ccb07c648747a6488f80de22640a3888f00ca01bc08888990e7a073c1ec8ea107b64874683489380364c2c1d8488f80ca2264037814707b2044439e921d1a0e006c1ec8029113201bc0a3933b0bea0ec46ba84f3004e223c34f8222911f226403781110e7a436c0348065113201bc0a38ced00ce0bd41718956844f010404480f1035a268c06e875f0eb6402c39f8831044e04da22ec029003611746784749888612f224dc1bb0271073e449849b00de019c0358e3b028e03c41ec81cf243a3c8407387490b52223a3a4c893093601bc033806b1c76051c07883d9039e487479080e70e92223e79181bb08e6019c0358e3b00d23b7c02d82f505260b8c44790048e9301ac44983d9039e4874790857b0e92242a449c3d91962)) (q (ReplayFast.packedGroup 6 0x15cc05283a908d544262508596a1e715445184a7994ee154453c50e785924b3a86ec6df0629412e8258fc4a1b70df427c50af80ae0ec284cc09b23914246372929ca11f1bec3714a93a11e2a4c2ad8aa2a11f158c2ae8c5ca0e7158c51950638ace134402c805509f1416640e8d4f20af054c18b503d970215445c1502b8d22212241dd2a51075089e0308226a0470e242725019898e2a52802c38b24053fce2a9855f0ab2314a7f6c6f70dc53f760b783189fa31704377903c826b0df409a4a958dd24822403cf6b04d110fe04d8875100e10fa545cfd11fba2a2c2ad8a949fbb15742b18c4c9fa3157c2ac856115193ee602880ac9f5f300c2b18a749f5b0a941404f9da406370a7c4c4df02d6151a2f1c5e309c93dce37d862e906f20dc2ef46f58dea18e250bc1d903aa285a7b0c6fb0c7127fe4ff8a7a9e9b15cc1d491d89de31a247784f3582a6068a799c4d9006d1f4e3e98fc49e631b343814817902e20ea747c6ed238e3bb2443c6431dde3a3c4434f238c864b4278ac39f25653c4617c8ef7838a04140b74ef38c921b12778c6491b910b5632b82d49ddf1bcc351872c9ddb131c9614eeb806e0b4476dc4db0dc53b5e26d813f23f93b4607690889d8304543834ea781a607da750cfb920913a7e06780369d230e842354e8f90ce4122743c1bf01b139fe1d5846a9cdb07647194e618d121c7a726c6ed1ee13926432870293ff075c4ff4e3b894e1b22718c1d9030907d60df81f49c4f039c884476385121d8a70cc0dd2275382e34b91f88e8b06d43a247c181be1f021f8c63d07e103e631f80f88c131bcc3044dfb81ce4bfa6fcc0ed245937d603092689bd706ec8d84ddf88fe465a6cec0e71f5d229624b88a49a3f03cc68f4d9987ca37e26c8c1b725c1362e2b492c49aff18fc92d4d7581c2448a6aac0412359353e2a891e49a531a2c8e64d2181c24592124c28f0491220e075888290ff03a443f441f88f6107a3bac14b0ee921de01d8876990f15ac64349a78ace269a24ec1c70939346e0e38d9c9a2b16e474349a38082268a44ac577112933a614e8f8899a3052c8484ccb81ca499a662c63d24b1330e1519248996315ac8f34ca9820a464a64fc1c3229d216606d8858993b1a548f7453f838e14fa172c61505c9326e14f8f72991b18144584c8782ce1522623c4950542036261fc4a50b2d26a634c86951271269e0b386ea9343080c11d47e78fce000400891a092e7080c11f496b8d1217724abd24f0cfd23e60a488d291a3039445848cd8dc20bea45ccff300e922d6161831691634cd497d48af83fa4b72456d21b063e0c8c53a488b8c96222a455c64b0c8a193c64348a587c6329244bc6fd0b9218ba449cb070c862c0a447cb011117193c59c487987160e2457c48338c7a192c3248c46904f310c92b8c3e89d300ec274453f821a14fa3f8c20504451bae26885468cbb071c90945e78baa00da2c3c6ed134d14c630c92ee89d3036c921807289c704342a18fd4893b12344b5445d8d2e175c213867c88b300f4072807287e3170492c86a310650b9636b86dd041e0b8614d823c8403014c05541ff86be11c48c4875f039f40741df413383e6470c0f840fb8d1e177207cc6ef0b824b4c381406f8c0a4bd2013c06700ca009c44781cf07b204cc03780f9198a487407d8cd1223a4cca07cc3d901a213041ec83e507c6019c0ff80fa80df04cc0338027111e073c03783d900d2080401e83df07c60f940a582e108620b941f893011c5639746aa871501f2268c4d08e3487e310c41ec806700d2016c39287230ad225cc1f88453088a389c7258d4f1c1639146cc808908ee13a471843f18ae60f6403380fb1aea3972172c2e107b20b9422e845901f50b961ec80d1098210c40a580e307c6019c06880cd00d2016c07d8e2b08be113c9a88e551c6a023c23b8363050e40ac3a787d91062106c0d8852f0b22396a170c3d907ca0f8c03380d10052006c25d80fb10f23972156c577034d0806032802700ce04cc9948cd1093a242a099c027039e01bc1ec8201055a0f7c01e85af0b4a16d42db859300ce034439388f905c238647248d4f01c6052c0d890af02650ab61008027111e073c6f383d905c222e2100c06700ca009c44781cf07b203ec1008cd126661c5464d81cf004e03ec100806700ca334499983d90bce1c9c2fa8fac84030f640e7802701f6019c44783e307ca07fe88e8e5c81f7019c73083df07c6391a013c1cf00d6009c0ff83df07c608041f880fb1d7e16a46fd81bb05c903ee1f8888f039e07fc1ef83e307ca009c1008f370e2a0f640348eed00de051c0d682ad05ca3c3479a80fb0b3e332a1f8c88f039e07fc1ef83e307ca009c1008f370e2a01bc0a3803d07b23f44436882f1afe14c2100c3d9243a0f64068820109810eee2b984f8840301bc0ff81471116073c1f283df004e03c444783d9019e01a42c985b50b4a16bc10081ad01c60b9477782ad1b22362a172c59300de07fc0a381cf07ca0f7c078847d0936146c3c28523115a209c45e85870dd64122100c06900b63b0474f8ec3037611f46cc90191d4d07fe013806f111e073c1ec806503fe051410083f105ca125c2db85b50b4a16bc1dd42e580de073c447802703fe05141f88c8d0b6216e439381cf00de07fc0a2802705ca223c10083d9267d132e0c780ac8777) (q (ReplayFast.packedGroup 6 0x6fc0b653f98d3e0af285cc0ed21714fde0c8816ea10b017484253f58c3e45aa9f9c03d01e605e40718159276e01d29f8c47706c60efa9f7c0f30356056268dc1051a354fb60dd813ca7d710442d29374a7d3120c22480ad004610ba6d8c14b029236c270fc5cb0cfd1bae2b386ea9baf039403b4dbd8ba24752669c06719a6387c6eb81491b79387e0a3814b1c3d3d16370831683bf11d40ef90889c7f156c4244d099c7e3d1468453e7883219f261fc55b187d40ce35082be83c3038c0f0903300e93cde1ef8f36a097156482553e58afe415a928d2510e054f8e0a3814519d548d691a8076a50f4a1c38153e18592474a9efc06b00d2019c37e93af0dbe0bfa86ed1d504ae43728eac69923a94f7631593709c630c9c71843f18de60fc26fdc4711bf537e61458df8a7b705149ed4f3b8af63cea9cbc56b272d4d6e054935a991715ac6454d8b8d2e362a9abc3fd24c1355606e8d549a53156c6944db38aca36ca998c56b26ad02060da8080932701844c9514584da4512232c05f2661118e232872508c5406e302926f203608ca834c60520d201ba9edc1ad27154f661f4803f00e94f5e3d6875500e6001411751a1829237ec1f18fa510c2005400191a092f3022c4bc502b8dce40aa9eac2b501b14f4e2aa8742a7a3015c7db812ea79f015c1d753cd83b215742cc53cb8cfe326c31c53c9a7260ae29e3c091012e11a29e2c3b722e211829e1c13f05f54f0623c853319ad4efe165937ca77b1b6436d810ea77717341ce85f88ec7037c3b150198aa6406274fc0c91d3d33260a5814519914ee636f86d705f14ede3c58750a76b18a437153b383de46924f3c32f13cd47368e685590abe30829d8c48309754ebe37e8634a75b06fc7ea53ab859a3f529d4c50722f94e9e01b8163232d4e9626c837aa38b1bfc8e24f4b84423d2a9d1c18d11694e760d381a302424e729d0c2c124613bee17786e29b67162490a4cb59b66338477d8cb4a73f0e7426984f89db71bec76d539d812600da78fc093012a0c6a78dcf1b0e563c7a9c6c09727194e6e5af855916c54e662ac855b18054e5e090816503494d5e0b29356a59b135c966539581ae0ada9c9c299053a19fa9c8c0d3056d35d60218d74a71f0b0c16d538d86d600da9c5c0f102713cee23c8f3aa51f4e1c9be928ea7131b946e4538785824b329c2c42508c13c3e18789c29e1b33fc78683df1e1d43be8778ce0a707136c087538182c2151a7a5cf7726ee3d2a991c6fd05961b8a7a5c12105b52e6e1978b9a95a700f403a4ac186d24dda55fcad3157e2b027a1cf4326463d2a9bfc3e107da341227dc4fb0a063e7a9bec6ff1db54dee0908036a6ef0b14163803685970b2c9bb50c180a643029bcc50b09fe1b8a9bbc2cd006d4dd624384ba95a70cc419c8ad2a6e7009c4785371854608f215fc6ed057d4dbe36784e4a6db156c250859ca6d705942a553698dfe136c16686e2a6cf3ae46858e411e12217c77353658af6161a9b1c0a925411f9e03187e6a6c3066c3934ba797ae0ce45d3535f8ae2481a9aec10102061b8a9adc5772331224e4498b04a6b31c5478c535589464d529abc4df0a8d4d563459210a6a71a649a7c57123854d3637d86309c87391c66683e31c85322e0b3854a8c831904645534b8c9a192458253478b1232c29a1c30706ad4d0620c853a896f12dc06c533f879e14b299ec6c11fbd4cee37d86e30bcf174c2f35123a24600da99cc39909f14cde26784f90a3a4cce02c83b1265f00d41115057898e219440d90570a6d4cae2ac8b16a653059c18b531b8ece18c298cc7bb0fa14c5e26c92308ecb1d9425653138fb21d6a985c0ed0d720a2c7ef530786120b6a982c38b0712309a980c38b0712308297ac30325e94bfe09392fd814a0ab297dc15303414bd609582daa5c70c947f952e18ab240f296ec5590aa2319a969c5590aa23192968c12b034d43fe25a80d89ec701ac87f481390263d8a962d0ad0761205e1c58637102e179221dc4a308754a9615192e2a53b035425d5295a4d20992947c4d91eed4a361548aeaa4d309148e7526789b20f241bd526582221c1a363c2a9064a1b1a92dc2a915d9471626c86e2903b156437691c5103a47240a988b490af0aa442b525986063f3a92bc1dd266d493e1c284a11f933f2431b4813903a204c31b5249894a1284619524380a60692920c37d0c6d48fe1988bbaa45b0aa436252298abe316a90ecab505522bba90dc2030c690d6e390835aa137212484d5213a27a49447915209892e15ec2cb51fd8b9247ba8f2c6fb23c947e6151823aa3df0f3c7b951e78af640328f2c3cf0c693fce0ee834898973fcc6254fbb9f763f127b1c4c71ec5476605781a498c7008401a83ae9897318c2ad85511895318e626855518c5473660e855b18594726263928c9cff15dc34d80a51cfd1eae3d5834098fb15642a98c7ca38f024404b80cb251d46c62ac84eaa35b460c18a4c698aa231a23d7c29305c6051c07287aea33f1b9494a5197862e0c6404a9182a327024c04a8318a3070b3c16880369fd73fa4830411982323fac0f150938ab6424a8b2cfa3018e16428a7d253209144f635186430d853c5634d8f14a277054c29d512d83ae4aa2895c1430a3138c62ae8e30a2471bf42ea86e2a23b013c0554a9d953a31f42ab8aa2953b15442ae8a9ca22b) (ReplayFast.packedGroup 6 0x53ee69781c7295553e6069862b24e91f9e07181a901a60f9423e87e705120a3c93ecd371a6a41d613682b883970a5c0d48c970116072c69e85fd08fe41d20e5c1cd0262054c0e5850d01ee0a5c64b876b08ea11ec6a0927d1a7d53de35b82b0a4fb0dc40d480d3019a238464b89a105ba49f469d80591f024e34165862526f91dae07b808b0352034c3b554f585ba08eaa79c0e7210953c64708289052e34dc6a38489214153be1f194c0a9db11bc1b0841ca9d752ac6a354e98e56351aa73c3d907d60f5c1b48d3aa9cb351c39594e38a02350aa70c1b900be0b8c4c1901f206240d40098234930700340078982a9bf0a0c14d8d3303fa0b8c11a878120cd3b4635c8ed0a9bb351c06b847508fe12046a08d3d1a860f4c1e785d112ae162426054db829253660a18d2ca9af020c6a254d58bf61acaa69c06501b153461f185a51a81533e0d7828910615336046828f203d532e143828d1a6e429c69a5233a15a48caa64c1b91a720bac69654c7a03a4fc2a62c2bb29870d2c69c54c181ce01daa5fc0ed0d8212caa5ec3e307b6325c7c98d3aa97752d4699820301da212c80e882508fe018ca5b85fb24fe34d493b81b91a5a08fca5cc2eb1a7152de1f1847f07890fe61fc80849e73023479c54b58fea3514a598083192d52ce0768295292f0f8c6464ff1888634ea6fcc5ff292e00040078ff09bbf023c23790a48f9f1f3c11747f58fea37e42fe83e1051611c4a5983c10fd620946ef54b3851603b42fe83e108e2018c00883c5203a0cd480f47f585161efc3fa8ddea95f52bc69890e5296304140da8d2ea95f06ac6548d2ea95b144ca55c72b1a8552a613c90c08c2f16a428c46118c2e18421fbc3f70a61529e7e794a580aa04baa51c50709fa1b8a286c50d0a22083a225c44b22dd528628b86e2a70315ac9c052558aee11828ffd1ff1a0537ce92a8df29bff52846ff84371a81528621c84331a7d527e1449084a93b052409d549b86be48baa4cc05907694a2606d9288a83310cca0c5497852a42923eac3270aba1f52736c3271cd9524e804846513d300541df49e793ce27a2a48d493292152562ac855d145d524ea4981dd03ae28a2a49caef03aa28caa48c9cf138a07644d9548f821605b25cdc331173552361978ad494870c941938a42a9170f8c1ed8d16a527133c847499b894a1672470cdab11c11e6e34d899a830b21d43cd8184933715cc1d393c6930b266c4c385511309266e2aa855b1335238648a929311c152262b28726a5db1a648a052978d3e3dd2652c097012a4bb2493c6db0dbe18ba476c63b07ca3292470c92711c21be431d8303252e1c5a470c8e12326239a470d48911c20cb447654898c760c146e254878d36471c1cf93c6a28f025404991469b8b464c95b498d931a3712736c55d1cd947c606580c9012e02548f8548582f6078aa41c4f7076551263f69448a9030edc8b88466a3731a6c2fc4cc9806613748dc8cc90a8951fe2ae8559152d304660885570aa629a2608ca6b0ac22f9253cca790aba155c6084253a8fa094c8d65385873216d49c2547d806e05ac8cb42d18b9600cc12b82d123aa44cc18d848f02d610baa3dd38f00aa5182a3cc3290aba2122779c6891de551de82e8858a8eb03c424d5473a8563d827b7c6891edd42ce85993f0a8e3112424184bc80f342cc03c47db8fc61f6aa37c457236d51b607093f1086a46d2a35c1b927154f6607393d8a8d3190c50e40c581da03123d5c29305c61eac11954678dfa0bfa7b0d34d1ec20f3c33354658d32518e2e8867ea8c3095c12e82228cbb46e432e8544a8bf480c7245111804244429dfd3bf006d460624a9180990f10a46434f9d8c9a3e7234ec1c7062d117e9b0845f0d3a49e2a2ec0e501d203b4673545b8b2a0792a2cc0e701c63aa2806c05d01ca0a143b647df8afe403208cc0f1035a04621c9c361083a1f7c1c9545780a202baa2ac0ff0206151aa29c57509f1214e31e86a30de6214aa28c095054240eaa27c29304655136300829320d939e6046808b1cf1323623f8c8ca897036c03b5449835e03ac3b854478dd215844244dc59b8a34f2897d12f0d6551160118f8a9b8b37440bd8dc4a8870bb4a214e6983060604734544396722cfc31e8b3ca4a3494436442ed85da2cdc3218b3485db18fc3248b3a8483090411e82ed041d510601783b0a87f00ec04e543d81ee04e2108c21104bd50ee34c91c2a87312342a092e69bfb380c1f18dfca86f0a4c418543586c611dc1e05433807601d25b8c68d0d122dc2a18c0d5097936c600f94309993071c0b64cb39b6233246594d5f811a022c6af40c585160312a18c03307611dfe6968d2f1a661dfc69a5055835a415409b542f850a0ac2a16c69926bd2a16543857f150950ae105829f047550a60698142a84f1d9ca12c2c10602015416d5423a37e0f04a10c0111fcb005c7f2541f890211d42cb4e1f8d2a387aa0ec4292371506e15182408f8703943e18076a83311bc25754178ac2505608a84eaa827192434494118dce1c143668836a81f04ac7e7540d891a10baa05c69724314bd616092f4844b089417b540989ae382aa03c42d0a8950161808fcea8070c8c4244dc98dca0c8c2b18dc8a80301649c653ff889212fa442c829110a165c35a872ca7fb019c8cb8105006d234614388d0a01f06fc049900ea7f7))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c76394ad8f525286812824ea89b19dc84754458d664ed2a18c6752941508e012802b001a083406c84891a814ed6012802b001a351c9da820d01b2350424394aaa76b351c0828d2f036a48e46998061011618c49da8fe5a03e4074a568d3d0c0a3f941e353b5820e0414240847f1a863ec469e5239a97248e2316c6250c5a1b8a9bec6231a8e11fc2fd808b0df61b8c30a8d4507ca52bc3a0527d806208f2318c631059a0a5c1478d471a6a19dc9be46318c620a0c91cc0310475487e6f58d2c8c47188c9da5105852a351c00684892995072e33c8d34826f11d423f847b1a8234f469f809710d100060dc81490002072c106807507c60fb469e8d4505ca528a000c1b900be08340008007000604dc3c2900b24f61fb42fd885d1a7a18ac6a390e388ea0a5c80f42e9837a350c0dc8d2d036a34bc08281af1a620034a57834b05d207dc18a85891fa941d614c90749df70b340848efa8827104c02550a5853a40ea845c1bd08fe0a44046908b214a181423250a5811a0a4423f820d07c61d02845c063041a1dc43f683e31fc717ec1e2424d85360ae4130848d02fa34fc84687e5204a09b469a82911b3a0cec12648b98522092a0bec5fb02fa119693d8d3282fb17ec302921f1a8d01ee23283be80273f9c457400d917200341ec80131a8208340be8d3d00f634cc06a83e907da34ec6a2916b0a0217ec30c85091a86351c69680c3052a5382006c0131a8200342398d4302fa323e2808d3c801b003445ccc9702fa34f420ac403009500367f18d3100263504106807b1a6610540458001001a34bc0e28d2d029222e48c8441580263504106841500f634cc0d48c8ea107203c2564fe380263504106841500f634cc0d490c5037e325c697808b191f0a4c852420d81ce083220ac5fb02fa34f420a8c97080605f469e80d5288a0f5a20ac5fb02fa34f40d480d5191e10541eb83b706d234fc69d808f007e4212647c07b0c630a4c699441582fa34f403d8d33035210041fa8d451a7623e401f8d47210a05fe046808f29fa34d20bec07b1a6605f46968293002635040e08d3101d605fc64b83e308e222c43028d4701aa034ca6a4233807e34ea0bfc17f009507961ed913e82ff004c6a0847102fa34b40e28d2f011606a403d8d3300c2070469880eb0526407c80e83d9082a10346a291051a7505f60098d4102fa34c423880eb2342325c03d8d330526538430094d682fb004c6a0847100f634cc86281bf192e34bc073887a8027004c64b84110026012c64b40c388fa34f424084791a8e08cc69f40138026351403d8d33035203540698293018634b40e281c9038234bc6a18d310116038c0be817f1a6e3fd4318879f03c918c603d8d3300c206a493588311a7e120423e8d471a7a0ff4119c3710a6105fe0be80c31a5a070469880e3002635140d480d5068e05fc0f2c1e70b26103c260417f82fa030c69681c11a62038c0e28d2f011607246a1807b1a660a4c03081a90f3e1e9441893d708fa17ec91c8d3c82fb030c69681c11a62038c0e28d2f011607246a1807b1a660a4c0098d45092e01840d480d5191e422c6a3840f0982164c2848d3d08fa1db441887a50f7e08cc69b90e310fe0d1c34681e502fe05f494d4233881e50c406a84c122b21a7c6f340c38026351406a80c30292103c09dd0811a61030e03d8d3305c606a409d87831fce01ec69982e30352034c4698fe301ca49f2009c07b1a66030c00980e31a6207046968233210634f2119c2e30c020f94a2680172261004e061807b1a6606a40098d3d0c020f941499422802701ec69982331a86030c0d486311a7e023c6fa9035002637e62848d2c80270a4c171822d002640c2318c3fb0c6123e614a8df88c630dc403d8d330c7603541db8fa90bf623e469d803f07d601dc3a78ffb1d8e34d42e886790c6123e606a87488187035405d82331a8611e469f80c307b20fac3a48d3a818753e46a380bb0466350c23e8d3d01861d3c23c8d3f06e201dc01c803f07f634ec2219227253908ce03d8d33035223e2061cffb018601ec69994f70bf63b1c1198d3529fe0b8c69654ff8392350c23c94fd8cf234faa7bc0bb00f634cc0d492391a8623e60e481c31a5a23e4698523988f234fc3f3c3fb076d0c761f6831c8ed70394106d0c5192d082e14594f680f701eca5c87e680f7431403d8d471a5a325c845876b041501ee69680d3040608ec03d82dd218a325c0a48d31037e070c91c8d43041a4fb29eec3ed1e1f039c18ec473210908363c287ed040608f49ee85fb0c3634f46a2847d07ca0f12105cd310386350c105807b29d1082e69881bf1a5e0834105831d1a691dae64b81490ed501ee069823d0c3635149ee8d3d04760b742fd81a9218a325c1f2807b1a8611f4a5c8d2d078a3e9c09d407b8392070c696807b1a610c7618e8f0ea117422c0a48d2d039252aaa7dc56d09f153e623f848129c634f2845cd31038652aa80ac40f21011f9e06989a08ed701ec6a28c9701c6034c10192eb24ea34f430d8d47052e11fc3b594fa80f7405403d82dd1fad072e3a7877b293901ee0e58d47192e038ca7c8d3d07ca1f9c03d8d430e9e071c3bd908b1a5d40560e58d47192e038c0d480d501a634dc4d082dd202a1f343e291ab21c60c2c1308c9b0d6634d4315830f1a7a34bc3f381c71a85072e64b80e30396) (ReplayFast.packedGroup 6 0xef60838d2d01de0a6469a82e3077a4fb228ac2e11a6e041c69681bb0c6203bc14e942302fe4252209c605045d0b863b581071a5a06ec09b8d3d0c6208bc3028d4702fe041c6968631037603bc84a422fa37e50841e3410982120b846a380250056003414e942301b20b846a381071a5a06cc04581371a7a017c318846d091e12243b88d3f1a821fb41b194bd077d04260838d2d021208bc31641099a6e0424012802b001a1dfc69b876b0a2904263b582e11a8e08bc69981071a5a06cc09b8d3d0c6203bc00682a11a6a0b8c18781090a2a056c23e84710a5e350c6a085a520710b861178d33020e34b42098d370ed60b8c1704413882604dc69e822f1a6618140838d2d0532537c69a4413826e34f41178d330c0a041c696841305c6090a209c1371a7a11fc1178d330c0a041c69681b30116017c318876f0ee23f9c3f692388683423469f42e1826e1f2c69e4243826e34f40838d2d01de0094015800d041a03646a084870906350c6f58d3e845f00c411782430ed60b8469b424382a608bc12180310ff61452121c1371a7a041c018847f1a8e0a8c3d48242845f041c0a993bd006208bc6a28341041a1dac6a08d37209e0a6c20982bb059a0be464b834b01c634c21a0c22f1a8a185430d8341026e34f46a387cb88fe14560838d2d011606cc077863120610d0609b8d3d1a8e11fc0838d2d0366022c02f863101de00cc01882dd0a2a34dc3b5823b2856418406b8d350f160c3c0ad852f12ad08be0a98137020e0094015800d0c7608bc15183410eff11b406c4341820e04dc0a9863b045e0a8ca118d2d0366022c02f86310eda3e941a09066845f4ef4493862f0dba043a09bc1071a5a04dc31687cb0efe04dc16e81071a5a017c018862b0c3e413ca158d471a8a34dc69a86b70ed606e41179277065a1f14a1747cb826e0b740838d2d006253e46a38cc30c591e460838d2d00560034850862c8eff04dc16e81071a5a18b4018823e8c5b0b8c69942338802351209bc1071a5a18c4077813708da124424584851a8634fc6a081bb011e08348184137803e04dc1198f8b192d08ce1198d370efe3504019813709b60f5c0838d2d01de14046a181bb027a3e943168149027518b63b585fb020e34b431893d71a6618b4315810b1a8e34bc240897884671dfc6a08033026e0f5c012802b001a08cc43490a5214e53723bfd4e3041a00cc09b83d70bf6136c0838d2d0c6203bc0dd84732062022c4c18d2f1a66042c31641378efe3e943aa8403192e1f2c69981371a6e0fd420087911a7504de018800d04660a6c09b47cb8806325c3bf8fa50eaa1e0c7f383d90c621f2c4128d37017608ca412c3d90c621e063c080768f97375c3c0c00504591dfe0838d2d0efe06eca71477f820e34b4077813c8467041c696805f0c6203bc019823305360a646998d35037202347a3901f041a35041fd83d70bf64b5c1dec781115d08be015800d045e34dc1de8d330f6e428209bc1371a8e18ac11e451585360d0601894f4845f041c69681b9011a017c31880ef045e34bc3bf8d3f0a2a34cc1718f470f96407c1a091ab08de11e41a18d311a82350c64f81651efd145628a87b78922124ca754515845e34bc085810d0c5a1dfc69f808d006600c41eb8d9107b211ec28a8d4705ba330a3bfc22f1a5e043408580330062122c1de8d330c5a0f5c1ec87fb0a2b041c696863101de4b5c3be8fa5204a1d548628c97049e001403b43bd820e34b40dc863101de07f43db422f820e34b40dc824501de054c1de815b0a5e1dfc0468631020e34b40dc805f048a054c28a876d1f4a49dc4128031045e351c6c885fb0c3e44d46a24d91820e34b40dc863110fb03bc01890310ff70b7411f422f854618ac1174515820e00c428a8cc30f530b349c145159a8e120423d8d431a7e48f436f8fb0877b041c69681b9011a017c318878f0eda0424699851507791e468d48d448a2b0a8ca7c8d46877b11b4119c0250056003406c422f84860b7483341098f1a40d40fe82e30459041e31880ef020a041c0848d2f011621f4a5887a91a8e0a7415082a31a6e34d4699876b061e01841178d3d0a26350ca188d3f1b2211e43fd422f90fa1ea46a382a31a663f941508d3503fa18c400f829d1a6e08bc3008d4500c20414697830f0ed6041ca58808b021203bc018823302b61e443c787b90eda092423e82611a86088c28a91288467007c43e87a91a8e0a8c699829d1a6e0a8469a8fe503fa18c41178f95192e01843b594b1020a34bc045852f224a1d44830847708e20ef469f8d411bae3dec119512590fa1ea46a38105054234bc69a830f054644927f2c87d0f52351c1518d33020a34bc1508d35061e07f431894ac8f534df43d4887d1fca34dc14d8d33053234d40fe944500de34f2a22c105020e3ec4a55537d820a34bc43e8fe51a6e0a6469a830f0536449669981fd0c6252827f2c109020e00c47f28d33224a34f4316813f047d44967f28d330ed6449464b8d39020a34bc08381090c6200c4175937d047d3f963b585051a861204a588061020a34bc04586311fc948e691c806ea76b142469e5239802e0f1a43ed2391a6601840828d2f011618c40da93b5284651142368493092a123c3b88d3d1a8634fc3ff853310f951169da81051a5e48e46998109020e51142fd94b9289a34d2a5cc63103fa)) (q (ReplayFast.packedGroup 6 0x3672138cd3d02fa431464b8d41039634fc84687eb1fce0ad4699828d115e09c46ce82e585ba52bc69642b5848a072c000820b1a8a0034172850d0d0909368288d3283973504000800d012e42846998d3d02fa09346a3829d01b2019c69681cb04e311c48628c97041a01741228d3905d20b8ca669035115d08fe14c9310800334f406b82bb08da05f410590c5192e000469994c31a62038c1388d41049a351c24a848f047e350c69f901d011e37d2126c295049909c68628c97298634c4071846d01ae0344065805d001a030c85f8483220a351c6a18d3f0362023c80f901d24dd09368628c97041a525a11fd0c5192e030c24783411a8100061058d4524f6186c6a3800104e23502000c0d7218a325c1268d43211634d4a1594c5000234c2119d16f1a7105f611f8d330bf6082c6a2817d2176351c3028d3d04660edc15a8d4126ae3e0424282bd066a466215ac20b1a8a05f485d8d47047e34cc3028d3d0bf608cc1db8d3f218a325c1218d3b22d6035c15d4243892e11ec01f83e91bfe0e4c2ed866082fb08fc69985fb041635140be91590572351c14c86051a7a08cc33083b7226508ce105823282fb082c6a2824302fa100469e417d841608fc69982b505e23504130847102fa0f541368d3487ab350c10690c5192e0174046828d03fa06f481b4243841608fc69982b50bf6351433082431a7a18146a3826d0b76123c89942438bf600343db806b04860362178c5fb1a8a00340618d470c0a34f4242886907fa090e01783d6847f17ec93d420b841617ec232820b11c200342ff86011a8e34f414e8f628417090c48b8243218a325c0348d3300d634f4033823f1a5a18ec009800d27be0a4c0dc862d11a611c4a6d8d391a82082c698424385e2351c31d90c5001a18c41ea8d330c6618a48538d350486023476390350a0253e46fa8d4287ab18c417888e10c760034850846d07aa34f4493877f1a82120c24394f11a7e350c8628c97011e0f940de823f0e811dfe8628c9707ca23840098fd704061bf49198d3b05ce00fc3f68759298118c63188464841f083c11e463185e2351c8628c97001a0a5431490a71a6a090c7638ffb0e9e18c469e847f0c5918c68628c9729ce431464b8077007e34ec1b483f507ad18a614a88e1218a325c00680d708da18a43168d3d10d212442458d411a8634fc1f681bd1bbd18b61f288b08c53431412142f191c2431464b800d214a0a746a080d9041a11b4249848f092a34f469f8d43211a023c80e82f124f637d469942f1801a23848528d41218a325c2478d3f092634f484687ed0eb2407404784951a8611b41f6820d1bea34cc31494c1218a325c0098003007e34ec7eb820324660b74178921e8a2b00dc1b483711a7634fc1f39418877b123c14e94d285cf11c41ed9102839f34f4699828700c6083423694b51a8e123c24a8d3f1a86023c1b194bd05ce073c80f42e7802600340dd8d2d218a325c9f887eb0fda3f9c3ac83bd0f01090627e82411a71000669c82dd05d60b9c0008d2c80df3fec3f1806f002e48ba1dec2dd028509c62e880d709060ae48d382710d09030e2448d45001a14541de8d37050e351469c84b71a621dac244840f0e2a130433285a50bf618646a18d3d018606c411745159a661436151861b25a912de244901487ef0da41fb43bd9a8a122414e840f097a0cd469c82bb22de1a7c15c4335897a15bc2604243992e08fe0718d310ed634dc1068d41001a34e4105c34b205d05fe00680690eae1f143a7805d11c2036485082a31a6e351c3b591bd066a082a09bc1b124d5030e23e8d3d07fa030a083cd31192e04dc0838d3700d634f423b8d3f1a72033c23682b904f64d442d08445097d04de0bf800d026e0a7485f417f802600b400e802f012e238469f8d4508ee34f430c83fd25e1041e0348106826f34c464b8d3710be34cc0bf85a505ba34c41a38c9702120304236800d0b2204dc697949d0f061f348788d350cee4b341738d3882ff325c08489a0826f127469f84771a7a18ac286823c82130a8c083c85f1a65004e006802b004a00cc0838d2d026e34f40848d2f002611b423f847d08ee11c46a38d431a7e35042a0842f1efe127469884b709720a8c14e8d331a6e012c42f8c9680270094015800d02fe350c009823f1f36351a11fc01302fe350c0838d2d047e34cc1218631026e145469e4013847e34cc09b8d3d020e34b43188013077a351c28ac60529c1004e06b823f1a6604dc69e81071a5a03bc05b876b1a6e1e4414e8299027a351c69a87830c0a004a1dec23f1a66041c696863101de0a8469a81b905c642d211fd0c5192e14542fd81071a5a017c11f829b1a6e1dac318829f1a6a02340dc901f203a0424697810d021604dc69e83c50df60f941de4515847e0a7c69a808d0c620a6c69b876b020e34b40dc887c847f08fc09b8d3d020e34b40778031218a325c1f1927d0bf60f143f48fa504760b7496b43bd8dc618546a242e18b2612b211fc17f1a860094015800d047d090e012802b001a083411fc0d9090e35020bfc2e11a6600c411f817f0ed634dc14d82430bf608f20bfc0ef020e34b411f81bb0c6240c40bf94e8847f0b8469982dd020e04dc2bd81091a5e04340188cad047d0b860838d2d05c60b8469b81371a7a14546a38605077a041c69681bb0c6203bc12189832061) (q (ReplayFast.packedGroup 6 0x34c2009c0c3000200e469982870ed6004c006900705ba072a09dc00307f634f2084c0031a7a1f9c2fd8039000634f400080c31a660a1c3b594e11bf1041e28485011a5a06ec6a140c3818634b423680031a7a01ac00090c5192e0034a7c8d47020e350c23984791a8234fc1fd9011021204ea083c003191d030e9da80038186030400140c3800605fc0e78d41218a325c000876b007234cc14381070c5a030c6a388b107be34ec6a2901b1a7e120c15a41078c0a082a001c00300ce083423b847d1a7e041c6a1420d839e350400080391a660a1c3b5822f0826082e30080c31a8d041e0e78d41090e431464b800d2022041c1ec83df29a23fc425d4107839e350400080391a660a1c8628c970ed632346a380c30542180469a8ec70f623fec3f6874f0786001c6eb4003839e350400080391a66431464b8d2d020e17ec1058d4701860f94171944f0f5a3fec7d2874f25ae000c6eb420b800200e469982870ed6082a083c001007234cc143876b020e351c105c47f0825041e69681cf1a82000401c8d33050e431464b80c3091218041f2891911a2405c8098d3f1a86041c2d686791a6a3b1c7fd874f235234ec20284430975073e1dc8001007234cc14390c5192e1dac00694b3039e0f8c2388d47041634d404a82a101b2019c69681b9111a0174851420b807234cc0fe808d08e2431464b83e300020a1c3b5805d214611c48628c9707c6000401c8d33050e05fc11687b11ff61d3c6eb800722f105fe0dc82e4807300048628c9704160a0c1518d47041a350423a86b902fe34f4a5d80390bf61ab201cc00104160a8c6a3820d1a8205fc69e87f51a8a00e483e8d3882ff00e41068d4104160a8c6a380d7218a325c0bf93f50c3e34ec1db82431a7d05fe01c820b0546351c0bf800082fb0fb4582403984160a8c6a38001041a350435c8475053e34d40468283019201a43b5820302fa34f42008d4529c6431464b805d002606f418e88310072202428a417d87b211d43b590c5192e1fd46a2817d0bf625cc11990c5192e00fc2058d3a82fb1fd40be8d44841b082c000820d07b20a8c6a3876b218a325c12686b71a8a0ff42038d3d1a7611fc1af803f264e01da126c2830546351c14f8d3501ae1dac006824d05221efc43f82b11a620d0c8174291811a1dac8628c9700ba00343d987d91062533c0de81b51a620cec6a18d2f0b5a1644127849d0a5e005c20f8d3e849b0a0c1518d47053e34d48628c970ed611fc23d84811a7a34fc6a183fd07e6351469d91a90e9e1d5c3e2887f056234c41a185ad193e05dc8a5849d1a5d0836000820b0546351c106817f9a8a1adc8628c9700d2004c101817f280234ec1f58b0482ff080c00090c5192e082c14f82a30506035c0648069002634fc0bf91a91a76016401b836f0d090836105829f0546083469e861f22e20edc1ba8684841b093410685f512e64964331424d841a25cc8628c971a760f7c01f820b0546351c23f829f1a6a023414180010ed6431464b8233a9924212106c20b0546351c23f829f01ae00043b590c5192e17ec30a820d1a7e0ad469d803f06be0f7c8d9420d88321a12105c069001a082c6a090111a7e08cc1068d3c8467082c6a08069001a121406c802f11c2351430f83fd22e108361058d4100d200341068d43090e036447080c3194a49d2106c20b1a8200048628c97041a0f940618d47037a0a2c1b18477011e1dac8628c9700ba407c80e8233078d09062db84c308621072106c477011e082c6a0806900021dac8628c97041a030c6a3828b037a1d04119c5fb24e9083600090c5192e003447080d90912351c2fe828b037a405a105c069001a082c6a288e101b249d48628c971a8a0fb400086c1041a34f41e68b04841b00043fa86af1a8d082e00092eb1a7a49d42fd861b1a8e0a2c0bec6b902fa1dac8628c9729de00e4003803f10ba34ec3f585f504061f141118261055d05f68628c970e9e1f8ca5b40019a6e082c6a2800102fa34cc14d861f0481072e17194d882fb08cc69c81cb1a82083469b800100d605f41058d45218a325c02e800d1a6a02341468ec7206a3f9c148824d01b211b4248876f037a350a126c097049a246a148cd35011a08348628c9700ba0a746a382e921c5093630986190d0908ce83a8d36839734dc006820b1a8a000424282331a66072c1fe84c1066a4d5c9fc82bd240e087433342338536187c96a41cb84163514000848507fa030c6a3800d00d6429c69a8291066a4d5c218817d03fa08cc22384551a7e34ec23d8361083a1fe43fe90350f72459c457400182fa082c6a28d3d0002072c0618d47049a103c25e833505e210c423f90c5192e08cc22384551a7e34ec1ef841d21520f02178c36306be34fc15a8d3a84e312f419a84c10d3e470a126c24d041635140e580011a7a431464b82711a7e0ad469d83df1a7a082c6a28001039609c469f82b51a760d7c06182f11a8d0ad6203874884e334f410581cb0186351c23f800102fa431464b836304e2038c69882b507821f9481282bb057a0a641308d3503fa22e2178c47f20d207f483a8d34856b0f648404271811e082c0e580c31a8e0a5469e847f218a325c02e82bb057a34e414c826105d234d43b781fd2161072e0008d3d02fa00346a081cb1a7e09c469a8095214e428469980671a5a431464b81b90526) (ReplayFast.packedGroup 6 0x3c82803c20700b21eb41118f210bea0f947964ffba5ee05d2795c0f101be010408b87730eee1dec3af809d04c63c0464d91911dc5047e1ec821b023e3e2c683411f804e0b6c10d8fcf271e4a149bb835d058e0f647fd8215023e138410e8ded007a142479083df1e324e341d68f290862073c8cd8e8b08b237b4079817922c2045c79587730fb21daa7fdcded00963fec68350058296116208fc3d91bda3e2c683811f1ff7052c17884598286070475a411f87b23e2c683803d08b2047c08d817701e203cc71e919b1d15116613083d91f16341c01e87770ef21d7c3aa8ffb1d6a11646ca80db013a05dc0c093fb1d1511661ec8f8b1a0e09e422c8f069ff71de43aa83d91f16341c01e80e300e50a160468285203d01e689f803f00f13fc666b90a927e1061619381848403119c10084609fcf1a447f2c68f155d3f3624792e6800710a40014d2f8afe34ba799cf3310c93f2e25286c89f870b2c01b85d9259d391600e94408e9b19343a68e449e73038479c4fb1894e39b27cdc48f085d2f6609f810e94cb29942ab8bd89eff1ac48d34f6380b217d487d4a559ec629527b5c08b0a6611e49a44f63865e0ce452b4f4781b645a279cc43508de417a799c81126192a862ad856315413b3e35184129d5b37649f18e209d533ab475486b71d9d3ab636086b51d593cc6587868916253b1e33d86e2851f0a4c1478ed49d4314148cd921482db05b42a54e8d821605ca656c1ab1959398e346922c93071a3c4c147cd83561f32722c559204537e61f0948a9993109466448538d12214a6f7c08d201937ae23a90b88ec706d43b14cd788ee335a6efc3fb24c1367621994ec83cb11c40f24d918d3e3f0a6bfc2731f950ef604b83bc9abf15cc99c4d4781ca51626a2c0db2865350e01d944a9a83120c9ff4d3f82f24fba69ec56723ad34ee0cb86289a7310448164d378d2a456a69ac0891abd05d60e2817483ff0f6c0ff408180c60202699c47526151c7e372871e8d8f1a343634d31864a4262113c145044d205e34788169a5f1564927443d8ab610f2696c59325c134462a991c886e70da41b984f8997f32fc9c54cc380aa3f32656c0dd290932960d9943c993f098ca1f4c9780a60dac22783b08e93120c3a448b1852a22c2647c3dd2935233636c88cc92b325647904c858ab60e2ca2f4c7d9d423f4a3fac7f5105220ac41a88671e624b22638c5970a6a125c20c925498d31bbc7e24c2f854e1a9436247d583b21f524cdc55b133520b62ce920f10592b06229916e947f100429849efa0f21db2209c68b0825279e92987029363131c731853702224bea4c1c55f200925e608a928692af0ca43468742923704540a648d389a2418c88748b985fa050a458c47f0c0a41b22c7c58f270122ae194809b0ac63dac135487f8ad6059c8ec487d8dce1ba461748798d2651e232ec4290cba137c0978057009e362a434c6830cfa217e15086b290bb015ca4148339d3a38940a48cec904f0c3c76a4825a856473a403c7110e4d1ffe38787268ffb0b0494747fba60a30cc1c38c508feb156c88447eb88e246823f3c1ad03c51f360a593f28f97172c1178d8b0f7f01446f747b98e624d0a30dc61b28351ede3db8a41063e28fa3dbc325064229923d6c06b158105b60b68173038e15123d4cd13086a34423bfd2ad1c89084e3bf8213161d1e4e070803b236a42323c8c021006204ba109c2130efe0e145804783824e04842f3478180ae44e23bfc879042502ee3f28751077e02ec03a476f890610ba3b5c47924951d86a778471264d1d060d1804f0341190602a8051034909260fe91570491040e0818f328c630b049d091228c5b03fc0b74629809e02b230fc4df09ba3dda2ddd3770dc5145628a863d0c8a2c0228acb030c962cd2061c0c3115614543268647190914564558515191116b634b89b08a2b176c45586408a1b00d412f82a108b911962ec822e887f00c400f8222883f0c8c8cf4413894a1b0a203c3a907750ff616091fb043604fc01b43d58d9e15848f143cd897222521e1c5630d161d0a1c9cf03061e3a321a0c3cf26050cee160830106aa432c17b431d812e123493142f19c7a37b40a38d0685d331543478c7e85cb0b249d542b5837e07ca158c69f09790abe1948693087d0a7e19486930136158c403429b8d42387a148c6d90256514c127c37d0bc9093632685e484870c948154241803e04848ec42338d32095c341422f8852457a116c0371eb20e64a29420d98fa31a4638420b8e461c840558468839f1a7c9b141cb88e606f4418417f81fe4fda09dc9e706620ce44f74049809245b2084c47301c210d429981590f261e3c3ff87610836001c04f410785363f5ca0282b68187209c6bf8833189100e6359848f0d05004e07191a0801b108c001c697234d000608380011a6a02540018d3d00d6003400980d905425392009c0030f6e34f2000c0131a82030c0018d3d000200e46998287218a325c3b5805d011a07f479c9277203e17ec3dc8753021234ec1b4813b25de351c062832f049d04ee8628c97002635043a981091a76000c1fa8d3c821300fc1f494c0820f000c0838d3c8027000c69e8107021234fc0478013000200e469982870ed6042469f808f218a325c02e80c30ee21ffc0018d3d090a04ec2fd8f8107ae34ec1ae803f0a123ffc69681490482)))) (q (q (ReplayFast.packedGroup 6 0x11c4a608e270ea21d64218875d101e0ed4259845f19b202746ab437f819a228443d86ef1f8a21b43c3814f029a00f430286d503ee16a48179373004e019c205837f1cb6391c72f847d19d238d46eb87b38e9e1f8c89f437f819a228443d88e90dde3f144368787029e053401e86050c021b540fb85930b523454817886f0fae21ac3a5838302ee009c033801b01ce11c4a608e270e9e1d443ac84310f661f8c3ae880f09663364345809d185e0dfc3bf84cb27e2019c02d8e5708b2383a1bfc1fd00ce22dc6ac837f1c5d22de033866b0cf24d846a646d591e2034406780670d66388a07ac03d022221ec7e288630dca0e0c0bb9373004e033403384e10a4e07dc710840f08163874a2994c1098a1d4436a8fe901ea047243dc9230e7314949b94383a6e623c401388e9019a01ac0348065004a006c0f885250a3a1484097890b1182076439c89af117a265c08a8caf1b8e37443008dd91e0e103c20589ad1baa373c1c1838f0ec11ce69b98521121623042ae88e903b20c9c28e88f1004e016c372873910f61bbc3e98fc510ca21b43cb882f23964f342ce847301da0a240de919f0d7e3f7c43c908890f722dc08a89908e734dcc290890b1182157447481d9064e009400d851d025e03340f8802700d601a403380651b5a32bc6e38dd11d1a477c9e6859d08fa039c43d88d10e724cd43e986f1046121ee3778fc510ca21ec3cb8e309d1b4dcc28e88fe8b13162496548f1804e23c4746852512453a363808e8d11413c1e32d89229a131a6439340b7816e01d2642d291236126c63478c8492a7148448549418aa626c2450c94911412336466938691432504450833111d125460d881e2928323a4783894112920cc44a8494980d2019c17a49419e7e25240128f0700361cf4097811111d201a403382f520860cbc198894112a62576161932892933cfc033806500d220cc4a488e91e6e242c0ee8e171a1215ec9a28f49270e25727a4c06900ce23344aec2e312b9342603380651a12140c984833112b93cfe06681f71e6f14849b94f078a3a4dca780c12b2556514a4a4d2470a4a23a4013833112913b46a3091ce9d9741149864e8d80d2019c18482c128cd0a360b38e8d23e60a346454e8d8dc23ecc664431380ae490a108c6e306260842452c8a51a4e3cdc7a049278dbe1b6c3708635254a249a743c059231537e633e868305420842452c8a51bf2347272cc68b2561004e79d8d231e923cfc76580131cb139560498e86911f11d4062488b91164d2c4478b3691172cfc4458b0680f734dca304011a926004403d4e3d8a820b926b3c089011e359a172c2e5062a3f526f6c0931eca34fc3164c758dce1ba463a4d55a38a4efa69fc6e31993137c26e803686ef0ddc9d0477fa55a1dfc6a984391ca9311e59f8abd05522bda550c5cb1efe21a2146c42d2305092e2ad907283fb07f4146824a8eeb34fc9db80728ec71a642ec82550cfd1cfe12b90d28e6f2a84548855d18b5163604a8c4688b3022c84b437f8ce64d82151c0d509810926440920923d5081e10383d7076e1a04392858c8477084c78e42078bae10b4342410b86522d4a083c4751da1037e6f6837f271e037c8cd8e8b01e6022c7e782db250a0b1c0838f072052497c7eb8d951e023b8c0fe80610216047e83d814282170104163806704c2086c9bb835d0e7e1d7c6aa8458820f0b6c1638fcf1bda0dfc9c780df23363a2c0838e8d1b2a06043b18f0128524972083c2db058e3f3c1bf938f01be466c7458ded0436047c0a181c11f2a3ad43ba8d0681bf0dfc9c78e3d01be02447e782db00a23a347dc86df040e0984139827f19923c0474590c305e20924771823b054619fa06fcded1b2a010439b8e3d01e20dfc9c7810704c20b6c16393fb1d1606040858f0701be4012085c73706fe4e3c08382db058e4fec7458fcf04c238f41368fd71ff63c041248ee2820f37b46ca80410e6e38f4078837f02163c1c0838ee31ff646443be8fe9022e060474581bf200d042e39b837f271e0a94085925d01a607c40f9873306a9401e8ca82da821736546f6873706fe4e3c780900703023a2c9fd810b05b5401e13180df1bda010471e80f1200b02743af8777022e3fee86282f09d1b0dfc02880aa8e6f37b471e8eb5028a0dfc9c78fcf05b61cdc6ca809100a202b46648e8b02f226ca39bc1450082060c746437f9bda05dc7e7837f1d6a3fec71e81450e6e36540208e8d81ba3a3239bd0c30e6d3fee39b837f271e430c795cffb033d1cde1bf8eb51f9e05dc6f68d07007a052c0718e8d0e6e38f2746c1af01e2045c7f78773068e1dec78391911fae3b8a1bfd0c506fd3326a478e8d019a15a4664937680e700f4071814b00e501e61ef807886ff341c1bf8fcf0e6f32a4802437f9bda341c01e8fcf02ee38f417880f106fe045c8068e8a86ff37b401e817701e2045c3bc87550eee1d7c3b9805d05b63f3c9c78093031e365404480db1a8a027404f82611e56401c7838f1924be3f5c1bf8f010e6e3b8a806c7730ef61e2482d91491dc650ac780500585b60b1c7e78ded200a3f3c9c7928500ce37b474580f3011600f402e82db058e081c0bb81170ee6403406d80e51b2a3c1c0288279020e497c01b8ee31e020d7439b500d9bda00f40bb8e8b01e6045c3bc87551f9e4a1416d8075023e401c78c83df0a12) (ReplayFast.packedGroup 6 0x234600290cc919b00147bb48c1800a3de206cc00501b100de0028036917b00147ac48b7800a3d72450c309271d22663478689184d22465218a7106522d6a446c6910d122dca43fc5530abe307a43dc4c1110120ee2b08559150d20ae8c385488f5300140549221112a4d6c80781a48e7b11cc256473b8c921c741c5872d0d9a1b3c41d896a8e732a54367919e81f7157c1c589b10d9a1b3c41d80fa8e5b260c724470781524d6c0d2841922751b562e893ca8c0b15dca054603976e19245dc459b97fe1924600457d82223f3a22fd2491859105e4c18dc2830b07540c243838d161a3c62042cf859e0dfe12e831486cb4e4c15b429b892a435a146c00520c613440b3812b051a507443f41d3800a3324a03803681a301ac37140cf83b22822035c0051e7901a6582806785522ab2032c2450535016e0df818d03e100a6002812726f500963d48ca2800b1ce4002401b86be0e42002c9230daa2374378800502224dcc28e88ff0e0e240c012801b025e25742cd40059e6e248c9b983d9113200a4002806900ce242c28e88ff019e0d2c36a88dd00b6140c669857f1206019446081d7022a36b41718dc680cb1b5406888dc80b71b5446e8f5b10ca2044378888d00d6019c0e9805b0af6146426b860280b71564035806900ce019402d8fbb2096052c0a28cc7199e0d9423882932891074e7ad886d105e219440886f10ab201ac033870709ce240c26285190af60ce47e988e312fe2302067c90b12464dcc44c851d11fe01a4033873d039a0bd446e86f108bd03162b0941280534dcc79b890b1246031424b800500d601a40338065081e033c18088dd11321bc47ad886510da2044417851d11fe15642ce8fbb0362075c2bd88c101a2240c986857d022200a40a2814b1966331c6868cce81a3135c39d40cf8a3a031479b890b1246226424b88ff0ab21b5446e86f11eb621944368fbb102220bc2bd859d19a2139c38384c5105503169b985210189033634d8f66818b4dcc28e8923019a00140678899060223747ad886d105e218c7af886510221bc4446837d12160d0c033806500b623fc2ac863709ca13ac48184c502220454460873b0af6412c2cb872d03a60312067d373019a0df448589230a3a1b5444c88ff11ba15647ad886510da204441784eb0222334416d85990af60e0a066d3730a3a23fc491937300ca01ac20b863b0daa1814381886d105e242c06684c50da2131c06786d51132240c7e988c112ba0dfa067c06500d6105c31d86d50c0a1c0c435884110ca20441ec80d1019e019c2bd85190df6223446e8917123a1acc351887b0c160b8c72f487b88e6156435186090956182c6fa901d06c920ae1c18005004a006c16d812f120615ac8f49215231a0d4a302c6f111b9033648585590daa18ec06684d720921814432857b1022139c46e8899022a230439dd1e90b351b560028301129118162ac904910ca21b4408882f09ce166408881cd06fe25fc4608c7d11310dfe2cd88dc819b242c06880cd0b224d141bf86039206237440e859b8672238a062d41f018a32ca22fd04b0af60e0c16d44599f4a37ea1c1c06b00ce42aa1bfc00500d2019c18088cc86cb0794013836509c9053e1ef8ec4823b159c900402980ce01940a2814b19a9001644c93730a42053c01488e910f64dcc47880cd121607dc0ee8005092e103c28e811d02220dfc2ce882b23be219c634899086ff156447f411d80ca0dfc1c1859d0ab22644300811c870720ac433873b20910dfe035806524da339208ed3e31bb1001608e88e91216077406681f7029e4dcc478806b00ca00146728ce308161cec675402788e20efa002c029028e23a448581dd019a07dc450802706fe0e0c00b80050ec20b646ea4383829e242c06681f711d2077408e93730052051c1bf88a105b237546e7847108160e0c3008dd887074dcc28e887b11e2009c8988c8513210dfe450806b06fd0476474890b03ba03340fb8029114201ac032811d19ca051c1bfc2d91ba10476474887b11424dcc032806b06fa105c31d904910da20bc3c3890b03ba03340fb8029070605dc1bf8ce702a203c402281e50fca1fa47d2811d24ae33dc9f6411d9fd204721bfc03f06be23a443d937300ca01ac1be84170c76412443787d710da20bc48581dd019a07dc0a78029004e016c28e87610b3616740dd847d0e3a156489f834911221fb4149945d0ee1053e01488e9019a01a40328f37121607dc0ee8cdd028e371c16c88a081eb14bc217402980d2019c0328029198e228407a814b05b236ba07ac87b11d203d43778fc510de1f5c436878710d61d2c034806700ca00a4663806b1c520e0c0bb8027019a016c00d8e13029a07dc81785a9007a164c7158e2d2982039c238874f0ea21d64713875d101e10c4259864319b21a2c04e8c2f1a9611642658e0881eb23c448b402991e2245c9b988e9005207744a9402990f623a43778fc510de1f5c436878710d61d2c1c18177004e0334035806700b6006c0a6814f007a00a470d81f7205e16a42c98e4f1ca2039c23994c11c4e1d3c3a8875908621d7440784b30c863364345809d185e354422c84cb1c1900a6450887b11d21bbc7e2886d0f0e05340a7803d10de1f5c1c1817726e6009c066806b00ce0194014801b0c0a180c30080f50daa07dc8178d150b260dfc72e841701ce)) (q (ReplayFast.packedGroup 6 0x313a2c7c4d70b1d2a1e01a825e8acf0b04180942705ed05b6268856702da03fc2a54a838ab2157c5864a8189a21b8a538c57b20652216096888494b30c9c3db49a78052069a35dc6dd0c4a14621c1c6ed0aa215fc7dd414d8e02510c380814d0a42222a0a6c6bb0c921c0444589e7029a2384270838306025014a53879100660ff421f4383829a1c0444583cf0705053637f86bb0c921c044d3888b16622bd451c83cf13aa05344f3c51d163d05360ec855d022a477c9e6857b0dda04547608fc5165221b426b8787029a14624d3c7010d7619244458b3115ea147458f86ed0d7619244ea81dd209615ec197857f15c632c4594494b85923c4497c48ab8602503a448cae31ab22aea35dc7011116148435d488d8d2622aa442c125006d1c7e2b0855315310536098814c8d772cb438094430e3e1aec380888b079e1474639888518360e0e1c19404910b221450e43838582238431d81270f060e0c11bc237275d22160ee86ed065e412c5f9857b0afe32c463f471f8d76238416082ed0e3e2bc41809405281e04443c186ed163615649668b250afe4c3440888848e3f0cbc38f8adf12ba2c92091c123006d20ee2ad8559189d1c7e2a886ed0afe0afc35a8fba8d772cb459b8a350e3e0c0435d471f90760bb4470888d271d1aee57886bb0e3d223602a86fd05924be491182f901fe081477b85e7198521fe6578630907720ec176887d858221ee2e89292907720ec43d8b2d10fa50140888ab716362b7c190868d23b921f6a3f8bf3154a31cc5c986ed083e4784a02869310ca21b40888c5f102220bc273930d2362131463f837d049121ee41d88e105825094a0282ed042a17441c1483b95e20cbc56f471f8e3e2bc23d4c327288d082e445820a8707040c847434589b230ba148c57f134e2db2146c0ff025d082e824886d105e219443e888d160234541a2820b051a30cc16186ed1fa23dc462285bf25250a36376872d184e1a5c7b38c3b0ab21c1440e9203186e0df443d420b9a2a412443e888d16020a3414883830f524e2434b914d099e20ec09684f7041628ac214855715f920ee20387f1239d1ea6432871d1121166e213820a87072c0443e904910ca0d1414686971ece0a44448883b185a2a0a148cd15068a0a3434b8f6710fa22345808cdd0a590a3643e888d160234542cd9389051a1ea4540428d90fa22342cd93891a2a41245808345051a28ac2b18af8851b22348c98865106a21fc350866707060a44095828d276630d402885d126350e0e9a383828b374124432887d16021c74448887d111a2c0468a8cdd0b3614b222fc45f1839166e38e8d152092219443e8b01068a166c448caad1b1e28aa2cdc2c3111a199c43f86a10d46146c2cd85d129463dca43fc6ed13ce0a9469f487da3a234523d4ccdd2399166e618873b184916362bb87a8868b0d1468a887f17fa166c5ff868914e2464c372904910ca47444488b5b2712511ca3c854f0ac6155c5fb8bfb17ea2fe483191cf12fa1a5c12e9385135d04660a28118868b34544ae887d02562c041a286f110fe16345ff487f86620d122c6cf6f06fa1634a29487d9a2a0d14378833117f22fdc93288a08c071cd48ae43459a2a2edc5d9860317461a241a2887d174629641939049271221ac2a78bb1150e158c3a590631756252c5a18e630d421a8c43f494b92961a7c7c7938504a521f652c8327176e1a245b88bac868b2ecc3018bb71a2a21f44ae8baf0d120d14376812b271215547b78bab06fa16341dd487d9a2a257468a8bb71766180c344887d068b1bb45d1832516862ed41a289e6976b1a843518dbd176936b62b291c2985b20ec2ae8c2c9b1f0ca48154d59864240aa6aac42d0cf9354605485770345345668a8ac29a9b1cd47ba456d8ada50ea6a5d42b269934fe399903e9a2b0ce456a4c2b8d423d8243ec87d27112dc62b0938890ff2ed40018baa90f71c74440824910f61b7424485ac8e0f15dc383487d975a154c5d7438390ce219443e8383109221fc61593d3183922364468b7118811ac635786b101b120662ae87048fab206429d46bd899e30ba35dc6bd0d761f5238fc55d03b21b94193871f1cda1f5c3608348976329642ae8bb0950f29642ab8bae95032a042b1855d18412a06543855b1501135627c84d389aa134c67bc21b1847085401b489981aa07c21c1c3831132308a13ec1a700a609f2674c5331fe1329e6748ca7086a10cc6c74ca79e2e10e46c94025804a4c942198439194d33a66ca8f29086e3c6266ed04910ca20d416182911c9a16fc26786e299a704ac9c74c358dce3f447788c250aaa30d2668c2d31d0d163609586e1260d0016002858c9993001472a4cc7800a37b2661c0051a7d32be0028cc8994700146aa4c85800a3f0a634c0051985187e002861e863b001418e43fd800a0ff2081c0050205179e00285e6985f001499d4783800a1e0a2ddc0050b7518c60028630983f00148084b73800a48ca521c005214908b6002822c84a7001412949b1800a4c8a4d7c00528f9173e00285ce935b00147754997800a51424c8c005235925ae00293d492a7001481d4949800a4602491c005274d2476002938c922f00149ce490b800a3d2a3fec0050ff9240e00293768597001416548ff800a43fa478c005230523a6002919691c7001485348dd800a46ea0f5c00503d5) (q (ReplayFast.packedGroup 6 0x38467088d0119b6348c6938cd51a5603b4144805f1ed53fee4528fc29e2700cc1d94ef98d2e453272ec66711161ebe7f88d271e26380c72e87af1df13fc67f884a1094e2c4a7f8cb3109462c327efcd27263a3b32725cec31a2e05247254f01a53e3a1c7804f8f8aee48841a78f8e987b12142604c29989230a42528c3c9f6715d42bb83ac9eef4f8c66a4e4395f22ab45838a2b0ac6283619493889407283450184a51411310e72e83e91c952dd666a82e319e92a261058b75188630a454486e7053d286602c809706d63cfa508cfb31432128c508461ba856186c70f4e399eee33b2467ce43119e38e27e1c20b160d3ee693d83549c7338e46674f3f92063cfa7d9c4a1094e284a7d7ca951a293656a79908501b63652793cfaf0bfe18047934faf9dbe17f47744f798e621bd482783549eef3b7c1f18ee2911b28ac57d8aad15f21ba44464039807219fa062c9d7138626cc4e589d513a20c8c0624f738542097a7b3c67f0d02025c0354f65914a345220fc68d083d3d7602b83b2888b11149d84f5980aa3e7c3718c690b9a088a7a4c0db01c635ca790cf211d693ca699783b29ccf3f5c1aa4e4f8066008c0974d0781a607ca661d1930586330a681d07b03e533f601e803b000133ee67d83db19f923b607181e6914b23b445248cf87d20f7c72748b78602464c46746d98dba1b6445b4a95952a341c1f683e71a05341e68583e91e39337666e8f4892b325647948e671a0d3a1e27b83991d0d3d2e06b8fab254d3d266858f2d07c63c922e9c6df0ba6175479fc88505b53cf63228b3c9e6f1a7c0994c6189423182794d32d07b6340a790c3e91d5d3c6616d80551f213c5e02b885d006604ba632c7270be61982606cfab09812a567968d0707d63c622eec6e90f9220e41c485dd0da22a5253bc4c301bd29ce53b8c050aae29ca54bca310aa628ba53aca750aae303238fc71f18ca155c54b4a8d8aae15545464eeb9466155c5914cb1a462179c4d843d587aa1c1252bccb114b6155452f49ff93fe295a383d30d0c6e04443834df5a5e633b269fc5611dd5196632c8d3e94ef158c2aa8a7698f337d4969855318f126166e089849e2331e42ab8a9e9e0f157c5bd4ef18ab62f72775c55314ed3a3661288cc9d0f101c16d4e6d9abe0b6a72fce571ca12d8e0eb8b629cb717249494e579e024a7c1ce890a9cab1cb44e44895912a24740e74e5182563a1c7804e498aba4e22723c6ef1c5938fe2538b7a96a30c7c1928b509c6b2d741908bd49c6340b460bc3df1a1528f68aa88dc942f0c9c1928a4693ff0c9c1928a3c937726ec50b89ff182d101e370840684171c0410546bb8dae1aea3fac64d0fe9327e06d8c9e97af03ac5eb47eb81c61faa63fd29f18fd0d0632c8340984b17346124d678116359a63ac6e518e931c62a88c709c5f01747ff46cb80ba48d232ec5690cb90abe2b182ae87ab1b2c1ea4e2d8ab21c12083c28b020d1d861f187608f2710d43c94e2b81d2533a714c29329c104260db8108935f464c4d74c8d852a32325ebc1b128b51eae0dc87aa94f7464c9fe4253a326094a4c8d193132126ee53d89bb03ba2a7a085cbd70646042a5ebca690642291a5afce2916be0c845eb4e29864a0c7c5a94a5794ae0ca45a04e2396be0ca453a4a45948a29cc1948b5c948b0c941938a449c271bec36f8e131205388610d92c4849f093c7804e1ba3260b0c9c781250d79384e1e986389c1f0b6486d85e49c1b13042314e098aa2157454c4d5f8dc2357c203c2c5110a101c4814df5a5a631aa6f6ca2f06522ac2619cc33144e0ca4554470786fa1c1a6e3ca9106522dfa6e1c71d27c936f6986920521d6344269fc34123f247f263fc12b28a6088469f4aa5a51a2ac21e5c8e10c76249c1e589028f870534567469d86661f0a0b4c169154a1524370869c954b05a42a54a8f951e2a925b3c33915b52a965528a968317062c63f8a7a94fb30d451483251445293e5b38a4f064a29f25b3c32706522d9a512ca2506522a9a5ddcbbb177e157c5e34bbb8ab615645dd458f8b1e135c998912a9b5f00a448182da9b333ebc2b0855f14e5092e1258b0d0aba28b2547c5610abe2a3a5fcc2db087e529245bd21b116d29765fc8bbb0ac629725fcc5610abe296a5fbcbf90ac22fda1a0c6fb068130de61b94951631313e04d8c4e9a7f086445e4d318d3e4532696c5c917f923b64768d991a1e0f9c68c4cdda6fe341c1f28f209963158c2ab8bbc98ff0ca45b24c4f822a000261dca3906522aea61bc5610ab228ca61ac329064e2aaa619c3230642288a618c38518bd30be49383d3120530b607e93b8984f34b481e8553170d30961cd91b8983b4d740974bff80a201540d34bfd874e46e25fdc55924512fe65848563145d2fde2af8a2c829b05344708bac97eb2cc42ac8b1e976f2edc3808892976f193c3238b3a976b329c57c4bb3874e14b25d8d1730b792ebe44284f8931b26341f283e1115232f25d6ca4d0b964da2541ca830ab2156c5844a8395062c625d1ce7f1f292dc67dc828096db271c32389d2949b23342e687fc83170c941938a4c82b73f14436882f10ca1e5c43381dd0dca15741938fd30b3a1f4c23980ed037a0a247ef908920c21a4c04d8d310f16107c9e9818b01e6056a52cc68f1c7d1ede3db8a5906460ca45a74b5b806a008c1114aa58ac6) (ReplayFast.packedGroup 6 0x2cc0f7816f0bee45fa0f7c013016605cc18380130166069e63f852c8167046c1a5801301663ecc1d6916f025609f20b8c01300e205ba08dc013023605cc0b8811b00260c1c16c821d0bee14b42ba917f069e49e40d341718236004c0b881738d2a4d3a0b8c013023631fc0b7c3070a59046e18083070236345400980b31f660eb46d8851b098604ac45b816f0d3245fc1a781a70342028c64b8ca900d61a0ca158e5c82df4ccc059411b8166401499940b380260c1c18080710a5a07bc2b88733016616f428086671ff502ce183801300e214b46f380130d320b64a2b93b280e3133c77e401380e20c1c00980b3040e089c0b78fbd023505be0098071069a0c1c0b88071002602cc1138911069622dc183830105a60b6402c843f04461fc479486bd041213ec8e780c326f234f40b98a8902dd089e226844a840f115456041719ed21a7c8a6852c8167004c18382d9256a32da009c207043a0a041498207122201c41a582a5116e0c1c18080b305a63f5c11082190bee17bc67f916f29464de42a784f31f6e14b41d7920b1bce15942cf835d002605c40b98893131a089a0b8d1cf048a2234113817116da275a113ca370c8e28ea0b8c1710dca191c55c829f162105c65908abd189e2c52009cdcf1e863cec0098227137e27244eb81711365089e7ef8d57054610d46608cf519d6089c66a429389ee4f42140c207043a081c03888b705a6088410c8cff0526141c8be8280852701c44888207043222dc169822119fe0c1c8c288a51a19081e038834d040e0eb4279872704f64cca103c91100e20c0410382d31fae0a4c13d826d239e3454452850722fa18d41acc3b725de1a02149c07106023f5c1698911040e2d6c14988a5213a18d41eb429386020c1c7e14207840e130c143c6991bcd0a0684e83d6840f461403841718d262832062c613294501c61838071018a4ad41a7820680e3031416c830700e241c408dc0cd0a5901c648880c505b20b4c45b830706020d0c1ac87210e461ccc4458cb70a5a01641cc84e1099e01c40b88215006e03bc1498ca90a12142c2828a7b0dc634547a1828108ce3cec6bf8e79050e26844b982830bf619c402e8d471bfa1f0401e814b035e3fac08d467199b619c42998d22850f3d0c3d7805d1a8e37f401e87c1029606bc08d8fef0ee605e44188e85050e39ba3e0cecd07c63b22140c44f0cf60a023d7cd011982349c6758cf519b636dc030808b02f238ac3cf8bd6852722dc18383590e66031416c8cb700b214b40b8821500e20b4c18082931b6a25ca338cd1d24e6348a149c8b700b203141cc8215006e0b64077830711162444180834305260a8c33880591da10a4e66a8d011982349c6758b7528ba4f8c4f589ed094e41520b8c07106b21ccc183852d099e031416c8cb700b2222c48882d306021d9c11187f109f608247cf83152946142c68a8f43151233546808cc119f233ac67a8db728ba4f8c046899280e30d6439983070a5a133c06282d9196e0e6402c888b0e42244421882d3116e0c041a1946f08861ebc1308215050200dc07781711952142c2828a7b0dc63454438942b0cee19c467e8d6700e222a47518eab1bb235e41498e690f8122a602e814b035e38146f48e011bc24102438cd2b19b634046608d23115206d423c853319960a240054171916e0c1c1ac8733018a0b6465b80590a5a0e6418082d312221c84a3784430f5e085401b828128560984267888b021e21c40b8825315130a8c338c9c306722702151c6711d5905c61518ed102e121c666a8cc1195633ac5ba88708f5f088c3f882090d0519c60a581491b7d05be0b78d2a840f3be4296416f998233c467540c5818a087410c822112221ebc6f982d3116e0c1c67f85b70b62470c2fb85ed1a1a528c45240c585b21ebc28d83ad122237cc0f6859305a60c1c1808a891f8622942d485b12946470c34c888b075a10fc8728c43114a174433786690ce2081c18a816f1c22222c1d68213018a051c6fb4a898f5e16dc6f949119512086411082d3116e24426f9c7af0e660d62621cc4319a937c679e8b3e9aaf00049f18d56922333fc6f848cf9222233a6dac5d1128918d637d85d1294618d2692c21919ff17244a249119b6a19b40a2891095130c1c33347af860e1ebc29649459db60d1401b47af85a621ec54485cb0d2a37cc69b87af069e3eac4a28cfe8f5f0b4c43d8a890d2a37cc9dd8cf3043a0c1c3d78d0d960e2edc6e74cf3876e4bbc64e47af951237cc26782d30b961b8c43d850b060225cc16c83070a06130c67984c31fe21ebc5db83e5166628ec4eb81d71d8933fe973886899e73fc46798d1908fa3492679cff10f5e339c67f8d1919e606bc6864df385a621ec6f8c3070cc936de23e84731a3136d60a38db51b6d32f61f483e31e1524464888cbc9ba337fc6f98df09b9f2ab4721869315f136de6e783df1ba136d60a581491b6a0f7c6db4a8986020b4c43d82d9116e0c1c7ff86d70bae2a2471084d50e463dac1eb8fab06b12a262eb82090dae030c331843f26664cdc46982230e4a01442618f6b0a1216cc1eb92ef01aa3eac340816f048a2a247f88e031fbe3b3494189b29fff0c1c169887b0186198c1808973099e0b643718fff0986401468a850b0f5d401610d8ed09fff21ec99994a31ed7198c2618ffa99e3336c6918cf119a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c4651427d8bae3d9c7d186b2840f109c8af41ef82be22d20d3c72306a2068a0b7cd0b1d720524720414182821a34345868916f905060a08b930d26317a0a0c68f0d222dfa08dc01d13c900e6343803881bf1a343488c88819b1b6c370904c803b1a343488a1c8027012c00980cd23da007437f80cd0026503c160942501be087489c814102360c1497686608283007416080cd0026503c06f821d04764c5c33083050a59037e066801d0dfe004ca07852d0e620cea011c6dd26f20bea00ec0cd003a004c8f6401d81be0874009801d019a037c39892970986147c1d68023034e05bc0a041a7812e0244653897a82df0eb41034023819a007428f80df0e624a5c1d68013028208ec01a8033004619842f383d31ef24e9424787b903d225ac1aa401d819a05bc00e802f253e0ecc08d416f819a004c0b78cd30a5905be00980cd01be08ec0b781ef034d08ee10a821b1b5d07be00980cd03d2345406f80350066008c0f792c1112a265c22e41ef8cce130c296857502560dcc66e41a780260d4a0b7c0df019a069c1a8816e834f14b413d917e82df14b42ba812b208d037e009816f0e620d5406680df02de004c0a08dc5121617342f993c882df033400980df1cae14b206fc01302de037c0a0852c81bf037c00986670e620d5206fcdc502de3f5c066801301be0b6c0908127044608242968141294619848ac81a682831bdc95d40df81be05bc0a082d719a23f5c36d86df058607bc5ad925f002614b495d85310d09037e36d82d719a2033400980df2576046a06fcfd70dbe0b0c16b816f02823344162822300a207bc1dc8b5b24be0a9406680130c76199c298923d0a0214242b592f72432073406f86051e3608ec13e838b1872310450584a505e109f65ed8339175508ee22f82f11409037e343869701be08ec3f787f3106a216c2f2827d1c762f4419c8bf284fb2f3419c8bee84773fc41f740df81be08ec41d827d094e20b213ecc3118e508ee635838518ad037e3fd80df070e0e2425382f1141d07be7b286670cc2456437a416f819a004c72840df870e0e2462640cd81be004c06686ff0582146c08fcf1905f1033606f87330026148c0668f69043a199c445851b023d033606f873300260d546e281ef00260b6c16386df0db61b849c7925f01be40a47eb87330a460d5c0f693fb057205bc6d9829d0c2e05c491e823b019a08848c28e130cca2a545da423b9ec209f20f7cdc501be004c16b80550a362fe40668d250a4619949e88d36823f0eb411d40df8026047c39880df043a07ba06fc013023e037c37b92be81bf004c08f851f01be0d2c34f828105b61e4410d82708503037c08f80130696086c140435b93e6075c534434d963215fc58b42818dee1b7c1a5869f2576195c28f8c1d069a00bc1d98280869b240c3988427228a0d521a5c73103df07bc1aa411f823e14b2140c0910502471a138d1411b69047e08f80df05825094a028573259e049413843358122025c0658e0c8503025c065833508c509c634b91c700d5050684e84c0823f14b406f8013023e37140a0866504e20b6c0b88ca084e305041db8573025a0494746827107ae4bc48b8821504021c847a542718ae60e645ad83d104e21a5c230414187a6174c2039292823f037c0098dc51cda004c06f811f1b8a19940928e8d0026037c08f8fc30cca05047438c0d0ae60d4c81484c1213a120c8cc41419d0e229208fc573099e1bec7cf811f0cce249c16d9293025a174c111869f238d047e83882d71cb5037e00980df280a509416086ff023e1cc428f8305183a3c6417d86151f71047e06f811f0dfe0b0400982f9028207cc37f82c100260bdc93d8352823f037c43e852c81bf004c06f86f70a3e4aec08f84fd0a020a0433083b7044217ac2f98c1d0dc648649c782c70af215349fd87b885031cc437b92bb018a1864161835524be51940f7422d9dd2089e3958ee4840f130c1098ff126b107be6818356823f037c398801306aa1bdc28f811f04f6086c90c857909ae07bc28c85a30f7107be26b8ca9250a141478c854d085a240a08fc6f72576147c94081ef0cc2088446085eb0be617d43719219058e240c2bc93a50a7a047c28c41ef8e62399c37b92bb0a3e195c5fc86df22b218e206fc52d0986004c113866501be4e3c16d92b71a2a07bc0b88a9483df004c06f938f044e19941038d1481bf089c06f812d024a08b410e92810b9e0b5c10e928103dd08b616b80df025a0494113822d04fa08549d492f084fb42745ad83d6845b089c1498f6a844f004c06f8fd7045a0b6c163827d124e0a0410e9281044d0a0616d938f0986345454a80591c8a1eb213ec2db0cce0874110928122b2384a116c013098604b40928e1b05ae1af472d8e450cce3eba103c4c319b9037e29684c30026081c9c78d151fe2037a113c8cd27761c949cf420785ae04940968013040e087410a82270d7a221427b93a91ed5089e04a80c716e207cc1ad4207824a04b42678dc50d7a3d6436b81efa94619940f788cd0d2a4eea0f7d3331ed5069e37d85e70c7105c602c87ac82df43b487b40b3940e15fc504401381664ad40598013060e05bc5d981a682df004c05988b7060e05c4296907f099e3d347c7843f0fe208b41048697002602cc7ba834f055a113c341411b80e214b2059c013016605cc009811b069a) (ReplayFast.packedGroup 6 0x5b62ed835b161a0f2c0b685db06b6162a0b6c0130a3a1b9c2ed835b02da412443283cb0e361bb47b891d10e3a2a3c3688a1328061bd45ee416d8bb60f2c10a835b06a60fbca088a8d1516261437687371ede0df48e8816d0676284a1f7c5db11250f2e2ed835b161a176c1ad8353145a092c5578fe714190d6e1ad8649159a0d6c1f7821504361c0400988e1288617441e5894487df0d6c3248c3b06a6092c347909086b70fbc1ad868f2092219441a85e523a20e1c28e8d1486b70fbc1a9835b0d1e3f4412594110f6e293c161887a87df0d4c1ad868f151650441f786ed0d1e1c0c43288350bca0e2c8e888ac87df0fbc1adca1106b505b60b6811c86b71a3c1a9904910ca20d42f2838b0efe4744824886d105e28bc6e4835a8eff1a3c1a980132092219441a85e50716147482488650dca37b43bf456d94c20ce4536435395822c342b68ac10b160d4a3b9c3890c6d162e10d8aa50b350d4e0a0856d15822914a08854f2092219441a83530b1629cc1988a568b1717941be8b5b0e02162c26888d3023a149c7078fa90416199c416456d8026149c560856d1326412443286ed0e661b9434c87271b5a153c8e88a1328062f7c3b98bdc9427296c19c8a668adb264c56086870d1236b454886ed18aa15b46288ec11425264e4c98ac10dca41244338b6d0e3a29946e34b6d82822fdca084ac194f22b045b4c64915992b0653c8b690d1e2b0410d868f2092219441a85e507162fdca088aa511592da653c83ef0d1e2b068248865106a17941c3852704150fbe347904910ca20d42f2838b07de2b021a2c03306892d96a3d91ce96a31064122868296773ccc8244ac197ee2b02586c64916252b3657a83310f852b063479388954b0874768454d8ad615321e5c2c107952a5e34a8a96951b154454642078bae081a370c6e1198d2a8e2a9905695431ccc5d84a5d8d16424a1a2c02f068925e62b089788fab155c3ea41d394ba074a54bc0d7154125ee5f6857f12f52a3e548940317c52a262af838b26de1cb2540cab70c922aea53fca8f271129e6290801294eb0e2c2f24a69955e1cb45584a65945a255c5574a5d8126025c2a449b19b8213444d84a558e9610ea528c13f05f1162e2c5842b1a79291e5528b1e8877396421d85898d424f9a2b2c6ff0aca3a842c44a37a4464be493f8ef705e916262b285889443156c90843a5874a0e5c4914a1d9662156c5894a1b894e0e0a415c4290b5a15a41198869092a03544154a17a8ee3d1a100c4290b5a21a42448200941f1bb4824870510ca283c8158fe4942314740094a0f956e1a4c5874a0b837632fa503ce1f193a097c06b92e6940b0484160821500522dcc1bb935a94072ad42ac8ab094031a6413849fb9b5623324fcd0ad293107f681381fc93e7188c9b849f193aa12944e449eb967e2cf43228b0693c3108c06c42418ad60594120444d95c62b6456f8add089a2b5a4dec55b0ab22dda39dcb190e762c324cbc99717992686636872d18b1265e5e3872d177d264e2938012931b2aec190891081f72bc45748aef01f62baa481c3091e01224e4498903166d26065668ac915961bbc3448e2c92f72fc45378c7d13f125ae5f88be317e603ec5f4491196762cc47238b1e92071a2c79848c18d1a1a2455b48b78d1e3142454c6dd0cf90d6e5ee8be917ce0d6c4cd48958d1e1a245e148938d1e3cc242dc85b15761a4c589488d952e155c2b08b16910b19c453c870490fb18ec69b48719c123c4242dc68d0d162aba42bc6fb267e163a2eec64b0bb9185e346861690773c3465e8cfa906f4b7c234482d9e4a38c478e47fba63a26023f9ce1304e11fbe213839524cd1ee66598dcb19be051c70a47af9422280a1bdccaf06f5141e0358507006d0fc67b3809500d6355401b416d82da2212112c22507e1046e0ee811a8f5b05349c4466d9b8219b236dc6db0ac2155c5c0477f82822a2c42447739d8227c237ac6490e5a299c4bc89f08db7291c2a98a488d7b157c5f34685a5ba31ec2a98c6e85f7464c09688850d2e0bea08dc1d51495007600e811a8ce319c43468691183519c65b4868916c919a62e891ee87a30f4433481dd154513ce347869116b90f4e1e984f316d519b60358a8089e70f4c279466994020f4453f464798020cc45dc414f8cda3afc1f4814e8c7b0cbc608463599520c5a30bc32510ad00966e88025028e1dfa1a9c3531b31185627b8f168c270edc883867c8bcf29542ab8ba106620ce453244479bce1694223854481bf037c5cc868917290d761ae89bc85470a8c7bb8cc084fb176413e45bd8a523c5a00ec01d0d1227822d1c5d11efe4974341459b8b360ce41988bd48b372e741978ba48af31a243488a5084fb01ac13e80951ecd15369578caf0a8d0d2e670834b1d5d14f61ca8697084e12e492a453182ce15ac26e842d0a95136626c8fec8a1b175c283c50d040d09f603586770cd2032413e44fb96a238d2279c32714a50dee216837a88c334fc53a445f974e0cbc1988b9e889b192407d444b8d2e457c7b9867c880f3d3c61443ef942e388a1e9c329064a29fa1e8c1d703aa30621b9c63d14410d7650d81d914010d4e1988a5c86970f7c758433b8aba314a067c0cf13f50b1616189030a1a0b12182c6e7106d0bee1cc82f18b364532163cf2119c105b6216816c858b1b7c10389028503)) (q (ReplayFast.packedGroup 6 0xcac105866700960a6c66e8a95014a42f2195c52103dd0c362da8f7485371a5c2bb8f9908d646942138f5c840f1a5c33e800522bd07be00c8697014e1c046a641e9884e00da0d3c257040e26420b6d05d1a8505561ad86dd053503e634b8577278e4d6c213823a803329e400c86490026176c59891e110ca20d440880f911262c4c50e89e70716178c8d840f9803247844328013014e14743248b310e02176ca2185d111c22c7c5fa81ef11220a6c40e8b288033029c00c93530026147400c91d101f2176c44980190d32086c10a80a71c9a16fc0aa81130af6161c350867f07e209cc9cb415581f2393436885bf0dda006434c904910c63d7c432881b1022029c2ed8155151205b41f78987061a0ce44cb416d97be0ce45de41559c9a1b442df80190d3241244318f5f10ca206c0aa83ef178e0ce45f3415597ca0ce45e241138ad64cc40e9401994f203e42ed80a7003215d40959336803303e46e285db02823f4472685bf20922194053811303d220440d38a890d9a1b442e185c5106a17941c780190026176c5418b111ab20f3c37d86b1089a209431c411381f2176c05381412092219441a85e5102239342e285c30da21b340d38a89071e0064089816d17f63564273896b022220744bf8c54822703e42ed81411c9a1b3436880a70676069a00cca89014e0d0c0bb815513b62d14496892f137a38b4273811300320ce4195433ba09221944088a890bb62a0c5348a0f0e763564273844d022220744bf8b0a834f004c07c85db02823f4482480a710da20bc58c8b1f163a2c2461f83cf0df615ec2c7834c81f3029c2bb80f9015243e40f78093034e4a8a0f7c013084615dc87c833b03de08ea211c427072a175c933433b8026048409382d900d61fbc11d41ef869e488207cd2b5002614746e280a70bce1a4421181ef0daa0cec053829b209210c407c82c30d2216144888b311b862ca22c2c69100260f643e18b2f1212243459186a30b0a2b223e1c691103a3f4459346d58b7e393207cc691163e2c7407c9213110e0df424b88810699108e2f384230f861a5c82488631ebe219405380130daa35642ac833915911b563808add079e1bec36a86a10b0e1f7c2bd885715b5108e2f386910f86108c2ed882d06420ce44c0482d8d223f4457047c3958a1dfe19c8ad88bcf4124436882f0bce2ac455a8013014e156440e8ab30efe0a6a361c4d70491179e55383391551108e4c68ae287971a5c211848924a90cee358833a86b710a4645433b8d2e48ec33e825b13c10a6e2bb84290b5a321c0b3816905350c36824886517c205b48248865106a1bb412b90dd063233140af86b1134105b662d898318dd05565c1872d16f5033606689228217055468840a7814e2da4085413186622bd2085c10b23a2029c55f410b814e29f40b680a70e02042c39a90f90a9e04c44be86ed0bb60cc44424131814e27fc1e5410b8e02029c2ed810b061a0cc405387b70262179c1e5430d82621c0405386ed0bb619c408587b70bce1c12098d18f02d9042e8e7830928f5033612e8990814f05b42ed80a70c924ad437687c314722cc42ae8fc510ca363c54091d10b15029e8248865106a0d6c38d899306760d6c186832302da1c6c95a80130216029c82488631ebe1c042ed88d323a225ec45691d106461c6c380882d00264124436878710d61d2c37685870d8615ec2ca851d0df62f944bc80cd0262246c4fa49798dc613144bc89f491a70cec1ad830d064605b438d92b50026042c053904910c63d7c8e8897b15b61f7c2bf86a318fa27da19dc35b061a0c8c0b6833b02151616824886b0e96161c361914f067a06f42c2856d81da3e1219dd2b523a22b72186c35b0e364124432883513260cec0b6835b0e36004c08580a70d2e41244318f5f10ca206c2ed830d11a645042b648d38e0222b63ef882d8d4251cca32456d9536297c416833914d50c360b6869714621f7c350867d23aa10642b68d4f0d460c34537433b82da4ad451940a7a092219441a85692516029c4c9822f0676095465740a7814e0e846c5410b802605b495a835b0d2e41244318f5f10ca206c43388ad11a60ca419189ed13c6174408585d100261bb45aa82c313ba147437d8b810dc613144bc49e382da41241ad88ad256a004c469832913da218c7af8ab30fbe15fc63e89e30d4627924f6c013256a1bb45c3851d13be3b045c148d3a09228cc38d88631ebe219440d883510ce05b451888d3132716fc2ef48d38d2e042e28e810a915b05b495a835b0e3a4124436882f10ca20d44698329115a2ad2469d2b5209221b44178865106a22b4519410b8fbe1a841f7867d098e106408582c320b120b612b82070d2e474c8ea88f10d42029c7d6914e87df1f7c2c492c286b70d6c00983ef0a3a30da1f7c35b2092219481593890d1220b41f78b3111a60ce48e8897a91a71a242ed8579171a15fc63e801c87df4e2434483ee905b4e24344882d11a647449c486890b15234e0b6904910da20bc4328835179e22b645684d7067522b636e85bf04920df42f0482da7121a24824886520562aea3bfc6dd0bae176412483a1135d1cde775855d21e51bd637a85510aae292a37acb870aba29222c5c33915c50fbe5e58a63179e15fc63e89ec87974124432902b27121a245a5435ba56a05b21a9c4d1067716b48f586a126c9) (q (ReplayFast.packedGroup 6 0x1b5c2ec8b72875710a434f85ad0d021b74128884328390e6e1968a03043a1564106801918f10d36283820508c90cb661b877f18960cb498a877f07560cbc1a6432d8efe312c1a6839b186e2eec423832d0755211e0b391f48eff15641cd869f1a9a30da2e1ccaf26d600da1cdcc37184e170c0aa839b065e4e6a2acc55914051af60b284df2839156622586bd186e25743bf855906722b723bfcc3712ba1dfc35ecc371506153c94586bd158a156456446bd81524e5c37c82c1060608545b9823b084a4d6a1a6d399069a301a1d5c3ab0d7a2f821d5c5591de10e6e5a9855916ad074e7c487cb0b9608bc12e83ab03a50b5634d86f905aa17241cd84d70dc5211637c830311a50b2e16582fc908715dc0e788d10a891f0634687bfa4d23db226ac575025613523c8c1d708451cc60b58e8c8b1315fc776858921351ab629280128cbb038c885465586622b0a329c541281919461b084370ed64c4c04f44ef8e2a394a1d9c4ef076519060eb855d0b39184e04691528813102430983e507c2339a309cec507da33922fec6b5095d179e91182c91e3e0c045d6947a8b7b0c042f345179a6e016434a8219185e09c2288d1d10cb901a6034834884af095c7ee44b5843e085c01b447f99fa01d2204c7c119d50ff6009830887df2bdc1978ae48797018c0478477203d0f068568c6887730534a08435b8c821fc2103c99107ba0fac67242018ad21a5c415820082d315ac214835b190e05a436e820686af201452a4333a2662a5c92e4295873e172c78a869b10d244cc64e84b507961efc231427f874631fa109d45704fe1682061c051222e088a037c86510c6206c7af83ee802f030c00b86670026087414a401781862c1c75c814d15860cc400b8ae715fe1ccc1ab401781862c1c75c8017029a174444586950bf20df456186f10b263f14432886310223d7c1098afb00de15642728637098a382c57e401781862c1c00b8b028427030c75c888b1a5a01ba061c2131456030c47a89c70dee147c95d8afb022a0a546e687911c9e0ff44c042358a3e2bea109c52301864c84398806f052a10c41309221015240b46b98ce102da2162061c0c306661cbc29489c715f608d451581151b9a16f4757801304263da414a4235866650b411a834305290cce57f851f00262b9c1998111271e3f3c5cd43338e1e004c57380c3192637348168ce106663abc1d68f17252e0a52199cafb08462bf42ac8b0111e6084c01f8d91155a1a441928e33255206f41998f0e852b2b9c14a8b0480df2bfc0378b04852b0af455682a91d49030e2f985eb0e161c3c47a851f15f6012c4e380c31b9a32d408a8a2b04424e3c10e8f75015e3caa061d35d119a0b5c26c40178c7605340618973002e34dc74e91070c023ac211ac01315cd01be57c84c3094a3ad200bcd370bb63ae475d82951d6211fc2fe806f029a08d4670801707ca3a9414586b70d5a0f0432842959a6e327470f820500b2172c75c88e1077234dc70f8ebb0d2a172c2ed8eb91a963d543098f811d3a0f6475a82950bfe1ad423a86ad0ca60f06422884a802f34dc64e836b1c3e081475d80590d2a172c75c88e124be005c75883b91fae3a741e086131f0226b41ec8eb50a22145c07384751d6e385c0dd88f88783172c9a643b986d64da401b40179d7634dc2ed8eb907720f9403782dd112e49ec74e8017116101be75c806f218a3382037c5fd07ca01bc32986b70d6a3a9475a8fd729523a747a48c8c80df17f423f8843108e1f8c3ac83c1000e01bc74e90c51fae33846eb8ea4846b1a841dc88971d7217f42ed814d046a102475a86b50ca2210c3f18c8f1d5e103462244099d7234dc2ed82350bfa05344ed840910861f8ca1a87491d6508d61f083dd1d6a3df475740178bb60a5475c814d05ba17f400b835f046a3abc3d888470caa33844ed83e11379276e32886b5137b3df475a465587ca19524d0c46f08663d4a4cbc77b0fc611f44f4849a932707544e349919d7a0f94671497b857a25ec15d498da5d212ea4c3c59514112606561833115cd25fe8ae84c292f7035c1584979803e3c4a4b5d2df085d252e4d98561139524b697484c09237375467381471c39244602e80631a09128e48884a109462e3a488ce3f16fd240e76f847d1dc920b67e78055043220b43fe48d38a4a198438b48ad9d523b3476986b91d5522464ea89bf05522712444c48d0b21221693f8314905b173437f82cb14a200da211d2051f8e4c32189c6ff06250b3616684228fdf2cfc3468abc8b8b135c2e585c48fb70df463847c382aa1f2a39dc5cb0b591b562cb88891ddd1ac69208d3687370e6c1d582ca8c731b9c52c45e7946e1bf44a5444b88962c642a98b228897154499543a188ca0502189c2cd278504a62ba81290626514a186c3a1014a362a010c50d0d2e10a401080a50896362c95086dd061a3e348f545dd8d1217722f1c6a3253517162148df88b8726f47838b82880f101c6418c611891163e6c58d7f045d16161ca80f8889b1f6c00d442389b62f6208fc6fd0582047a1f8c2151f9e393c1fe434d8abe303a195c697222a0cac066433b8d2e109c1ca925486571a5c1cc842724a90c361d98f5d25f90a6e2bb80a51d2107be00c80a70e02240c0f78697014e0c3414d85b91ee90c360f78697061a029a14dc70100320c240f780a70bb6) (ReplayFast.packedGroup 6 0x34ec86f902910e502060408cec80b700ac0178e9d00b63774040c14711a5016e1b4900107ea13dc10e8f5c805705b476e802b1c4a016c06380d5028633b40a38ddd00ae13dc040836907ea3d747d483d709fa17242dd40819afa00bc74e805b037e39ac0e18ee51dbe050c24b8e3902123b8404d80c70106038404e8e6b0cf2020476a414382da3e4c76e4109886a33a204ec72b1dd1016e0b68edd0056389402f8d7d01c200bc74e8f9319da051c6ee809d03e207dc02d8177033216a42dc8e6b0e4e3b9407b8108813b00bc74e816d1dba026c24b802b1c4a3e4c67681471bba13dc02b809d0b6216a48f68aa1025e17dc13d843e813b026c0178e9d06a200ac712816d1dba3e4c67681471bba06e402f8d7d01c207cc0bb818d244a39ac07b809d1dca042623981090e8a3b843398ed4813b038404485011dbe11c43a28ed50532001418e8ee91dc20a5c810924c805714246be802f1d3a07041878ff71bba01046548e6b0302026c0a1802b0106007c07084971dbe018c04e8ee128da0f647c58e38813b00bc74e81c11fee37740208ca91cd606040a180ef0066007c01881b50e8a3b5414c88e901390c4e14e848f0f690c3e189802f1d3a070416088b882fb0db41b79386813705b476e8f93092e05f4712809b0567142471c409b813605dc6be816d1dba3e4c6768ed900b20c3c770809706d6350c3a8875d193e0acc76a430f805e3a740be8e25038235f40b68edd1f2633b421a846f061d05f604d81771afa05b476e8f9319da00ec76c80e1028e377402b817d1dce23841f694c10ea21d749268c9f1dc23b541b582b3840a36ba0bec4f71ec6102c6768d7d1dbe17d442e866106d617ec3c98ee0813705b476e8f9319da3b6404d86c11dce102c0be8e25028e37742fa861482fb102c01782b31d39026e0b68edd02fa3b9c205809a8567070400981f0813700bc74e90d91dca11cc0be8ee702da3b747c98ced00ba3b646be80e10112125c04d8e3907ee3ba414582b30b2623e4699874704c210c42fa9332856707cc0fc81a90686223a04dc03b01c2530451587570eb21f1440784af013612ca0bec16d1dba3e4c676837902f9026e2c9809b03f20d0c159437987b23b640b68edd1afa022424b802f1d3a33b401d94c10eb243641fa880f120652fc2c981f303520a246ca430f807653043a8875d01c2027c71381770b2607ca0b6c16d07b20fa40258cec82db35f421c837d092e43141bc830f19da0ef4130816d23110ef60178e9d010633b402e80e101120ef40bb8d750eb61f6415c907b05060a6441881cb037206d47728d9d1c4a39ac77081051c7a32a21dec02f1d3a020c676805d0872038404483bd101620243fb82b9050620c40e581b9036a3b946ce8e251cd6346c77043bd9ea6164c681430f8126025404b91931cd63b54231830f12c50de68628ced1db235f435e80fd88721d7c3fc880d10b237ac1318ee91daa19e4a768ee0810711d42398ee912923b92017c02f19da020c712814520a63772041c02f19da03f40418ee681fb03f40178ced06f20e6e8748ee286f303ac0e285091f26141476f8edd1dca240c1ee81e50b2a407440694bf110612b476c86b508663ba41de8ee081fb00bc67680fd1f263b747358ddd02f21414772804b07b210442018ee3120603ac2ca8765050b430c6be40fd805e213c676402f839a01b44198509132201b40e685071dca052c6ee88331206276c01780fd1e3213dc76e92bd007e39ac04581b101c6017445a8285205241ec92f8d7d04c20a3c0bd9086850b00fc04581b101c6527c76c40fd81a6031c77281b101fa038c0bb84ff0a160f0403692bd1dba240c76f80fd09fe142c3f28d7d009e0342017c9db00da0734283890313223b940d8814b1bba20cc07e80e300ba0e6c37f84ff26f200bc6be8091009e173c0488edf1f3e35fc887827916e63b5476c8edd257a097c142402f81fa4de427f86ff1cd63b9407181cd007605ec4ee80991cd6049ca078379034600bc04b88e10aee3b8477386510bd60ed476e43799f3e31a45b983791dba194477049dd80da277478c8ee509ee146c28e92bd150927763758f1893b701b40e689910296377441980fd038a22e212fd01d227d0276044825f0cf20984774809d052e40823f2c03b0112017489f87e5203a1d7480f809d0512098415c8ed8937b0d7c1df87ed0eb2350a4c8c14b05ae37724b9c05d036211cc142875320dd23e60dd88d38a1238923b2c4390eca35d2468c40d205922c62808ede912f3e4c676477f8a021dfc76f486988de3b82425c4ad1f0e0792421ce6b28723b823bfc5050fd638922fec4750bf9187620084fd0c391b5e33c8ee88d7b1d4c6a146858fb236722e1c1831ff24f6a2acc7f11da9141e282883288cb1404772444b8a0a38921cdce9d19da20cc0a58ff71bb90cb610191f8861b1be418182c11f9e01540e7c4d701a10086541830d0a9e112c9458c37039e09840aa86bd00420d32186cc370896073c1308155041b10a41994021861a00820e7cc37065a2a0c2ac8a03043a0e6c0e7820d18f20c0437686851ede0df407c41cf986e0e6c5418a0301521a7c2a784290d7a362c0e7928b07561224232822f10d2095402c887e87372a0c5018c37065a153c1cd8429251602a46c586bd08ca08bc12a80590b860e5400944658dbe)))) (q (q (ReplayFast.packedGroup 6 0x6c005805b1dba015c20683f5081633b476f808121b204bc7c88ee501de389422c849a81033b9c4708ee319da039c0058177032e35f401d8d450ea21d7404f924d08623b841b5890b25b5016e03f800b0139001e00580071dba40b467680811d3a016c771809da7b21d3c3f1877b03ca3b7c2848e25194a39ac0c682b480b702740408e9d000e3b748168ced007e30f476f805b0e9e1f8c89f8f8d1205016e005805a813b40b404e4081a05a027400580810026033c4db4081a05a33b40038edd001605dc0598ee3010234846be4081810205dc02781911cd6022c0d58b051f1603ac0058ced00ba00fc9ec81e10e9e1d541a187a503c6127c4188283054e0aec76c40b39a7233b407180c71cd602cc084874f0fb23e0c26184c11a823b942428ee11dbe10c49e04109800e3b7469c8ced007e002c04e80748167001c76e8d3919da00fc0bb800b0165031e0038edd1a7233b401f817700160644059cd7d0166027c3af8753013a3512059c431086e4a748a88c1f1dc102760038edd01024af461e8ee2800f2344003800b09861ebc7714007818e02cc76f801b001633b40038ee308ae110c22a8d7d1dc200bc1f28ee70a5a015c3878606800f02cc76f800b07c6001c74e877f130e3b92003c00b01663b7c6fd8fa501ce0f8c23880c700ae006c003812f0fda065c3ac8d451af9001e21880b31dbe015c00d800b27e20efc7708007241a01d46be8751013a1d74735809f194a05dc7c88e24818f006c4bc80b31dbe14b400586f7205a4d7467685e91dce0f944e340b380ae006c85e80b30162040406381078b923b6a063c36919e502c67038057016242f2059c01b00ae0da41d790bd0aee521c00d8057217a0da448540b186d2233204ec18d002607d204dc1e5008610e4226401b8a3a006a03fd05319d900ae0159469143d00ae31f8372803700ac771801b086201fa00dc02b1dc613dc76e808109c2002c504902d19da00fc9ec874f0ea21dec3ee801b07223b7c00a85010a123b942c181391c4902061ed83e91dbe0124676407f89ee3b7421c8d7d025618a2015c00b005613dc03f851d223e4dd47728d3d1a724af4059407f805601de24184be805f42cc6a2402b886213840058d3909ee33b476e803f005600bc76f92bd00361f843ac805b9a8a01d46be80e5033a3b62017c3fb187900ae76e8d3919da3a74071802b005e30f495e402f81c600fc00580750e9e1d443bd87dd00360e4476f80150a122184712402b807e002c1ec83fb00ea3b7c3a887dd0035002e0058d7d00b633b40158ee3005e3a7403b90d900fe0f641fd84051dbe240c4de8edc80ff00bc74e802b1dc616dc0848077805e3a740158ee30b6e002c6be805b19da00ec06d817700ee1304261846d090a120c2188edf1dc2027c1b1875b0fb2107203bc02b1dc6101476e83fb1dbe0d7c2078ee707b205dc0178e9d0b6e002c6be805b19da350c0058d7d00b633b401d80db00563b8c3a787510fc61d74917809f1dd210c424484be80b700ac1cd400b80563b8c02d8077014a002c03f8cec801700ac771807708923b8422d8431005e3a7402d818f1cd6065c6ee80f3033605dc0a38e2522f6031c28291731dca3b6423c853305120394005407780ee00ac77184c3005e3a7402d81971bba020467681471c4a00ac77185051dca0704048809b1486027204dc02b1dc600bc74e805b032e37740408ced1bbe3b7c2028edd06be103c77383d9028e38942828903031e39ac06381c1007a022c07980911db203943659085266a0a0c4a98f26810300ac8648ee280ef00bc74e802b0b6e3b8a02dc02b1dc600bc74e90c7218633b402e802b1dc651bc76e802f1d3a06a40df81c3038239ac7728e250116051c6ee819d1a763b64218844901ca0a24770836108f21da43b5402b8056016c8618cec80b7016c03b802f1d3a02042d881f28103016c03b802b005e3a740e0809b1c4a07e40a390d12202377202dc077005e3a74040809b00b607c204dc02b218600bc74e81c11c4a00ac67681470b72377469d8f692001016e040859300ee016c76f84710056125c0178e9d03da026c6768e3901ce041c05880ab0862014c2568edd04be2032083c02b01021ccc88b409ba33a3cdc80140818056430c02d8edf005e3a7403b81f3038238940df8e6b011606a47d58d0708e2018c015849719da38e407381471bba34ec88084311db2041c1448ee9203e1acc80e8fe280ef016c76f84710056125c0178e9d032e063c0cd8ddd1cd602046768e39028e00f471281c100ee07dc063809b1dba0d7c01e8760818f06dc2828ee4813733b4045909f22e63b6414494f280ef00ac0178e9d033616e43938077213e3b7203bc02b005e3a740c78e6b032e37740408ced0b523b940db8593028e38940e0803d00b6125c71c80f301163b7c1af80e708e201dc8428e270d961d641418433266a203c46e8ee10966123c3528ee88103430c015405b8056430c0158497005e3a74676805b0102377469d819720021a7c063809b08a21c9c2dc8109802607e2063c02b005e3a740408ddd009e065c06381c11f22149c0f940c7805600bc74e80811bba34ec800869f04c2065c676805b1dba00fc073805d092e389486c84011dca3b9c23981bb0136114409981bf1cd6022c0638ed905124cf2063c26f051e4f7204dd001032e) (ReplayFast.packedGroup 6 0x1d744d18e9c80b733b428083d9000e377401e800b1cd6016c2188443089e3b8c1598d7d01c238940c0809d013d016e1b585b30dd601641d7404f8b6e12fa023c0071bba03c40c18041001644349ed40438906010c67684110979010e0218edf000e377403680e3008e1d3c3aa87e30f4a013c0bb81831afa4fa4a3785411dba4af4481913e809f120c25f800b0b2616940f181b11dc9011e07180071bba00f4241800b00ea0f6425e40439dbe07340038ddd001639ac07981790356010c676803d01c6011c3d187a10ea61e2c03a815900b64af2023c1cd1dbe010c67680e3000e377401e8e6b035605e4241800b03c6164c25d83d9080a01d476e874f0ea61f8c3bd804f194a44fc71281c91205010e7358483000e10449f584bb1dca16bc0218d7d008e0684056407f800e37742188449134635f2027c483000e37743c690eb009e3b644718826809f06ac005804e80b714bc7bd404f81d242da021c0071bba0104044847d00c6164c00580f3036e06042db8e9d01ba32b470c910b0f420984141878b02b243ac297830b048e1dbc5438ed4807f14cc972403b886210d41d780531af900ae9798d7c80374f6483b89a0800f006c003802b007e016c01d8edd00ae13dc1b480b1217a4f3c080856f0d36041ca40403b8086001c8298ced007e35f401d80db0b26002c0278ee30b6e169474e8ee5036201fc770847906c210dc0598e6b01fa23b409780f70ff104be1a18ee10036106c297862d068e4e4476c40fd80161e8c07bc7531e8d02ce0bd865080ff00ac02d905319da002c009807f07d63b9c30e82c3058204ea03fc05b00f3002c4e3404f8056414c676804f08e6119202dc0430036414c676803f1afa00ec06d802b00160f641fd840107ea01d47718ee71dba1d643a980b3101e03f42fe8ed922b23ba2021c03f1afa00ac8298ced001609840218ee300b60f641fa928908723b7202dc0431dc600ac003905319da140428d8ee508e6013c76e8057043a42f2021c007005612141fd82b11bcd00fe003801b0c5215bc88e869f0056414c676800b205209cc03c91171db23b546f38ee50b72517477184731d3a013c4b980431db900ae003905319da164c76f802b007e3b8c71c847101ce013c76e84f700b610c42568081101901e62cf85a7222d016e0278edd01ce006c0038593001646dc9e78d7d06d635147708759086a420a01fc02b007e3b7400d946f1afa13dc02b80070b4a3b942db8e9d0b5e002c149828d025e110c73594551dc205ec29989b8807f001c2db8e9d0b4a414c67680e312063b7c00583df007e1ecc03a402b9dbe001c8298ced001614ac02d8ee30b6e10142d2840f1d3a3b744818ee701c6468c69b802a80b7001c293801b1c9e0f648298ced0b2611c4073804f1dba015c2058ee70102203425684b3297e10c435a8ed9076a3ba414e821d0571013e00d80070b26002c05993d920ee3d4a00dc0070b26002c0bb801b1afa013c0cb81911d3a39ac0d5805b1dba01e477180eb03c61e8c3a993d91f2a33b203cc05b1dba006c6be81971d3a064473581ab000e05dc2c9800b1a7233b401f80e303c61e8c3a9807507b24af424284bd08b6379a02dc01b1afa065c74e81911cd606ac0bb800700b6115c03c807f019f3df4676407f8b26002c07181e30f4a430422b94a904e6084c76c8ed5120637ba02dc01b1afa065c74e81911cd606ac0bb80070b26002c77180eb03c61e8c3a9805b11a233b471c906e80b7016c1fc8cec80b7006c6be81971d3a064473581ab000e164c00581771dc603ac0f187a30ea6016c83740778862113c43484ac80b73b8c021c3ed1dce13dc7b1401b800e05dc2c9801b1dba010c676805b1d3a01dc735809300fe3b8c06383d91c720da4485885c818f036c0058d45018e1d5477287a512a101fe00d8edd000e13dc2028de708aa1a541d6407987e6498203bc05b0132001c2b88f3480b7010c676803b00363b7402b8177000e002c0c68e6b00b6389487685b702fa0acc0848431244d016e2db80f70366002c88c8ee319da00ec06d875b249a027c770843106d6489a024c1b300161dec3c488311ffa0cdc92240438036234476e401b8036036c03f401b82ee001c2c9805b1c4a006c69c8049205a3b8c76f83d908e21d9200dc04306fa05dc2c9800b19da348477185b71d3a006c3f3405b80860df400381770b26002c2828ee5109e33b46908ee30b6e3a740d881e300371e8c3d087530eba3514835809f257a3b9c2189356800f002c00383d900b6033c76e8079003605dc03b8431089235f402181091a7233b2084cd4501b6458a03bc05b00ee01e200dc07900b6006c2248628803701fc00d8007081e016a00dcd7d0036007c018800707b2002c067805b00f2120c25f84312512098469b82228037006ca5240799dc2033c76e805b000e002c69c83fb19da3b7c23b8078819f016c2028006818f03ac005803b1a8a1d443aa875d0f4a027c9268cad0862210a04ed1af19490206676800b219d016e771805b00fe020476e8e9d01d6001c1ec800b27b21d64407809d01661dfc77285950e7902ce21884390c5235f204ec00b01023b749ec87550f4a3a7407581771a4235f40c88e6b0356078c2ca877f1dc9020674e800b010238942828ee50b2a273a040c00707ea3b7c20687eb19d9016e771800707b2)) (q (ReplayFast.packedGroup 6 0x23c28480851c4a3e9402f805b0ed901fe023802b03620044770807f298e0f2a03bc04700223b8401584790362023c031807f20c101ce078900880b7038c6fa40478172001c6ee804f1dba01140088ee10016011c71290e919da142476f92bd0159011e0278edd000e377401593db00e633b40238d7d25e6001c6ee80f100223b8423c800b07b20ffc02d8ede80e73e943aa800700e63772027c0071bba013c71293db1f4a1d547be807319d9013e03b83d9009e0044770802b08f206c4047800b1efa33b402e80e3016639ac0e280c11dce14240678edf0a5e0d8c77b80930cba0f2c2c9901d078e17ec332870f12fd033e2848edf1efa02cc73580cf00223b8403b8f7d19da038c02e83d9009e00ac23c81b1011e002c32e90610b261fdc66b84310985033e0e2809381260a0c06c8489018f0a5c77440c187ca142476f40b399da001c6ee80111dc200ac299877480ef01dc73580930166071406780111dc200ac0038ddd0016017401e80e300ea1d3c3f181370506036424293f11dbd02ce0038ddd001638947be8ced007a038c03a874f0ef64f6a03bc02b00223b840038ddd0a661f34067404f800e37740bb818328de35f2021c17700ee46da015cee50a02013c02180b3013e00ac71c40b39dca013c058c48706cd010e0218ee4813f001c6ee8183001101fe06e80e31bea35f2021c5011dbe0044770800700863772027c5011dbe004477080071bba0f64021c50527e203a47124015892216941fd84c08023004403f8464802300446be804f1d3a001c6ee81830012005476e80450016010c21890e919da4af4084407f809e3a740d880111afa001c6ee81830012120c06e800b07f614240428e250efa170c3ae859300fe12ea008c09f08923b8c0278e9d00223b942ca847301d610c400a8edd001602cc3a7880927b212b467683d925e50046458804f1d3a027c2248ee3000e377400a8edd00160044735808b01e606ac0bc80c108e2018c075804513dd004606380b1013e112477180151dba0f6c238804f1d3a03ac04b800b038e036414185051c4a06b400840c7813e112477180151dba0f6c238804f1d3a03ac2188ee50b2a212a058c09f08923b8c00a8edd07b611c40278e9d01d610c40038ddd001612342108ee5016206c42ca81e3095a05dc0bc88091cd6265c77b8e24813f027c771804f1d3a005476e80071bba031c28085051dbe389423883db227e03a67d393da818f013c74e809f1dc603ac00a8edd00163b940d885950162078c0bb919d19da4f64059874e816302cc3cf409f809e3a7402183fb28e1013e04f8d7d0162120c224804e81830a5c36b828e816302c4771408381a63b8c67680e700ba06e4060808311c6533476a40c19dce3b8c0058ed90d822752058c0151dba002c059874f27b202c467640b3802a3b743f1877b03ca3b7c28080851dc902c6142809f802a3b740038ddd013e02c476f90e91dc60024070843903ca11c41ed817703024074735880d05c20ad2058c415013f026404480151dba001c6ee800b19da036c04f81811cd602c424583710a0214246648ee51c4a0a0c04280f103763e948048755090241ac7748a3f1dcd02c667680151dba001c6ee800b1dbe4af423f874f0fc61dec89f80c112064e2c225409f99da036c0038ddd002a3b74022800b0012120c2db809f257a042421884be813f00240038ddd002a3b740228ddf0a0210c4772809f235e021202dc49b0f0a1fb489f401580b600546be40ada16601d204ed1271cd500260038ddd00163b8c04e80b101e639ac0498059015a33b40048ed901663b9c1f686c109d228e4582826123160e5c48540b380123b640568ced013a01640038ddd016203c4712800b0bea0acc43b826104c61562004c0ad000e377405880f11c4a0acc0568ced013a01640038ddd016203cc735809301e2389400480ef1dc60384020800b0212351421884350ea63b841b5891d0ca608147728ed508e6031c74e83131dd206f430940b19dc603840038ddd0082002c0568ced01623b84870924c8163005404e40ad9f2602767718edd1aea1d7c3bb901d0016001c6ee8041022e001c6ee80f11c4a14240f28ede810b001c6ee800b0a1251d4712405b889e46dc04b836b047649e200ac0970016022400a83d907ea1034202840b1dbe33b44888ee31dce039c6a284710e9e1f8c1e28f27015a123c71285051dca031c74e80e90f6900560038ddd0016005402d85010a123b9471281bb27163e943aa8d45112d00560588015010a33b200ac0e1013a3b7c23880071bba01040058dfb00ea1de43c7874f0ea21f8c3ae83bf002a02b471285051dca02cc73581b70302347c972809f10ee055c270852f086209841858c63075a3f3450340c7800e37740c18595018d02ce76f809d01c2002c0038ddd008201d43a780ad1c4a07142828ee500c6022404b80b3091e0364074c283039502ce76f800b000e377402080e100ea1d3c03180891dd20a5c0e540ad801637ec7d2800728d6377204ec4971f2638e202dc50107b23b9404e808500b502761ec848b013a16cc29780ad01631d2477140ad800e377400584730a12389450584a90b2a12840368e9d1afa063c8db409d87b2122c2188443089e3b8c6be80e108e601b47128085056501b604480071bba002c07881bb20124e2c141877d1992) (q (ReplayFast.packedGroup 6 0x206c01740ab8e06219443587bb0e96019642880651cc5027e14f8b51055d02761cb92b281270e9c2b988bd175d024606b842e810b18ec470814d176e145c445408388521a5c2d1856900060884162861f0c221cc42a540818b6e24b203fce371a02051c6f4407d80ea199c10c822123260b0c16d83fd0bd6328a03cc12b05f501d616c807480cf2c140338ae680eb0b0c02a807500f201ee146831680f3473c10280550586464c79f8345239e015433284f700f501d68e7812100ea464c526947a80ef0b0c98b888480eb473c102919300aa36bc81693a30586209431a807505860d143329367176e27aa03ac2c300260af4136831480930ca402440738d46190c8a7406f81c21d92036c18f1479018e7648ec307be33aa02ec3a310f9016e7b98a0680a7179c00c404f828a333a024c5630d261d0a023c5cb0466085c10f82d1085a00da022c37d10f900fe263806e807b1b742f784f88037230444986891636006c38c91e110ca204440d802f007a00fa021c2d901f100f6432881101521c646c58135075629c48f5402f898e1c1a00dc01b007a00bc376803f0d123b0451a403f8d122c9201ec6891635006e344802f00362c6a017c68913a1006e38c802f23c2219440884e70d9e006a017c6890055006e7e2886510221a2438c801b06fa13ac015c1151469006e2628fc510da20bc344871900360454124918f153d006e7e2868910da20bc43287970e321a1c38d91eb283a22046c582490b42054c04c8189153d005611f91ce80234a2c43f400b84da473a004c2a9064a0d0c13082bd192a1f02003c007005633b400480111dc2002c1fd83f51dc63b749ec86850e9d001e0158ced0012006c74e80071dba01e41f48ee3090a4202003c02b19da017400480111dc2023c00383f71dd2005477180e70a0214247728e25010a06ec80590e2802b002424284bd0012121400d8e9d08aa16aa003c02b19da00240088ee1000e37740178ee3090a00f471280431afa036c00a8ddf1dca10c423c81bb010a01b43be8e6b0f1600fa021c45724c100f600484851dce23840038ddd005633b401e801b1d3a0044770808f0016070428987b51dca0a0c23c81bd045a290c76c80e51c5d00ee2e8934c805f0024469800b005633b477383ed000e377401e80e700ea1d3c3bd8753092e2384004801b1d3a4e2c65281bb1cd63b942488083199100ae20a8009801243a4004801b1d3a00ac76f8ced005e0f9477384b71dd21414113402f800e377401e803b02ee00447708edf06c6006c74e800b005e02ec6be8fe9031e0272004c0430076006c74e8177001235f40cd818f07b238e43d38f8a808700ec0bb80091afa3b8c015804501ce010a022c0111dc23b7c9f887ed0eb200ec0bb80091afa00ac0038ddd00162b4c021c07d19d900ee015803b00363a740e0800721ed00ee00d8e9d005607040f88007280900ae0088ee11dbe00ac02193f107b2012c01d404380223b841b184771b7500ee7128edf00223b840038ddd001633b401e803b00864fc201dc0071bba00ac71280f100223b8476f836308ee002c1ec8e3901623b9424d8c910ef900ae0038ddd1c4a00447708edf08ee002c0158ee300763b7421b8d7d219233b495e8045227e010e3f487ed1f4a1d6405b938a807738940158ee30862006c74e840522ed00ae21880111dc2006c74e8435086635f476e8053236e132c0bb8e6b0056039c44b402b892e001c6ee80111dc23b7c23b8063011e002c7c98ced1c7200f403a80490e9d006e005802b0362011c771809f01d616546be801b1dba013c21891b702ee078c3d1807f0056011c771859501d6027c6be801b1dba013c21891b702ee014c0578043012207340088ee1000e37741b4803b076213842ba81a100b6389408c803d1be9016e08284b4809f011c04f8d7d0086013c02e8df4809f00ac0238ee30b2a03ac0088ee108f206c404780071bba002c027901f221605dc0bc8e6b00fe011c00d8edd1dc603ac0088ee1005611e40d8808f000e3774005836900b601cc712405b808e027c6be801b1dba014c0558ef704a6466a027c047013e35f400d8edd00a6010c048804f1c4a016c03f8077018d01fe0218047013e35f476f807f25e638e203fc0111dc20d8c80e8047004e3b8a03bc369220e1bec310850f0b75016e023809f1afa006c76e805300563b8c2ca80eb03620044770800b0f4620340f181e71f2e05dc15380ab04f23b62027c283008e00ac771859501d606c4005804f1db2016c80587a31fea079a02dc00727b63772027c0071bba00ac0238ee30b2a03ac0088ee108f2013c258880d20164f6a027c0071bba03c401580471dc6165407581b100160a9c0f387a32016126a00dc043008e027c6be802b1dc616540088ee10016006c6fa40438056011c771859500223b84005804f1dbe010c76e801b080633b2027c3d9009e010c76e404f80223b841b1802b008e3b8c2ca80eb08f210cc256880d203a009a021c3d9008e027c6be802b1dc6165407581b10016103404087a3101a010c0f14047805606c40088ee1000e3774005804f1dba0114023805b07b210441fd8ced1dbe038c03a87530795016e0278edd0056004477080071bba016c6be843713461d7c3ae900b00ee021476f405b809e016c76f807f21924af202dc04700223b8401584790362) (ReplayFast.packedGroup 6 0x316291803d807a0394074865b01e626cc0628069139e000c32b863b13961ba401080e7094e178c4e940c5864e0312079c06901ce00f407480e50cb6000c387863b0042272c2e5869501e627241c2930f139a18dc1ab881481e700f4074870f21e903a603480e5139600f4074869b01e6039c10e89bf1a6e18141be89c50dee0c9480c89cd02aa1712079c06901ce26cc03480e513961ba401e89cf01e627147d880f78a4a000a079d31f007903a669b837d0d2a172c07489b3139203944e586e9013e038a074c695139203944e5803d0a4a000c4e7889d23ee34bc4e6856b01d215ec9988545241603be11085ce81d3273c07289cb00d227240018d2f139a15ac4f891f70dd2008401e86d514ba274c2e4921924162714645831f1385039e34680e281cb147c01e40c58d5a2712049cfc520921bc40a689c0807b275c8f08865018a273c4eb86e5113a087410c8221137e22f401e89b310f2024c4e48079874e01e41dd403d9cbe15d4095827f05a600f496783fc812726fc44e88791392143404940c593ae273c01080c5139201a44f8868b0dda0e0c90990911f7627344e9857b0b92135c37d8f9f043a08849c38cc310ae30ca071c21d137d03164eb8021139e01a407180031e2a0e7c06289d281c747844318f5f143650244e640c5a3c221b441788870afe1b0c4e64063840e018a034c06915ea00241988ace80d301a43568b3e801301a459f86ad00d22cfc28f8069167e0c0c7e78af500d22cfc37c830305820024598891f01c61c5c2928b0513aa0774416902d0cc21e04062834b01022562071c111163e2bd40348b3f06060024598891f0e4627540ee84231652038c07f830c81c70b0496692150a0a4ee206ec2c1062a22d49c7820524fe05ac02a887e80d31c0403480dd15ea004c28e8b1f01c62b3c07380e51651039e0048b31103a162a072c33912ba2b8a071c0dd15ea004c28e8b1f123e0b0437f9405029a509408881211676073c59440dd8e02002459883430e6a0cc456782c1016e21b441780dd13aa07741978ae3240a2ca426b92cd261e19bc64540dd8e0201a2023cdab008d01b60df806c81370f6c04d40db822a1e4206cc36d0765033e32485f080ef0c9403b40c78baa08da006c6af001903064c2802081771a6441540b98ade111a01ac03506f502ce3458fca80ef1a3413340178ba209f2004c9d5002e148c00440698012275200bc0170a462cfa00bc01700d22c7c53c8af506622b3c2be904316524d1c1978ae280d3005c53c8af50662503c5674017802e2b3c53c8130802f01a400b851b163e0c0c59f80770aa62ca453c8af5065e05a45714077816e219453c8af51576247c1218bad166d01a653c8af5002e2aec192851b163e2c4c42d855f06061eb459f4017843a0c0c59f814d0a362c7c59b8017082e2c4a00bca7915ea086c19781a715c5002659f8a390dda01a458f81150ac23b0400b91e116522194408941506fa002459b8d8f07162aec2888b1280d32cfc03b8b37014e0b040348125025a247c26786ff01a101de59f8077209201740424077843a2aec10c82210dca28e448f886700922c4c34d83a705e2024a034c017163e28e459b80a7280a02dc57a886510de075419387d7065e0d2457182a5239e35fca30873f20c62aec59485570485005e3768a39022a158476091e116522194436886f10221e1c3eb941506fa002459b80a70712363c1c7940515ea075419383490d3a0542004ca390ac2087443e8c3b07aa1f2c42d400381760b040018303002e00245808b050df2089458188f524b2049c0908cb102224bd457d89c700262b9c29184d715fe2bf40ee842280cf0b0417b82f9040601dc53d40098006005c28f801315ce02cc47a8221043a08645568325018236bc004863b00d217cc582806726be2bfc01080b90c2e2be4350845c801323d410c8017044203046d7801315ce087455680030a3e2bec6128af90abe2c14004948c8183000c18180bb80262602059c0030dd208d200bc01700d22c043448b0480d30874556868d1609005e5158069002e2bec28f800280d3004c4c98ae6802f004c5738a2b0f521f441938003066201a4561821d0166004c573800303f2005c18186548007000c0098ae723a25232001cb0700262b9c05d8b0100062be43478fd116061744556832504160b041dc86fd0abe15543718afb09a22bf205dcb0700262b9c0678b07043a2ab4376801315ce02ac582400380262c1c05d8a2b0182031c824886b0e96219c5568ae70dca2c140338e630d1a255c03986a10aae2c0c0018afc818f2b9c0678b0681832b9c05d8a2b064e031c57f821d01822c0205dc0c715fe2b9c05d821d1602030418f91d115a902ee5738aad064a031c57f8b0700ce030458080bb019f053432a40bb960a1a3437688f524a2453c05d84970d422b5473f845d0199031e2c98aff160e2b9c47788f3138e07740638a2b03f20c9c00b8309029a41247248c7d10da1ca4417815b0fa61afc32040c7960e2b9c57f81dd23c20cbc4368ad5105e48140aa8afc8183004c58385db11162c1434493890a362bec2a9856115fa28ac05d816915a902ee1978ae68173129451040ada09221ac3a5888700e644f440c80ac816f053482440238ece008c88740b38e5e0c0c058c529023e2112056c1bd08e60a242b6402f9022))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc4326870310d61d2c5c784a3243a1b2204cc0a50066026c02680e116861fd4376809881c3176c37880990fea082a04cc57b014e02641488d148133156c34785750c9a0e1c250870310ca21b4401882f08824db404c81cd25a1029601981ef155e0064053809b0e0202862ba8124813701340f7802101362c6498080a1177e30847ad864d10ca20d440884e50da21782050c1ef01362c6402693010042176c3478f9d0415026e02685db0416026c1c4874d0da219348248865106a178204dc1ef1612026c02fc64d00bd026e02685db0415017e34783872092219441a824c809b0064019804d0a3a0394824886513062ac48e8845e809b00640f780a7006601346038b5d0a3a300c8f0859b0d32211c602857f007e1b7c551404d8a3a01341ec803300be07bc557923f03de029c00c91e110ca218c436881b1ebe20bc1988bc1129a253c04d8bbd0afe1f7c6888383240a221c35581b503bd026e423859a80bf07bc0198aaf03de017c198889480bf017c01080e52711017e02681ef014e039434c85d12092017c01f923e80bf0c7c1988b9d12ba2ef2026c1ef06622efa019c03314220132019c04d0d2200cc02f814d016e219441a8575025617941be822880bf00cc02682610e020c2472f403380be00cc5148033065e289a02fc05f014e0534376804d0d22439c2df8f7080bf013413085db0e02464c28e8e5f00e20c249998399075210fc642404d84c2176c02f86ff0ace017c019804d064a28a4380805f009a0c9439a814d0bb6457407d404d829a013202fc0190bb601a432481ef00be0c9407d405f8c9201360108691271101062bb869724aa11ac0528118806705dc13085db06521a44053814d28223f445ad90490aba1a4443288350bbe16fc0108737165e418c4d84027804e04b428d81f8804f03441848027025a034428d811e804f009c098812d0a3a03440198b01014e191a019c51d0a3635cc096826109863ad40198eb103fe18547574033806640b4163403386d242ba013c0d10a3a04b428d830903f2047c6e681311ae6017c75880331d660d8c020826109863ad4070843501421d7c80e8027009643ba019c0d1025a146c08f81f9061204c402f8eb11ae6147427080f1009a00cc6d8876f1d5e026c75a404d81a21474096851b01e2047c0fc83090262017c7588d73099e138402684f91d5e026c2228eb4809b444448e92e71ef6013406a825721de3452078c309023a444450c405f825a146c0fc851d04c21424280805f012e16cc1db887b02e2047202fd11f1d66385c75b81bb1b9a03c402f8d7300823ad40708f39086a02843af900b067a04f2098c12d0c520344184851b025a1474068919d03f246dc08f8131271e3452098c2c7223e0d2a096c51d002604b2097c7fb123504b62ba851f0a36049639a8d08823f042405389ba82370a8c01e4119812e07a208bc67f1f361a0a068c6990dfe133c160821b270e21ec2ec85d7022e146c08c80d1027e0b3424e82ff24fe27cc3404117899e4e1c10d8699022d046626793870bae0b0443d86990dfe046409f8ed70a3a0d6493f82fe8233133c9c3821b0d32005a068c0d10cda459208bc125002d04261e8835c820b0184a1b410180d2524445640f383f203cc00140fd81fe0634a5240e9955e0aa457440e781ce03a2079d491081103a64da89d903b2277a073c11b16c62902071d1211149024e94f84d480db01b40c78898810b1b9c87e403d81d2275c049810100d203cc4e780e7007a274434480e3010a1b9c34b8605138a21d41828fa1104216fc366837d0b1e27342c4833101f903a604980e900d1024e08080f3139e038c0738577007a27440348689113a00842a8812b139a357c16d84d11c1e147c41c89d710d6024a080c069007a274432489d70c9603da07ec9c125ea272a079c51b1396039c03480e30d2e4ad49af89c513ae03a42a989cd02d20cbc4e140e7939203cc35680e681e701a44e289c901ce038c042803d13a21b9c08089cf0ab618e44f88855020a03f44df8e5f0d8e3d5c4e586a10d4618ec079866913a503f6071889d0476175c07e810785824712082c9c5060603f2080c9c90a46039e01e89d100d21a2407180850dce275c324904910ca219c41a884927a6153c2af89cd13961344707824e81c701a407386ad138a038c07ec3311381038e03480fd007a274434489b3010a038c4e594470fa252444e280e7113a0c0c66c83f1137d039e01e89d10d12038c4a5808501ce275a07ec03d13a201a4071894b1396021407489d70a5603ce2ee800281d300f44e88689010a039e324938881c726cc042803d13a2147400180e30c9a1bb403486891032146c4e740e393ae147400989c5136600f44e880690d12000c3738fb10a52273a062c68900d1021604280c50a3a272a062c0e301ce03144eb40e7807a2744072c64900d1038e01e89d1018a275c3768e55018a275c01e89d103de038c4df8325064227142f389c281c703144eb803d13a207bc042889d23a2270c18f8323138a26cc18085850475031629280858026271418f89c3064a47444df403d81ce00f400989c5064a038a01ec03d0a3603a44e580e51392157c03480c513ae1ba410e80e71122000c042935481d3004c073c5210079039601e89cb018a0394374918f139a154c424886523c2275a072c0e700d1) (ReplayFast.packedGroup 6 0x44614005800a005c4928041001e011c28f8b18808f26640508975064e022c0478089098e1f540ea88b2801f148c49240058002028400288cb0662231c007804712490016050800506460c9c8e8895e800b157400b80a10116023c044800512e2353c411879d030e075c45340058142005c492808b011e472c3ca8fbf025a353c0028047843a0c0c5b24017802e02844754017802e0cbc8e88968802f005c02091cb065e1e64402879d0aba0c9c4928001010e023c044843d00ce011c8e8833112ce250c2e582d50175011e4b080471315019e3738e608083474400740178d322494486872f2911003e00080a111920cbc4654001924a02842918000800b0cc44aa4001801e000437c92590606049c0334001801e0b0c05e82db0a3e1c3400780bd0146057c0208017000a00040fb82c305b6058c31a8087016a02fc0ca805100d603548af80ae81ab0b0c12e8d7f16e61a544038d36817f023c0448d531aee051419888a2816b0b0c16d8163010e4b7c46680b5055a1dbc2d989f9218a038c07b40b585864b7c02880cc8003003c05e80a3058618d40028087011200040c78051016a4b7c06640b581120004861808f011a36e46f18dd31976096c0a482b7016a379205ec00f0146057c1618041002e049c9d1817f0dee02f448681dd113502f6043808f011202346b88d7704ba4b7c49140a3916a003a020c95d001d005e007801712ba25c200bc975001e022c04780890aa20b0c6a7857f103e206c40288290a3e25bc18b82cf0b2e204c0b1849706fa01044b6843d12ed003e00b8303002e003c045808f0112364c06a8e88801f003c00bc0170145003e05e800f093a1be4043808b0112496409083030582358c96f88cd1afd02f6007849d0116023400b80a3060639ca051c0fb12bd005e19788e4801f005c00780bf014602f406ac19124b1028e05f80a3017902fe1989064817b251c19789428147022404683031b05005e00780050cf2326c33d8017014602f4292934d12320edc77a40bd8ce606543ff40a3800a19e400b80a3011236a46d281330d720af46c640178e56005a05ac89f114e0aa445d40a58d4601a200bc67b0ce6001433c800f024a02940ca818f1a821c9c1b280170b2a1c4c7974017802e04ca052c00f0dee0014092867b0cf202240518da70b2a35ec0df8ea709c60842051c4830a4a130200bc70f1159003e00b8679002e001404580890ce619ec0078d6b1d36350474a83651d061ae4099400f802e001464d80a3001e0a6415b400f814a350400780bf017a022c0448d5d1ade35b46b091370bfe1f3a052cd410116022438a8d628147005c33d8673000a022c0518e9902660d9474086b71d2e022c38a8e8a8147005c33d8005024a04cc2ca84a5014a028c4b6857f0b5a25c2052c92f0b5a15fc49940a3811202340524017802e02340458e7b1a6a00146a082bd1cea03c473840178116023473b8d35000a19d400b8d411cea1c84045808d06ca39c43878e790d8204ca00bcd350116023433593611cca04942ca8d411ce9001604781190112001400b810d1b45005e08980d5002e474400281191ace05d4051808f0112368437b80b50a32149426d8fd5275a4a746bb8d9f0b2a049205ac08f0112359c0ba8d53011a361442f80b5017e023c04485fb0c5638a46c0411381aa046400285770d3e119c9ad840509810436051811281ab005c8e880050232028c044808f011a36146b380d51faa043491b811d0cee3fb208ec08f0112047208cc0a323a2005c0028131023e04d408c82bb2581046608c8d34826b0a74869411f800a028c08f41318dee474400b8679026a04c491b84e31d8d04d633c8005010e1d8c09a857708ba04dc01481a4826f11743b18005010e06fc0ae82ad00aa00da09ac0a323a2005c08c81318146001404580891ad61cac6b740a3802e001404580890146071c0e181c91ace35440cf81a31ab635242d98d650a4a40b42228c990fd635a2051c01723a2001444486f71ace3f5491b853f00621b8c2c88089011e035c24a84910ba2028c48c411f811202346c4872b1b0d04766d181138e563682051cd9b047a360200bc847010e028c55f4005800a02a400b8113023a04940478089025a200409b411d800a47d2089c97702660cc44ad82c923e5005e00280170ad604740898977108e04c2089c847022602a408f84a50269047e045808f011a3a4c73a827704de19e49878e811d321adc74587111d2d04766a090d48227021c4af80a301f70ce44a340a3a4b204841864017908e0492002c0fb0e42047408f816102ca028c00b867d0d0609540028112823f02a40478089023e04940968801026604de21e896d026b0cbc4b0413392ee04c61978968825b04b44b8832f12c904b67df808b011e353a092c975065e2b7208fc11d01f61c840518163002e08ca08ec0fb093a028c08e854302261c247cf411d8152474424e811982ea16cc37b90ab0a3225ac06a84e281f7065468440f18d7201a2070c3df0005029603b931919b1028635689248133021c04480a9043a05343809425280a0c040908d970c62197a004c009167a1be418182c1110a0bda004d1d11572026405b88650f760b0418a824510a2002204dc1dd240902662f38af2809b1c0400c804d01360284053404d814a1a3c0198019009a07bc04c8b4916de)) (q (ReplayFast.packedGroup 6 0x2dc43287bb0b7a016407691cf048a021438c80c304ca496c59440c38dea149c36d4085815a029c05b886501da02148158b8c815b01a407b80e7164a16f4412821d15661a34518890107b21bb437280ed06822c9c3218f23018602b2073c06901ee1bb437280ed01f6039c10e805315da2acc05587c100ba223207dc069164a1bb410e8aed15662b1c0a680aa81ef1bb400180590026193c0788bc9175208740558b4681e3000c32780130dda039c10e8aed01562aca076c0ed164a03c407b8b2a81e303c40768b65014e28c4193832901e20c048e88b6081ef03dc5768327146103de07880ed060e2d92078ca3106462b6a076ca31043a0ca4559408f86025014a128687253203b43439299042a509404740ed985a01aa073c2dd014e038e1988af081bb03b40ed859c81b3147402c40d7a856518a06ac7ed0119032e128939321a503262b5869f015210941ca846881330a240768098818f131c2bf87db0c6d030e43383c2817f155c42440bda15a20da05dc04b19b9013e01e804f000502e60fe88ae816b1a247e840b18afe214a027c12f054610241f683e1009e32e2057c68b233d00060008104815b000405640a380024d22050c00129e502660009088811b00043b8408180021db2038c0011fc10166001800981020b6402580710102016404682c10026002404c8de7114a446c10e85c9057a20ec44880a30e4e16e405040a38b6202869bc88ce8133020418186950cce023402c80710096002434a87250e421a1c04083030dfe004c45280c70b4a16dc4bd80c30146018c8d28489111602649d7912f0dba16fc15094fb097a0ac48e780b9015e1edc726871f27110266175811a80130164040830300e21bfc025808d0582002411082190cca22942d28de71dae17b48e2937901420bfa004c6ff05820024101820926f20bfa004c08100e2012c02c808d0606198c45285af0b6e02c41118bff00c6004c6f3897b0d0e02bc34b8081060601c404c80132092219441a851b016a002441e818b14fd02d60408303002601c428d80990aca1edc05a40af815e00f205ad3890c7a1182058c08100e2012c02c808d0606198c14388a4815f004c623888b1bd2052c68040a38c6618bc17586ba80e302041818059011a0b0429680d1259e004c296807103f2012c16c8cb7098622940a785eb015d020602c808d0026012c4ac80a301020d2a051c0b1016a02c402c808d0096148c05140b19f9e02c402a8059011a012c4ac82c10dfe02ec01184c3066a4d6c96f823a80471bfc1608022817720b419a84c28163004ca4880b1016b012c02c808d12b21a546f340b1811a016402589590b6a02c4051c6671116025678e8c171e49016616080b5012a02ec177898901a2016405140bb9f9e02d404a82c1017a0bcc05d40bd85820bf404a80b505820bbc05dd0ad10b902d604a82c10b964de2057c10901ce00cc4dd40a19d3e08f204ac6ff012a02842f782c105fe49d406487fc8143016405080a381b2443a050c2c101a2262204ac0590582025489c80950142023406880590606088c33380c6812b17bc04685f5275e08e431785f70146025404b80cb2285028e2f787fc81430b048fd4099829a37c2046c08d06ea041a047c2c11945023637f82c10a1213f417f808d07ae035c107408d85821424a51862528cd022e4a285c90445022631094a2810f109c14a407796160e2c58b4053a4b62aca023cb67158d010613a87f0802f16043548586801f15740e885830b31001637681d10b06412a000c001000a21940074005802e1eec0028089011a01a403b88d8802f4744472832f000b0004002800f9f8a1bb4000400591d6219441a87970f76206c002800f0116023c0098017133a47046a78040802f00044d58019284a014c4b480870112023400b8031042a0d340a0893d064209a200bc00113560064a028111284a021c0458089044632bc00b871b0e321a3c0c4898f01322352007c8631ebe219440d886700021b94043808d001e004c10e893d008e267430f8e0b131e0a7c46a80678482014629888cc808f0b0c045808f23824164020c9950a4e2692007c96910ca206c3e387bb0116023c044808d043a24f4190831104d21b4c38c86930a76263c106899c800b23ac00280010032244c10e80010032003c49c89a910ca206c045808f008224cc8e08931008e24bc8a687331a9e24da023c08f0116219440d91c11262200c6949217126d01064318f5f10ca200c020892f1a5236b449b40418b96000439d8569045e1a84150925d02d2479c0e9400f8002006443288030f76219c0478089011a1a34134891306520c8446188e502e60b0c486843d20b223ec0aa8904800b23ac4328835000a1a24007801780020534043808b011e0224a1283010582501410a883d0bbe24642df86fd0dc6005c7448d9303221b8200bc6fd26ba0ddc01b400f8bb600040458089011a014ca128301280a1fc46c18e7325b206447ed4005810e2eb44894001814223ac00b800500020cc44944001800a005c49280010a4624da000c005002e0b0449283030df2227c00781d500020284043808b011e02242c991cb03f21e547598d731f7e4b7c6a7832f126624ac06e80510595005e00b833111bd005e002892500020284043808b0df201a415482bd06060b0473e82f905ee466c06e8ef6801f) (q (ReplayFast.packedGroup 6 0x3c0c32f80390f621fb4615814d1e0602dc435874b019e3c1417386191dfd00e605b8865106a331416e8230806700740048019016e219441a814d0bb61c0449f85e716b25094180843f04461fc403580910cbe2e5c41e80390742034c1728392803b00cc00480190bb61ccc18082c106aa509c21f82f520f622e2004c009017600ca004caab065e2aa405d8009015a0082004c0bb009a02dc43787d710da20bc2ed8033016602f43478689013602fc2bc8671003a24ec7f98fd323b611cc0de8009013102fe05d80bd0d1200cc5c7409b817a1a2405d8033171e02f42ed801d017a02fc00680bb009a451c05b886d105e219440d8811013613cc2bb8383240a15fc24b81cd12820cac57540bf81764c5402640bd817601340a680b3271102ee2908048816702b405d8b5f0e0202cc05b8865029a260c27d80490f6e1a5c2908d4c817729f4059814d016e219441a871b0bbe16fc16092cd001a0124368881b015a1c7438088b502a614dc29080330e6a45742bf8b1913062dea059c5db0e020c245b280e503de02b427d841716bd02b628e804881531a3c53a40a7843a2ae204ec385000501d6009805900ea228204ac013019208ea049c329225900261ec8008810b02a400980c9272e308a041d38f01fa22d203ec27f0091016e61f841301661204145805a80930164024407984b60c5202fc7351a61014e00185f9152a02542e685c922e1012602f806500a601242fa8c7f044236ac10c88bd043a004c380806901061bb43818867010a2d04520807900fa1eda03cc21d04321b941e1833916ba01e45a740858dda1c0c4328867043a17d463f85cb0dca1a3453e8a29078602fc57483530019020e02f806500d2020c37680aa8107017c0248701043a2a9c19c807d15510126032805300be1a542e58dab0026000c69b8bfd27760df4466821d0dda1c0c435874b10ca200c43386950b961b94034885b01062aac5748049087628a42aa82410019020e03486ed01090196001864f00d1014e041806500be1c04056809300a61992049c2210d2a379c049405380be02b434a8de700be36ac110821900a602742fa8065014e000a056c05f0106019410c82211b561c0400184c30126186c2fa8665013a029e0258958813b1a5430c87f28127000c69b91130175020e02f821d1b561bb438188651022019400982bd0106024c5238f0881271c0402f821d1b560884162821901161992041c701043a088416280a7013a020c04940a79216143403e8c24813b172c10086650d620032049cecb001900fe558803f156902160558331154d01de30f8e0a80cb1c041fe405f80ca07bc38080a700061934009904910ca20d402f8309049e334c347859a80bf000c032864d2092219440881ef014e004c02f8b090ee600344ae859a80df1a2445b40659596004c071405b8ab630fc4cd80dd036201c2029c695065a035a023c37f135d003605685250019010e292805880531914001400d801a016c042400d801a00a410e8b248053003402d805300862cac05b886b0e9621943dd814d00522bb4197832510b6099412291cf164a01945f64029801a016c029804300b2011c15e8b2b016e21ac3a588650f76053434b8f751a9a4a6429e84b9164a172c10c88cd12162e8c0148efb0b721ee44fe80651429010e5c48935175900362ed8b2b016e219441a814d00b6011c02c800d0b8233147e885e100de1a1c174837d079a3532006c05b0582011c59580b710ca0534021899f19021bf42e886e300de1a6410d84d3042a319c4c18c550aee3534054800d017a245c06581ea80df016c60a88650f76014c5c6832f0d220c9494a8bec80872cac376805907b2016c02380b710de1f5c435874b10ca1eec0a681770d123dbc02180531de61b243538ab3007a2bb4971832500de09aa021cb2b016e219441a814d0d121bb47b7837d008e024c021807680b7016c04e85c11656006405a80b710ca20d40a685db1fa21784348837d171a0c0402380f905d10276595805b0032176c59380911656016c00c86fd120e05343768047115650145028b170e5a2c2a048c6fd0acd016e02d80910bce2b6a048c09100d22cac321809c8123024404ecb2500262c9c10c865881232cac824886b0e9601a4592801300b6011c0b98dab0d462b6c5918221082603340438b0a80b7004c5958047164a0874185805b209221940b98dab0122021c02386e504fe242c0108301013a212419c8b470d1a2f2a04ec321156502465928b2b008e0874185805b209221ac3a5886502e61a54048809d04fe00840618321170e2e345bc8ecf1715030e372885b109102462e58695022e4974048833280b7172c34a887d00260e7c1cb811700b6096492e404381521a5c2ef85e50b7e0df406580430b19014e0298b28808f011c5958525015b004c02c8085958e0cc45764047818602b404280ed00d22acc34687ad008d030e0348737111a149c02c80f1158d02b607b80c301ce1a240428bed065e02b2061c0f701da1eb4061888d0a4e0162073c0f700b2030c10e80ed01ce1eb4293871e81cf08740428beb01ce03de10e80f68187087406180f7814e2c92061c21d010a1b9405b886501862fac54c88712806039e197808f1825030e0618085065e2b6a061c05901da02b43d6851d004102b6344808f182902168e880ad014e) (ReplayFast.packedGroup 6 0x141e9407d800a101a03bc00501bd01ce0028c4680e3001454e406f800a2a4a035c00518b9019e0028a3a80cb0014529405d800a2cca02dc005124101460028b84809b00145c84049800a2daa023c005169901160028bd2807f00145724039800a2c5201ac005157900ce0028af6805f0014568401b800a2c8200cc00518ed005e998800c80231344006400f8a3a19945fe4009879e174433491e5124e1b6431140078d2e0a6c19d80cc800b001c10e8007001200bc2c980050022005c0068155118a003c82488631ebe01da00bc017005e15fc2a88011000a001c004830b23c20e0c15f886510da125c23a86a1052e206c417920501d606bc64e8419012e14d429c84cd02ae1e3c04088fd065622fa00bc02f103a0022008c009061600bc00891e110ca218c436881110363d7c4178017001a18dc6de8d111d1e0e0c3ef92050f1e06d423d8433052e03ac47b8080802f001c0028009002e231402482210586172c0238397079200d200bc2411b560142008c0070012464c008800d00ce00140568a2e802300241618049000a001c017857f002228bc02e90490b0e219c350905908323272008c007005e01f45848069094a0e0a002c00510b600143438007001200bc2c9800f20920044001851d073e01a434685cb007e1f0c0064011805e001c007904910c63d7c0348a1b0021003e43e839f00c9001601786ed2572003c0bb8007001200bc1938329186a235c024851d1e2a37b42f380a71fb201a40028a25002e484c03984ab067a01c2007c6ed005e0064193832911ae2abc8f0886510d621b440888410f0e20bc007801b02ee37b4194804907b2001c10c80090586088446d8c35005e157401e85e703ae190408a9417144a022c24c84e702a20df41c68381014e1b443b0887d014208ac306401ba3c221b4417886b0e960124003802f00ba00f402d8068803300bc2ae9090800f00bc0038019161e156c00d8a3500662adc0a08038806700cc00482c3042a086c50082ec8067001c00c801b146a2c3c004802f0dca412443288790065006e004801b12ba003200dd1e110da20bc0038019161e00bc2bf8c3f00d10066017800723c221944368811103620bc034801b146a1a5c022800d1436031c00c4045800e006c51a8009005e164c0aa401b800e4784432801b001200bc37294790067474455b40198032000a00dc00900d247444604011a8120032004c0ad005e164c00380210066011448a8a3515be2c6c3768fc510ca0044034801b063e0c845788ab700124a5c0068095010a0d3c97f401b805e164c010801a8023001c587802f0dda3f14436882f10d61d2c0248069112602bc2528c3f064244f41c1857b156e2cd400682150df60f3c2b5933109ae086c2a68519002232a2022c02f0b26008410e806b15b22aa4022806b005e2b648f0886d105e218c7af8865103620444738033009a1c6c037802f23c221b4417886b0e960864110804915ae01a42528c3f227a0e0c2bd809115c101ae019804d043a01ac38d83211562023c557806923c221b4417886b0e9608641108049005e129461f913d070615ec0538091801a4cc432c856b0021023e01791e110da20bc4318f5f10ca206c408821d11b601be34d80c700ee0032035c06b043a00bc2c9802110b64242035c6ed043a0124017859300421a6c1cf887d0e0a4124034820d0d1a172c01f800c809b08740178593004228bc6198a23008b01340224033800e05dc0198c330646087456f4033805e164c010800700662b7c10e9091155201363468068806701a401780070066013458d8049043a1bb478a821910b619640a68818809b00bc2c98021009a006e00d9090809b00bc019859300420114345804d1e2a0122022d389008a1ce2019c02f0b2600840038033166a029c376841e806700bc00386ef0c862064345868d009a00cc58d821d156101360038b0f043a216a019c6ef0c861c0c432881b003605dc0178049073e1f2c085800c805f001c01780bb165a0874019814d00d22ad43768007165a02ac5774033805e02ec5778331159100be024800700d202ec596821d0442086455a868d005e00cc519824b00730ca48484033809201a405d8007165a087455a868d04320884487890900fa008458c909123c20c844328add1036179c2e58ac90cb22cbc443807324260cf419f82ab08e60e9449188b501460f249d28153098e4d02017cab50d1a243c0038b2d0a3a3c540108b2f2122484c1948321092e28cc56e833b1245006628e8b1a800f00bc00c800701a200ca017c02f0066176c3808027000d00ce00391d1007200cc00c802f0b3500e600391d1007201340198019065e2baa026cad90073039420b4033829a00cc20b8039009a00bc56b404da7c2001a01cc0390066001c34c804d016e219441a814d280a0444035808f0bbd01ae05b886510224b1a026c54f2386008201cc033016e219441a814d0152001c34c9299005e0cbc0038c0b016a3024160821b003900ce017806f016e219441a814d000e00cc160821b042a177c2df82808067001c10a82c104362802017c007042a001c0f7814d016e219441a869f2532086c1608ca30b7e03142ef401d842a36d2004c551005d001e0198689003a002400c80b710ca20d40a682dd0bb61c04a128301284e088c3f88cc50bca001c0fd82090172)))) (q (q (ReplayFast.packedGroup 6 0xc05f80bd1a321c4c4bf400380023474001871312fe349a005c00106fa02ec06280e11e8213bc389814922ba26340074009800200f402582c300b218d428f8005000e020c0b7800923fe02f405d8d048013000416186f70a3e464c856890b1311001616180050112001c02c88250075001600082c3002e1bdc8be919300120b6467b80070a46012c02c80130c6a0f5c8b892e9272a001401e40098002005c16c80070a460b0c02c80130c6a136c08781630012121424980150021002600080170dee00c4161917d2326007c4d682d909b60f5c31385c9011609840058019239e000400980070a460b0c02c863509b60b64087816303f200340258d7f098610c4a48809700d200f405c800900562c6a00cc0010026001c29182c300b218d426d810f02c6004200bc0010586464c9c786f722fa13f463480ff062d001e00082c30e2a4e3c02a870b2326005c00380190dc6174c03d40078002005c32b871505864e3c38580070e1e464c3c186e3003a1c9c02091ce802f000438a938f0e1e464c00b801b18ca007602a81931f6a040a00dc00105861c2c37185eb0cc1005e00b866080331b742788c1c802f00041618715271e0154385870f0be617ac39386e309da3072003c0010a3e020a000c00d00010016151812f0f721b0403440018002001c18082c1284a50140028f9123f500160028017024e04840008019005a36ac7e04019800e0c040028a4d0045005e00394050003006c01f8001000b001401791d1003100160038099043a0014160830100d21bfc00b82250121006e19c802e80330ce401f4017a84a0062003c01b000e019c0198071011e22d40a9800700de005c374818500790066160801c800f00cc003832f007d005e0348689000a0874042401183f20402007cceb1d86038476440099bb2376c35b8dca8003001c0048035001a003c04880110bce01a405380130032006c03380010dd2005a000c0610d1a1bcc161806f001a006c033802f0dd2511c4ab822b213621d42f1883f10aa06f416f882108e61b1418b91cf0556054c1228001011a20243f68021109a182426480c880431a3436282ab08e61ba42e08005053e00e406582951a2202ba00cc00d001e0044034868d0122179c05386f3002601bc00d805b00ce00bc374944721361f2441f81bd067a1ef48e782451ea20aac00b85e30c16183c23985c701aa032200bc63b288634dc2e5869506fa0e7c04f8038802301a400782c32326005c37480110d1a01dc02485cb04420b3c1988ca3008d005e006801a802301cc040809100de1f243a580a500661b141989443175a00ba007c00f239e0b0c34a822104ba09c2007c077001a31d416186fb0ba21b8c04d800f007a1484008805d00de019c2bf809300790046032805101b60132007c077001a31d403780591116004c412808100e63d843e486a10e961b14034400d8a3e0034002851d001e02e4034400f9422003c006851d0a3e0364009866700e60af41fe8f08801f003428f80270a36017a006c51f0a3a03641fe851d0a3e003428d907100fa29da006c51f09ea147406c800d0d360e9c0078d2d184a4f1400883fd1e4a3c7402980031a723cb2008c00d001e0e9c28e91b90a3e00a2007c5eb05ae00343cd851f00aa087410c808b001d003628f8a110256147406c851b098601f418481f9012a3ad2004c0350652019a003c0090d2a001a004c007001222d40b1800d010e27ea006c01300210026008934f001a002400d8553000e01a402e8039094a00da008c017013a00cc0088331008a4744039800d0012006c2a986e90f82005a008c2c9062e0b2400c91c5002100660b1929901de001a008c163253223340034009a532001c1108c7f073a0864491400780ea00440048007002e001434886e723a201cc04e87be8023001c03a8602801300848e8806b01820042003c0090d2e22d494c815f0586004c03c88ff000d002603a91d10bce2d941fe851d0142028c00c80390a3a002400d4019800a024401c80ab1632006425280b080130b0c2e886fb0dc6002404d40ab81560012050c5e716ca0ff428e80050142006c01c80090157510c40b4009800a002431d881680eb148403a404197fe0102053c6a30121028e05482c306b60c6a04ec325006500de2bf8fc90daa0df4066809c802302a400881290aea02a40538fb50246476200bd1d100690036054919301421c9c00b8f450142169c0064017814200dc00b80ad016a02cc24a88a8806f096c18c40178142029c7da80ab03421d0447880370636005c05180b30cf6140c9ae40ab814202ac05a81c321ad02ae050831d1e8a0032053c0a7015602ca066d2b3012102d605480a1016900a6014888b0b920242014c02900d101ae2a8855500d5032e1ec84ac81930f641df400387b6000a063c3e1000503161f4800281870f9400140bf87ce000a05ec3dd000502ee1f580028173192c00140b78a5e1642006c547001902d62a4800c8167152c00640af88520032056c42b001902ae216800c8153059c00640a789ba0032051c4df001902862b5800c8137135c00640998d324a62038c115007901be038851b00dd01c60338561003501be038806f00421474009873512f9018e0318002812f0a8c6758a171af100160028b38812b00140844091800a2cf2047c00507dd021600287ee8103) (ReplayFast.packedGroup 3 0x22d475392e900da49c40af80a9016e03d428c802500d21b64074851500fd003e00086f70a3e0b0c007400b8002004c00380050a3e0b0c02c8635009600f4291800900061bdc00580111a2d002e0008013000e001416180590c6a012c01e85230012000c412830b002a005c0058cef199a1804389915d131a338c17187ab03ba2b2200bc001002a031c0098007000a147c16180590c6a012c01e85230012000c37b80111a2500560008013000e001428f82c300b218d4025803d0a46002400186f71a1e0046389915d001f0eb411091748017000437b82c3215a148c8c98013098615dc22b892d059e269a001c00b0002)) (q (ReplayFast.packedGroup 2 0x400385230012000c0028013009603ca004c0010a46130a001c001000a001c161801300b218d4025803d0a460024001800b002a003c008898d1c96030c915401580020024389915c8023000416180110bae1362008d1d100120b6400080070a46003c69b80090096001437b803d058601640098635009e) (q (ReplayFast.packedGroup 1 0x1400382c3002601642918635009607e4a48800b0e26018c007804f00ae0032007c45508a61c9a006c00d00f5002e006800305864e3c02a807a8013) (ReplayFast.packedGroup 0 0x4356800300860002001cabf0002149400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34317 : (runProg 6 (evenMask 217) (s34317,get4 s34317 0) p34317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h72 h76 h82 h84 h90 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34317 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z4836 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1852 108),Z5596,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2623,Z7161,Z2623,Z2623⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3880,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1126 u94 94),Z4991,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5829 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7348,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4157 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1421 90),(R (R Z5132 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6837,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3071,(R Z7647 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z657,Z4490,Z657,Z657⟩,⟨Z1717,Z5269,Z1717,Z1717⟩,⟨(R u63 Z2409 63),Z6965,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z4901 u76 76) u120 120),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1899,Z5656,Z1899,Z1899⟩,⟨Z2651,Z7200,Z2651,Z2651⟩⟩,⟨⟨Z270,(R Z3990 u76 76),Z270,Z270⟩,⟨(R u71 Z1171 71),(R Z5039 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z6721 u28 28),Z2041,Z2041⟩,⟨Z2825,Z7418,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4181 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1509 62),(R (R Z5155 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6869,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3201 126),(R Z7749 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4654,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1751,Z5423,Z1751,Z1751⟩,⟨Z2482,Z7024,Z2482,Z2482⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z4924,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1950,(R Z5695 u120 120),Z1950,Z1950⟩,⟨Z2669,(R Z7255 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4050 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5089 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6746,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z2897,Z7465,Z2897,Z2897⟩⟩,⟨⟨(R u107 Z538 107),Z4314,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u31 Z1574 31),Z5209,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,⟨Z3322,Z7825,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z5459,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z4961,Z1076,Z1076⟩,⟨Z1971,(R Z5750 u120 120),Z1971,Z1971⟩,⟨(R (R Z2715 u84 84) u120 120),Z7290,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4132 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1355,(R (R Z5110 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2136,(R Z6783 u28 28),Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,Z4379,Z629,Z629⟩,⟨(R u1 Z1666 1),Z5239,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z6921,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3376⟩,⟨⟨Z779,(R Z4778 u76 76),Z779,Z779⟩,⟨Z1824,Z5535,Z1824,Z1824⟩,⟨(R Z2584 u18 18),Z7106,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4842 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1857,Z5603,Z1857,Z1857⟩,⟨Z2634,Z7175,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3885,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5000,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u71 Z2013 71),(R Z5860 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2783 62),(R Z7356 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4161 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5138 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u108 Z3103 108),(R Z7695 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z677,Z4530,Z677,Z677⟩,⟨Z1726,Z5286,Z1726,Z1726⟩,⟨(R u107 Z2428 107),Z6981,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R (R Z4908 u20 20) u84 84),Z932,Z932⟩,⟨(R u117 Z1905 117),Z5661,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,Z7220,Z2657,Z2657⟩⟩,⟨⟨Z293,(R Z4002 u76 76),Z293,Z293⟩,⟨Z1197,(R (R Z5059 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2048,Z6726,Z2048,Z2048⟩,⟨(R u63 Z2842 63),Z7439,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z484,Z4195,Z484,Z484⟩,⟨(R u62 Z1520 62),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 Z2280 108),Z6877,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7754 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨Z1756,Z5435,Z1756,Z1756⟩,⟨(R u108 Z2487 108),Z7035,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1954,(R Z5705 u120 120),Z1954,Z1954⟩,⟨Z2677,Z7269,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),Z4067,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z6753,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2904 u64 64),Z7472,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z551,Z4322,Z551,Z551⟩,⟨(R (R Z1632 u28 28) u64 64),Z5215,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z6901,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,Z7835,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1793 107),Z5482,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2535 121),Z7070,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u18 18),Z4969,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1975,Z5766,Z1975,Z1975⟩,⟨(R u117 Z2746 117),Z7305,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4138 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R (R Z5116 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2160 u44 44),Z6790,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z641,(R Z4411 u120 120),Z641,Z641⟩,⟨(R u65 Z1689 65),(R Z5244 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2382 126),Z6927,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3384⟩,⟨⟨Z787,(R Z4800 u76 76),Z787,Z787⟩,⟨Z1831,(R Z5548 u120 120),Z1831,Z1831⟩,⟨Z2589,Z7126,Z2589,Z2589⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4852 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1862 108),Z5625,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2640,Z7185,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3935,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5009 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6149,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2790 62),Z7377,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z440,(R (R Z4166 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1472 u61 61),(R (R Z5143 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2232 107),Z6857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3115,Z7716,Z3115,Z3115⟩⟩,⟨⟨Z683,Z4570,Z683,Z683⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨(R Z2451 u127 127),(R Z6994 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R (R Z4913 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2661,Z7240,Z2661,Z2661⟩⟩,⟨⟨(R Z297 u72 72),(R Z4022 u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1207 u20 20),(R (R Z5063 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z6735,Z2054,Z2054⟩,⟨(R u117 Z2864 117),(R Z7446 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z493,Z4215,Z493,Z493⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2306,Z6886,Z2306,Z2306⟩,⟨(R u126 Z3303 126),Z7798,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4722 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,Z5447,Z1761,Z1761⟩,⟨(R u108 Z2493 108),Z7042,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3825,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1053 117),(R Z4934 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R Z5714 u120 120),Z1959,Z1959⟩,⟨Z2687,Z7275,Z2687,Z2687⟩⟩,⟨⟨(R u71 Z329 71),Z4102,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6759,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z7486,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4330,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1652,Z5224,Z1652,Z1652⟩,⟨(R u62 Z2351 62),Z6910,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3352⟩,⟨⟨Z762,(R (R (R Z4762 u20 20) u76 76) u84 84),Z762,Z762⟩,⟨(R u107 Z1802 107),(R Z5496 u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7075,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3615⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z1106,Z4979,Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z5772,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2752 117),Z7332,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4142 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5121 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u108 Z2166 108),Z6811,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3022 57),Z7612,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z649,Z4439,Z649,Z649⟩,⟨(R u65 Z1698 65),Z5252,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z6934,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3390⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4815 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R Z1844 u44 44),(R Z5569 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2598,Z7146,Z2598,Z2598⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4886 u76 76) u120 120),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨Z2645,Z7194,Z2645,Z2645⟩⟩,⟨⟨Z247,(R (R (R Z3978 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨(R u71 Z1158 71),Z5030,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,Z6715,Z2032,Z2032⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7391,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z462,(R (R Z4171 u20 20) u84 84),Z462,Z462⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5150 u20 20) u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u107 Z2241 107),Z6864,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3191 62),(R Z7743 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z691,Z4623,Z691,Z691⟩,⟨Z1743,(R Z5310 u120 120),Z1743,Z1743⟩,⟨(R (R Z2477 u44 44) u64 64),Z7009,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z961,(R (R (R Z4918 u20 20) u84 84) u120 120),Z961,Z961⟩,⟨Z1937,Z5687,Z1937,Z1937⟩,⟨Z2665,(R Z7249 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4038 u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2067,Z6741,Z2067,Z2067⟩,⟨Z2888,(R Z7451 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z515 u43 43),Z4231,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5181 u20 20) u84 84),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2319 u61 61),(R Z6891 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3318,Z7815,Z3318,Z3318⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4743 u76 76),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R u108 Z2499 108),Z7047,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3830,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u117 Z1062 117),Z4954,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z5733,Z1965,Z1965⟩,⟨Z2695,Z7281,Z2695,Z2695⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4123 u20 20) u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5105 u20 20) u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R Z4358 u120 120),Z621,Z621⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5232 u120 120),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u62 Z2360 62),Z6916,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3359⟩,⟨⟨Z774,(R Z4771 u76 76),Z774,Z774⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7080,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u82 Z1114 82),Z4984,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1992 7),Z5817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2761 117),Z7341,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4146 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1390 u95 95),(R (R Z5127 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2187 u122 122),Z6827,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3048 121),Z7625,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4470,Z653,Z653⟩,⟨(R u65 Z1704 65),Z5260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2396,Z6944,Z2396,Z2396⟩,Z3417⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4823 u76 76) u120 120),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1848,Z5590,Z1848,Z1848⟩,⟨(R Z2607 u122 122),Z7153,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4838 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u108 Z1853 108),Z5598,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2629,Z7165,Z2629,Z2629⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3881,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,Z4992,Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5850 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7350,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4158 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1424 90),(R (R Z5133 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7650 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z663,Z4494,Z663,Z663⟩,⟨Z1720,Z5270,Z1720,Z1720⟩,⟨(R u63 Z2411 63),(R Z6972 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z4904 u20 20) u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u117 Z1900 117),Z5657,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,Z7201,Z2652,Z2652⟩⟩,⟨⟨Z290,(R Z3991 u76 76),Z290,Z290⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z6723,Z2042,Z2042⟩,⟨(R u63 Z2830 63),Z7421,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z473,(R (R Z4182 u20 20) u84 84),Z473,Z473⟩,⟨(R u62 Z1510 62),(R (R Z5165 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6872,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7751 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4662 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨Z2484,Z7026,Z2484,Z2484⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z4925,Z969,Z969⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨Z2671,Z7265,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4051 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5090 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6747,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2899 u64 64),Z7466,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4315,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,⟨Z3323,Z7830,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1789 u43 43),(R Z5461 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2515 57),Z7056,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z4963 u120 120),Z1079,Z1079⟩,⟨Z1972,Z5761,Z1972,Z1972⟩,⟨(R Z2716 u84 84),Z7294,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4134 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 Z1358 31),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2145,Z6785,Z2145,Z2145⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z631,Z4380,Z631,Z631⟩,⟨(R u1 Z1672 1),Z5240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),(R Z6922 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3378⟩,⟨⟨Z780,(R Z4779 u76 76),Z780,Z780⟩,⟨Z1825,(R Z5539 u120 120),Z1825,Z1825⟩,⟨(R Z2585 u18 18),Z7112,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z4843 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1858 108),(R Z5605 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2635,Z7180,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5002,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5866 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2786 62),(R Z7357 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4162 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5140 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6846 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u108 Z3105 108),Z7705,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z678,Z4531,Z678,Z678⟩,⟨Z1729,Z5287,Z1729,Z1729⟩,⟨Z2429,Z6984,Z2429,Z2429⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R Z4909 u20 20) u84 84),Z935,Z935⟩,⟨(R u117 Z1911 117),Z5664,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z7222,Z2658,Z2658⟩⟩,⟨⟨(R Z294 u72 72),(R Z4006 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1198,(R (R Z5060 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2050,Z6729,Z2050,Z2050⟩,⟨(R u63 Z2843 63),Z7442,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4199,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1521 u26 26),(R (R Z5170 u20 20) u84 84),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u108 Z2285 108),Z6881,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7760 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4683 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z5443,Z1757,Z1757⟩,⟨Z2488,Z7037,Z2488,Z2488⟩,Z3501⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3821,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1046 u53 53),Z4930,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1955,Z5709,Z1955,Z1955⟩,⟨Z2678,Z7270,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z326 71),Z4071,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),(R Z6754 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2933 57),Z7477,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z557,Z4324,Z557,Z557⟩,⟨Z1649,(R Z5219 u120 120),Z1649,Z1649⟩,⟨(R Z2346 u125 125),Z6904,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3335,Z7846,Z3335,Z3335⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1794,(R Z5485 u120 120),Z1794,Z1794⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7071,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u18 18),Z4971,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1976,Z5768,Z1976,Z1976⟩,⟨(R u117 Z2748 117),(R Z7322 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4139 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R (R Z5117 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2162 u44 44),Z6791,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3018,Z7605,Z3018,Z3018⟩⟩,⟨⟨Z644,Z4422,Z644,Z644⟩,⟨(R u65 Z1692 65),Z5245,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2384 126),Z6929,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3385⟩,⟨⟨Z788,(R Z4801 u76 76),Z788,Z788⟩,⟨Z1834,Z5560,Z1834,Z1834⟩,⟨(R u82 Z2590 82),(R Z7130 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4856 u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1863,Z5626,Z1863,Z1863⟩,⟨Z2642,Z7189,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5010,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u71 Z2022 71),(R Z6309 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2792 62),Z7383,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z444,(R (R Z4167 u20 20) u84 84),Z444,Z444⟩,⟨Z1490,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2233 107),Z6858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u108 Z3116 108),Z7725,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z685,(R Z4578 u120 120),Z685,Z685⟩,⟨Z1735,(R Z5300 u120 120),Z1735,Z1735⟩,⟨Z2454,(R Z6995 u28 28),Z2454,Z2454⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R (R Z4914 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,(R Z5669 u120 120),Z1925,Z1925⟩,⟨Z2662,Z7241,Z2662,Z2662⟩⟩,⟨⟨Z298,(R Z4023 u76 76),Z298,Z298⟩,⟨(R Z1208 u20 20),(R (R Z5065 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2055,Z6737,Z2055,Z2055⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7447 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z496,Z4223,Z496,Z496⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5176 u20 20) u84 84),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z7801,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨Z2495,(R Z7043 u28 28),Z2495,Z2495⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z4935,Z1054,Z1054⟩,⟨Z1961,Z5725,Z1961,Z1961⟩,⟨(R Z2689 u20 20),Z7276,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4110 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5102 u20 20) u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 Z2117 121),Z6761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z7488,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4338,Z599,Z599⟩,⟨(R (R Z1653 u94 94) u95 95),Z5225,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2354 62),Z6911,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3353⟩,⟨⟨Z765,(R (R (R Z4763 u20 20) u76 76) u84 84),Z765,Z765⟩,⟨(R u107 Z1805 107),(R Z5506 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z7076,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u82 Z1108 82),Z4980,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1986 7),(R Z5776 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2755 117),(R Z7333 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4143 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5122 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u108 Z2173 108),Z6813,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7613,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z650,Z4442,Z650,Z650⟩,⟨(R u65 Z1700 65),(R Z5255 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),(R Z6936 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3412⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4816 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1845,(R Z5574 u120 120),Z1845,Z1845⟩,⟨(R u82 Z2599 82),Z7147,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4887 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1893,(R Z5640 u120 120),Z1893,Z1893⟩,⟨Z2646,Z7195,Z2646,Z2646⟩⟩,⟨⟨Z267,(R (R (R Z3979 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z5033 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z6716,Z2035,Z2035⟩,⟨(R u126 Z2815 126),Z7396,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4172 u20 20) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5151 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6866,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 Z3192 62),(R Z7745 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z693,Z4624,Z693,Z693⟩,⟨Z1744,Z5419,Z1744,Z1744⟩,⟨(R (R Z2479 u44 44) u64 64),Z7016,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z4919 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,(R Z5690 u120 120),Z1945,Z1945⟩,⟨Z2666,(R Z7250 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4039 u76 76) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2078 u72 72),Z6742,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z2890,(R Z7452 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R Z518 u43 43),(R Z4241 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2320 u61 61),Z6893,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3319,Z7818,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4745 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z5454,Z1768,Z1768⟩,⟨Z2500,Z7048,Z2500,Z2500⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u117 Z1064 117),Z4955,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5735 u120 120),Z1966,Z1966⟩,⟨Z2706,Z7284,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4124 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5107 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6777,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2957 121),Z7581,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,(R Z4359 u120 120),Z625,Z625⟩,⟨(R Z1658 u94 94),Z5235,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2362 62),Z6917,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3372⟩,⟨⟨Z776,(R Z4773 u76 76),Z776,Z776⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨Z2560,Z7081,Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3877,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u82 Z1115 82),Z4985,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1993 7),(R Z5820 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2764 117),Z7342,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4147 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1391,(R (R Z5128 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6831,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7630,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z654,Z4472,Z654,Z654⟩,⟨Z1706,Z5261,Z1706,Z1706⟩,⟨Z2401,Z6945,Z2401,Z2401⟩,Z3422⟩,⟨⟨Z811,(R Z4826 u76 76),Z811,Z811⟩,⟨(R u108 Z1849 108),Z5591,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2613,Z7155,Z2613,Z2613⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4839 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u108 Z1855 108),Z5600,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2632,Z7170,Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3882,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z4994,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5854 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7351,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4159 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7651 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z675,Z4524,Z675,Z675⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨(R u63 Z2415 63),Z6976,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4906 u20 20) u84 84),Z917,Z917⟩,⟨Z1902,Z5658,Z1902,Z1902⟩,⟨Z2655,(R Z7217 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z291,(R Z3994 u76 76),Z291,Z291⟩,⟨Z1182,(R Z5044 u120 120),Z1182,Z1182⟩,⟨Z2044,Z6724,Z2044,Z2044⟩,⟨Z2832,(R Z7434 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4183 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1515 62),(R (R Z5166 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6875,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3207 126),(R Z7752 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4663 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1754,Z5432,Z1754,Z1754⟩,⟨(R u108 Z2485 108),Z7028,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨Z1952,(R Z5699 u120 120),Z1952,Z1952⟩,⟨Z2672,Z7266,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4052 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5092 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R Z2900 u64 64),Z7469,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z547,Z4318,Z547,Z547⟩,⟨(R u31 Z1608 31),Z5211,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2342 u125 125),Z6899,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3324,Z7831,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),Z5465,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2516 57),Z7061,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u18 18),Z4966,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1973,Z5762,Z1973,Z1973⟩,⟨(R (R Z2717 u84 84) u120 120),Z7295,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4135 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R Z5113 u20 20) u84 84),Z1361,Z1361⟩,⟨(R Z2157 u44 44),Z6786,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,Z4391,Z632,Z632⟩,⟨(R u1 Z1674 1),Z5241,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2377 126),Z6925,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩,⟨⟨Z782,(R (R Z4781 u76 76) u120 120),Z782,Z782⟩,⟨Z1828,Z5543,Z1828,Z1828⟩,⟨(R Z2586 u18 18),Z7122,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4846 u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1859 108),Z5609,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2637,Z7181,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3903 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5005,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5957,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2787 62),(R Z7360 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4163 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1450 31),(R (R Z5141 u20 20) u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u107 Z2226 107),(R Z6847 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u108 Z3107 108),Z7707,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z679,(R Z4542 u120 120),Z679,Z679⟩,⟨Z1730,(R Z5289 u120 120),Z1730,Z1730⟩,⟨(R u107 Z2438 107),Z6989,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z4910 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1914 117),Z5665,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z7224,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u72 72),(R Z4010 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1203 u20 20),(R (R Z5061 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,Z6731,Z2052,Z2052⟩,⟨(R Z2848 u53 53),Z7443,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u90 Z486 90),Z4209,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u31 Z1554 31),(R (R Z5172 u20 20) u84 84),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6884,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7761 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4686,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,Z5444,Z1759,Z1759⟩,⟨Z2489,Z7038,Z2489,Z2489⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1047 u53 53),Z4931,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1956,Z5710,Z1956,Z1956⟩,⟨Z2680,Z7272,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6756,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2939 57),Z7481,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4325,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1650,Z5220,Z1650,Z1650⟩,⟨(R Z2347 u125 125),Z6905,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,Z7852,Z3337,Z3337⟩⟩,⟨⟨Z758,(R (R (R Z4760 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨Z1797,Z5488,Z1797,Z1797⟩,⟨(R u121 Z2541 121),(R Z7072 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u82 Z1103 82),Z4974,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1977,Z5769,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z7325,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4140 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R (R Z5119 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 Z2163 108),(R Z6808 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7607,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z646,Z4427,Z646,Z646⟩,⟨(R u65 Z1694 65),Z5250,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6930,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨Z794,(R (R Z4810 u76 76) u120 120),Z794,Z794⟩,⟨Z1837,(R Z5563 u120 120),Z1837,Z1837⟩,⟨(R u82 Z2593 82),(R Z7132 u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4880 u76 76) u120 120),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u108 Z1864 108),(R Z5629 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2643,Z7191,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3963 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5014,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6493 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7389,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z453,(R (R Z4168 u20 20) u84 84),Z453,Z453⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5146 u20 20) u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u107 Z2234 107),Z6860,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u108 Z3117 108),(R Z7741 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z687,(R Z4579 u120 120),Z687,Z687⟩,⟨Z1739,Z5301,Z1739,Z1739⟩,⟨Z2463,(R Z6996 u28 28),Z2463,Z2463⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z4915 u20 20) u84 84),Z943,Z943⟩,⟨Z1928,Z5682,Z1928,Z1928⟩,⟨Z2663,Z7243,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z302 7),(R Z4026 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1210,(R (R Z5066 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2057,(R Z6738 u28 28),Z2057,Z2057⟩,⟨Z2884,(R Z7448 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z499,Z4224,Z499,Z499⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5178 u20 20) u84 84),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2316 u61 61),Z6889,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7809,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4734 u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1763,Z5449,Z1763,Z1763⟩,⟨(R u108 Z2497 108),Z7045,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3519⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3827,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u117 Z1056 117),Z4952,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,(R Z5729 u120 120),Z1962,Z1962⟩,⟨(R Z2690 u20 20),Z7278,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4111 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),(R (R Z5103 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2119 121),Z6762,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7568 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z609,Z4339,Z609,Z609⟩,⟨(R (R Z1654 u94 94) u95 95),Z5227,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u62 Z2356 62),Z6912,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3355⟩,⟨⟨Z770,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z770,Z770⟩,⟨(R u107 Z1808 107),Z5510,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),Z7077,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,⟨(R u82 Z1109 82),Z4981,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2757 117),Z7338,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4144 u20 20) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1388 u95 95),(R (R (R Z5124 u20 20) u84 84) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2175 108),Z6816,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z3046 121),Z7615,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,Z4443,Z651,Z651⟩,⟨(R u65 Z1701 65),Z5256,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z6939,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3413⟩,⟨⟨(R Z808 u72 72),(R Z4818 u76 76),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u108 Z1846 108),Z5587,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u82 Z2602 82),Z7149,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4891 u76 76) u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1894 u53 53),Z5653,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2647,Z7197,Z2647,Z2647⟩⟩,⟨⟨Z268,(R (R (R Z3980 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨(R u71 Z1165 71),Z5034,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z6718,Z2036,Z2036⟩,⟨(R u126 Z2816 126),(R Z7413 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5152 u20 20) u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6867,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 Z3193 62),(R Z7746 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z696,(R Z4639 u120 120),Z696,Z696⟩,⟨Z1746,Z5420,Z1746,Z1746⟩,⟨(R (R Z2480 u44 44) u64 64),Z7020,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4922,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1948,Z5691,Z1948,Z1948⟩,⟨Z2667,(R Z7252 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z309 7),(R Z4042 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6743,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z2891,Z7461,Z2891,Z2891⟩⟩,⟨⟨(R Z519 u43 43),(R Z4243 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5185 u20 20) u84 84),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2323,Z6894,Z2323,Z2323⟩,⟨Z3320,Z7820,Z3320,Z3320⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4749 u76 76),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1771,Z5456,Z1771,Z1771⟩,⟨Z2504,Z7050,Z2504,Z2504⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1067 117),Z4956,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R Z2713 u120 120),Z7285,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4130 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5108 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z626,Z4362,Z626,Z626⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨(R u62 Z2364 62),Z6919,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3373⟩,⟨⟨Z777,(R Z4776 u76 76),Z777,Z777⟩,⟨Z1821,Z5532,Z1821,Z1821⟩,⟨Z2581,(R Z7097 u28 28),Z2581,Z2581⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3878,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1118,Z4986,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7343 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4149 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u95 95),(R (R Z5130 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6832,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z3059 121),Z7631,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z655,Z4474,Z655,Z655⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨Z2403,(R Z6961 u28 28),Z2403,Z2403⟩,Z3424⟩,⟨⟨(R u1 Z823 1),(R Z4830 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z5592,Z1850,Z1850⟩,⟨Z2619,Z7156,Z2619,Z2619⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4841 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1856,Z5601,Z1856,Z1856⟩,⟨Z2633,Z7173,Z2633,Z2633⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R u7 Z1135 7),Z4995,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5855,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2772,(R Z7355 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4160 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),(R (R Z5136 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6843 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7692 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z676,Z4528,Z676,Z676⟩,⟨Z1724,Z5285,Z1724,Z1724⟩,⟨(R Z2423 u43 43),Z6979,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R (R Z4907 u20 20) u84 84),Z928,Z928⟩,⟨(R u117 Z1903 117),(R Z5660 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2656,Z7219,Z2656,Z2656⟩⟩,⟨⟨Z292,(R Z3999 u76 76),Z292,Z292⟩,⟨Z1191,(R (R Z5058 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2047,Z6725,Z2047,Z2047⟩,⟨(R u63 Z2833 63),Z7436,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4184 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),(R (R Z5167 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 Z2279 108),Z6876,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7753 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4666,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,Z5433,Z1755,Z1755⟩,⟨(R u108 Z2486 108),Z7030,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z4927,Z1025,Z1025⟩,⟨Z1953,Z5700,Z1953,Z1953⟩,⟨Z2674,Z7267,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z4063,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5094 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2902 u64 64),Z7471,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z548,Z4319,Z548,Z548⟩,⟨(R u31 Z1614 31),Z5214,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2344 u125 125),Z6900,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,Z7834,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5466,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2521 57),Z7069,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1100,Z4968,Z1100,Z1100⟩,⟨Z1974,(R Z5765 u120 120),Z1974,Z1974⟩,⟨(R (R Z2718 u84 84) u120 120),Z7300,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4136 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,(R (R Z5115 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2159 u44 44),Z6788,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z635,Z4399,Z635,Z635⟩,⟨(R u1 Z1675 1),Z5242,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2380 126),Z6926,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩,⟨⟨Z783,(R Z4799 u76 76),Z783,Z783⟩,⟨Z1830,Z5544,Z1830,Z1830⟩,⟨Z2587,Z7123,Z2587,Z2587⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4849 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1861 108),Z5610,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2638,Z7182,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3915,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5006,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u71 Z2019 71),Z6029,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2789 62),Z7370,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z436,(R (R Z4164 u20 20) u84 84),Z436,Z436⟩,⟨(R u31 Z1461 31),(R (R Z5142 u20 20) u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u107 Z2230 107),Z6856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u108 Z3114 108),Z7713,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z680,(R Z4543 u120 120),Z680,Z680⟩,⟨Z1732,(R Z5295 u120 120),Z1732,Z1732⟩,⟨(R u107 Z2440 107),(R Z6993 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R Z4911 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨Z2660,Z7237,Z2660,Z2660⟩⟩,⟨⟨(R Z296 u72 72),(R Z4018 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1205 u20 20),(R (R Z5062 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2053,Z6733,Z2053,Z2053⟩,⟨(R u117 Z2863 117),(R Z7445 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z488 u76 76),Z4211,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5173 u20 20) u84 84),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z7762 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4702,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1760,Z5446,Z1760,Z1760⟩,⟨(R u108 Z2491 108),Z7040,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u53 53),Z4932,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨Z2683,Z7273,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6757,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2940 57),Z7482,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4327,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1651,Z5222,Z1651,Z1651⟩,⟨Z2348,Z6909,Z2348,Z2348⟩,Z3351⟩,⟨⟨Z761,(R (R (R Z4761 u20 20) u76 76) u84 84),Z761,Z761⟩,⟨(R u107 Z1799 107),(R Z5491 u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2542 121),Z7074,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩⟩,⟨⟨⟨Z156,Z3864,Z156,Z156⟩,⟨Z1105,(R Z4976 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5771 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2751 117),Z7330,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,(R (R Z4141 u20 20) u84 84),Z387,Z387⟩,⟨Z1377,(R (R Z5120 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u108 Z2164 108),Z6810,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3020 57),Z7609,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,Z4431,Z647,Z647⟩,⟨(R u65 Z1695 65),Z5251,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6931,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩,⟨⟨Z800,(R Z4813 u76 76),Z800,Z800⟩,⟨(R Z1839 u44 44),Z5566,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u82 Z2596 82),Z7145,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z897 82),(R Z4883 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1867,Z5632,Z1867,Z1867⟩,⟨Z2644,(R Z7192 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5015,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7390,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4170 u20 20) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5149 u20 20) u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u107 Z2235 107),Z6861,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3119 u122 122),(R Z7742 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z689,Z4582,Z689,Z689⟩,⟨Z1741,(R Z5304 u120 120),Z1741,Z1741⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6999 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R Z4916 u20 20) u84 84),Z958,Z958⟩,⟨Z1931,(R Z5684 u120 120),Z1931,Z1931⟩,⟨Z2664,Z7246,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z304 7),(R Z4030 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5067 u20 20) u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2058,Z6740,Z2058,Z2058⟩,⟨Z2885,(R Z7450 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z514,Z4227,Z514,Z514⟩,⟨(R u31 Z1564 31),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2318 u61 61),Z6890,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,Z7810,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R Z4739 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,(R Z5451 u120 120),Z1764,Z1764⟩,⟨(R u108 Z2498 108),Z7046,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1058 117),Z4953,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨Z2694,Z7280,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4121 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5104 u20 20) u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6764,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2955 121),Z7571,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4342,Z620,Z620⟩,⟨(R (R Z1655 u94 94) u95 95),Z5228,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u62 Z2358 62),Z6915,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3357⟩,⟨⟨Z771,(R (R (R Z4766 u20 20) u76 76) u84 84),Z771,Z771⟩,⟨Z1814,Z5511,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7079,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1112,Z4983,Z1112,Z1112⟩,⟨(R u7 Z1990 7),(R Z5786 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2758 117),Z7340,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4145 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u95 95),(R (R Z5125 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2177 108),Z6822,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7616,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z652,(R Z4459 u120 120),Z652,Z652⟩,⟨(R u65 Z1703 65),Z5258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6940,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3415⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4821 u76 76),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨(R u82 Z2605 82),Z7150,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z909 82),(R Z4892 u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1897 u53 53),Z5655,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2649,Z7199,Z2649,Z2649⟩⟩,⟨⟨Z269,(R Z3983 u76 76),Z269,Z269⟩,⟨(R u71 Z1167 71),Z5036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z6720,Z2038,Z2038⟩,⟨(R u126 Z2818 126),Z7415,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u62 Z1504 62),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6868,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7747 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4640 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1750,Z5421,Z1750,Z1750⟩,⟨(R u108 Z2481 108),Z7022,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z4923,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨Z2668,(R Z7254 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4049 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,(R (R Z5088 u20 20) u84 84),Z1235,Z1235⟩,⟨(R (R Z2080 u72 72) u120 120),Z6745,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z2894,Z7463,Z2894,Z2894⟩⟩,⟨⟨(R u107 Z535 107),(R Z4244 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2334,Z6895,Z2334,Z2334⟩,⟨Z3321,Z7821,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u43 43),Z5457,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2507,Z7051,Z2507,Z2507⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z4958,Z1070,Z1070⟩,⟨Z1969,(R Z5740 u120 120),Z1969,Z1969⟩,⟨(R (R Z2714 u84 84) u120 120),Z7286,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4131 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 Z1352 31),(R (R Z5109 u20 20) u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u121 Z2128 121),Z6782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z628,Z4371,Z628,Z628⟩,⟨(R u1 Z1663 1),Z5237,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z6920,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3375⟩,⟨⟨Z778,(R Z4777 u76 76),Z778,Z778⟩,⟨Z1822,Z5534,Z1822,Z1822⟩,⟨(R Z2582 u18 18),Z7102,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3879,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u82 Z1121 82),Z4989,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1996 7),(R Z5825 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7346,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4150 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1393 u95 95),(R (R Z5131 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6834,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7645 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z656,Z4486,Z656,Z656⟩,⟨Z1713,(R Z5265 u120 120),Z1713,Z1713⟩,⟨(R u63 Z2404 63),Z6964,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3425⟩,⟨⟨(R u1 Z825 1),(R Z4832 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1851,(R Z5595 u120 120),Z1851,Z1851⟩,⟨Z2620,Z7158,Z2620,Z2620⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34317 ok34317)
