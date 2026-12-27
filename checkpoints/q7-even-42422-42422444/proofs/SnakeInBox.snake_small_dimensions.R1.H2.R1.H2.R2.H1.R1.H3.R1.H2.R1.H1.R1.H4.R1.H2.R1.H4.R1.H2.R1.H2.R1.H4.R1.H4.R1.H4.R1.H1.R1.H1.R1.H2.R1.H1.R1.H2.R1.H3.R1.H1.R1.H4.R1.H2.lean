import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s41067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7969876242132420296752) (lf 90117)) (node (lf 12819095703) (lf 1026937269984591883) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 1035927976698921014) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483))) (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 954863182198259736) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 8634031099575349706824) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475786) (lf 936830091722801172) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5435957257) (lf 126450682494987) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 9150404801462079504412) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7010429355525432049672) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 738675005982015514) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 1035922481355735084) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064422427) (lf 963882476215304232) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 792708308187611144) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 855785095276511268) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3342661) (lf 122058139484230) (lf 1138823)) (node (lf 2886000675) (lf 1117010363385823243) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 7896161326730020814902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 7231889365801174908940) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 1053937981860438154) (lf 1035937872303685656) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323595) (lf 8412679180088710447180) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 720658408449245206) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 900805696441352220) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8412634117704157593628) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 675614715594063880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 84669375234074) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421711769747) (lf 1026920779659116598) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309039) (lf 1053968763756265512) (lf 4228309039) (lf 4228309039)) (node (lf 119311374647496) (lf 7969876220142187741192) (lf 119311374647496) (lf 119311374647496)) (node (lf 3162391) (lf 828755801064947750) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 936856480001867844) (lf 1409392645)) (node (lf 15369281699) (lf 774704900767711256) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 963880277192015930) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 972854492306014220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1117010363385823256) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 9150621005030519259220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 936849887629803542) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 100064886702120) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 819749693805658152) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 720650714149552136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122552) (lf 972878685319921696) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127663780156267462668) (lf 117657073008698) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 1053936877918699564) (lf 4765294659) (lf 4765294659)) (node (lf 122059885199514) (lf 999873891047030792) (lf 122059885199514) (lf 122059885199514)) (node (lf 3440925) (lf 7674728331454972461094) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 972888577166475338) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 117653515862040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362699776136) (lf 1035945568885194810) (lf 114362699776136) (lf 114362699776136)) (node (lf 57731273498665) (lf 7010483405318030360596) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433739) (lf 2684551179) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 6715389547731715719196) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 5682227753418909384712) (lf 16040730831) (lf 16040730831)) (node (lf 16040960177) (lf 7674755344256643710998) (lf 16040960177) (lf 16040960177))) (node (node (lf 84023517438318590189256710) (lf 126453166161960) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1053942375476805672) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 747672309632122888) (lf 135804653068439) (lf 135804653068439)) (node (lf 3252619) (lf 6494001601647080685604) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1026930675263766600) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 8412670155297269645356) (lf 55531042086981) (lf 55531042086981)) (node (lf 778327) (lf 8191020978444014092300) (lf 778327) (lf 778327)) (node (lf 3195179) (lf 7231916403891613597738) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 96764003139632) (lf 155659)) (node (lf 1318945) (lf 1053958868151468043) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 7822320307239519846454) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 6272613637970259607564) (lf 7181492323) (lf 7181492323))) (node (node (lf 79174032212100) (lf 3441003) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128457) (lf 109955995090968) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 9150548940839411433544) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245323) (lf 7969930269934786052116) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 9731940489) (lf 136348502523928) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 963856087936090140) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 7674512142180183867400) (lf 14430150867) (lf 14430150867)) (node (lf 135255098540210) (lf 6494019610548032061466) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48930482233365) (lf 1116987274916986924) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834534455804051482) (lf 1117004865827602472) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48933972287513) (lf 909828288926007304) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 855774096133701668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3260743) (lf 972891881070067792) (lf 1204363)) (node (lf 15235063971) (lf 1035953267949748324) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 7969786150348663422988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131685) (lf 963882476215304216) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 7969732112650693017622) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 1026906486276390940) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 675614717875765256) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 6493992592248802672672) (lf 16712130743) (lf 16712130743))) (node (node (lf 711654513434574986) (lf 1035927979182309430) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819292319) (lf 7379517379178834346028) (lf 12819292319) (lf 12819292319)) (node (lf 136354006204616) (lf 936823494653034504) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 7969930296323065118788) (lf 4630683653)) (node (lf 15369281669) (lf 954848888546885656) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 954875276826345530) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 675621312663830548) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 3506559) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 1117021358502264856) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 8634112172065223917654) (lf 5436465227) (lf 5436465227)) (node (lf 7449960495) (lf 1071957876451164182) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537312403) (lf 109955994943499) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 954857684640038952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 7010501413119470108680) (lf 52232775720983) (lf 52232775720983)) (node (lf 892989) (lf 855771894828744736) (lf 892989) (lf 892989))) (node (node (lf 86322065875085) (lf 126452897726522) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 7896107278036934131756) (lf 5570617411) (lf 5570617411)) (node (lf 761885) (lf 5903624713299868942348) (lf 761885) (lf 761885)) (node (lf 3211553) (lf 972868784883286054) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3440993) (lf 1071978764487688286) (lf 319495)) (node (lf 127005875298467) (lf 136347495235608) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1117018059967332410) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 720657311219318804) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695879) (lf 100064618266648) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 7822194192156302082076) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 7231754255613330292744) (lf 1712209) (lf 1712209)) (node (lf 15973843120) (lf 999881587628425238) (lf 15973843120) (lf 15973843120))) (node (node (lf 100615985488019) (lf 819749699241558060) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 116553870164008) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068054) (lf 747672311913824264) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1117002667811340360) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 8412679162496524402732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 6051207673089068548108) (lf 14967038111) (lf 14967038111)) (node (lf 3375405) (lf 909828291207708714) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 936853188446388286) (lf 548883)) (node (lf 2214797329) (lf 1117009265149542484) (lf 2214797329) (lf 2214797329)) (node (lf 8412670170696942895236) (lf 8633977046484216512566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 7969714092754625363980) (lf 15369789603) (lf 15369789603))) (node (node (lf 109960827576454) (lf 3162479) (lf 109960827576454) (lf 109960827576454)) (node (lf 58827831877675) (lf 125351036928024) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 8634112164368642523208) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411962027) (lf 6051225692985136201750) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715081) (lf 85764591550475) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842846736) (lf 1116978477548388380) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1761491) (lf 5903633718300100444168) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 7674611231267590848538) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 900819990360948790) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094124077) (lf 1053958868151468072) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 101164197412872) (lf 8120901657) (lf 8120901657)) (node (lf 3260687) (lf 936838887815823396) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3162443) (lf 118759604682840) (lf 1597587)) (node (lf 12013887651) (lf 1117018061242564708) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741859012) (lf 936849886958714892) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 963886874261880856) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724033677) (lf 9150621000632472748108) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726117) (lf 7969741119849947774998) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403111059) (lf 1116978478555529244) (lf 10403111059) (lf 10403111059)) (node (lf 12416606357) (lf 8412679153700431380508) (lf 12416606357) (lf 12416606357)) (node (lf 117112149942421) (lf 6051252706886319079432) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117028512710705334) (lf 828753601639006240) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15944730714125) (lf 1116992772206690358) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819243169) (lf 8633895976193365557292) (lf 12819243169) (lf 12819243169)) (node (lf 14832722075) (lf 7674755336560062316552) (lf 14832722075) (lf 14832722075)) (node (lf 3522841) (lf 101166210400294) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 972888576092618822) (lf 11074084997)) (node (lf 30239321546787) (lf 1053928081825431576) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745161) (lf 1053954470104891450) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255904018658) (lf 6272586620770541846548) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 647215) (lf 100064618266635) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 900805692213231644) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 7453367393773962166294) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295474325) (lf 116557292929064) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 1053936877918584872) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 8191093033839028895752) (lf 52232641372183) (lf 52232641372183)) (node (lf 1933532) (lf 882793494874718240) (lf 1933532) (lf 1933532))) (node (node (lf 121506572181645) (lf 128652189450298) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 9150485875051465343020) (lf 15235326147) (lf 15235326147)) (node (lf 1810645) (lf 6493920523659648335884) (lf 1810645) (lf 1810645)) (node (lf 3162407) (lf 8191291208715307974694) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 954857684640038936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 7822338331533634011208) (lf 13758980291) (lf 13758980291)) (node (lf 13282196222757368004680) (lf 972878684514615316) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7600842271574581133446) (lf 109960223064088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 8633850931400998748188) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 7969624018563054534664) (lf 5436448785) (lf 5436448785)) (node (lf 958563) (lf 7010483408616565243930) (lf 958563) (lf 958563))) (node (node (lf 819742003734659206) (lf 94567328596012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 918844280247222312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 7010528434717234380808) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 6494019616045590200356) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 1035940073541779532) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 8634103141776224976940) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376005665) (lf 7453160222693544607756) (lf 6376005665) (lf 6376005665)) (node (lf 3522861) (lf 972870984980430890) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 107764488126532) (lf 1138821)) (node (lf 88521290514576) (lf 1053959969609433174) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630151028807) (lf 8412634131997808754742) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772442819) (lf 738667311682322444) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 918844280247222296) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939107644646129676) (lf 8412670172889455689804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469458690218) (lf 693636812966674454) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027071633) (lf 819740903416971292) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 8486403079600620503068) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 101165405372442) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 954863185621057590) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1117010363385823272) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043093) (lf 855758702970912776) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 936838889426518052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3375437) (lf 7969876249829001691198) (lf 872488965)) (node (lf 55528357437477) (lf 1117019160754192486) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 9150620988537844842550) (lf 57730333745223) (lf 57730333745223)) (node (lf 129757741613220) (lf 7674728317161321299980) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 90671650296583557193433100) (lf 1117009263874179096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 8634040113371674230868) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 7969759134248457289750) (lf 1941709) (lf 1941709))) (node (node (lf 14161240211) (lf 94560953106443) (lf 14161240211) (lf 14161240211)) (node (lf 12349489300) (lf 8634103132980131954716) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 828750301493461000) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 747685506053357600) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537050976269) (lf 112155286781963) (lf 33537050976269) (lf 33537050976269)) (node (lf 12752191648) (lf 954857684640153644) (lf 12752191648) (lf 12752191648)) (node (lf 122060556353738) (lf 936823496263729160) (lf 122060556353738) (lf 122060556353738)) (node (lf 3277083) (lf 999900283486847014) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 999917870841004102) (lf 13221601413)) (node (lf 56628540153895) (lf 3892641816) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 1035944469373550650) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255904018598) (lf 7969687075554907602964) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1302673) (lf 85770966892568) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 1026906483658653724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 972859990736568342) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 936831191234428950) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 125351036780555) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 918834384642424872) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653084887) (lf 6494001586253917896712) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640521278) (lf 909815092638990368) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 990878240020267148) (lf 136348770959418) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 8486421102795223040044) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 666609715362562060) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 999890383721447462) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3506533) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 1116987273641295896) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 9150503904843137646664) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 7453367392674450538516) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 116557561364504) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 7527091322972686172188) (lf 12819243183) (lf 12819243183)) (node (lf 14027432137) (lf 5903624711100845686792) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 6125057707475405668378) (lf 679987) (lf 679987))) (node (node (lf 7896026205551422750854) (lf 918828887084204043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 1035937872303685672) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 828759097586614280) (lf 5973401673) (lf 5973401673)) (node (lf 3260681) (lf 828759099465662500) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 1117004865827602443) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 9150638997438796218412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585318752055590944) (lf 6051225687487578062860) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3260721) (lf 972878686393663536) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 882802290967740464) (lf 155653)) (node (lf 14966579351) (lf 1026937272601968724) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1053942375476838454) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 693631313126834188) (lf 7181475939) (lf 7181475939))) (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1026920777309929496) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 9150539933640156676168) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475754) (lf 972858889278636052) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 3288604689) (lf 128651921014808) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 900805692213379100) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 7231790284410349322248) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 738675008263716890) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 1035922479140667403) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 1026932871938015272) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 855785093397463048) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 882806693040783396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3162439) (lf 12348883014) (lf 1204359)) (node (lf 11208532131) (lf 1117010364661170262) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8412670160794827784246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 7969759128750899150860) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 1053936882281627786) (lf 1053952271081603096) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082829) (lf 8486466156383682871372) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 7969714098252183502870) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 918820095219302428) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8486421093999130017820) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 7674521149379438624776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 972862188887408666) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671595675) (lf 1026920777309929483) (lf 10671595675) (lf 10671595675)) (node (lf 4228309023) (lf 1117019159478976552) (lf 4228309023) (lf 4228309023)) (node (lf 136354006221012) (lf 882780300735184904) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211543) (lf 7010528451209908797478) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 972885277557702724) (lf 2483134469)) (node (lf 11611185285) (lf 85765799510040) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1026930672914726970) (lf 44535120437257) (lf 44535120437257)) (node (lf 56631493189671) (lf 5903633724897170210836) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1035953265466703896) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 9150639019429028773972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 972878684648833046) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 9060171816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 94561892663336) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573102740) (lf 6125057697579801018376) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905708208312) (lf 999900283084193824) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85837127663781805736230924) (lf 125353386082362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5033730115) (lf 1116987273641410604) (lf 5033730115) (lf 5033730115)) (node (lf 1810525) (lf 1071931485487693832) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 7969876236634862157862) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3318163) (lf 972891875701358672) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 125351036780568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760746287240) (lf 1117010363385823290) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500755017) (lf 720657308937617428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 9328459800) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 774704901707366428) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 5903588682303826657288) (lf 14966972619) (lf 14966972619)) (node (lf 16040730801) (lf 7969930271034297679894) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546404981246148614) (lf 128652189450280) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 1116992771199516712) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621101266) (lf 7674593206973476683784) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 1035937874518523976) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 8486457131592242069548) (lf 55531042021381) (lf 55531042021381)) (node (lf 778319) (lf 666609717644263436) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 7969930285327948841008) (lf 286731)) (node (lf 2214846493) (lf 1053958870366240852) (lf 2214846493) (lf 2214846493)) (node (lf 8412670172896167502018) (lf 7896107283534492270646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779))) (node (node (lf 900799099506311300) (lf 3457387) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940892388331929636) (lf 112155286781976) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132727140365) (lf 8486529204579442917448) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407546245291) (lf 936830093333495828) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715085) (lf 136347495104523) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1026906483658801180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 7969660047360073564168) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 828755800259641370) (lf 991349) (lf 991349))) (node (node (lf 48929945329673) (lf 100064618299446) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455803985946) (lf 963886874261880872) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865689) (lf 936849886690279432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 7674728330355460833316) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3293511) (lf 999913478834339920) (lf 1335435)) (node (lf 11476983971) (lf 1053967666459263076) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 8412679167994082541622) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 792710507210866700) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350187) (lf 1026932871938015256) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793849485) (lf 8634103159368411021388) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 738672809240461334) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 1035913685262712860) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8486457122796149047324) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 5903651732698609958920) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 7969732118148251156512) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 1053942377423388726) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 7527091331768779194412) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967087307) (lf 972852292208869384) (lf 14967087307) (lf 14967087307)) (node (lf 3326231) (lf 792724800862027814) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 936856481612562500) (lf 4630814725)) (node (lf 1026915284114751620) (lf 963856087935844376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 963882476215304250) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214755541699262988326) (lf 7969669061156398088212) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647185) (lf 3539327) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 774704900767809564) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 9150621006130030886998) (lf 5436465223) (lf 5436465223)) (node (lf 7449927759) (lf 855766397270605846) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670547) (lf 112159246352424) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 963864884028997672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 738665110377365512) (lf 48934106488855) (lf 48934106488855)) (node (lf 761917) (lf 882793492593016864) (lf 761917) (lf 761917))) (node (node (lf 88521223348365) (lf 126450682773515) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 8412616112101741101100) (lf 6644359235) (lf 6644359235)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 999890383050162214) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 94561892663320) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175202411205714526218) (lf 1053968763756265530) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738601) (lf 828753600833699860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433759) (lf 100064886702104) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 7895981168451274506268) (lf 4228243499) (lf 4228243499)) (node (lf 5436465229) (lf 630578719320277000) (lf 5436465229) (lf 5436465229)) (node (lf 130857723101360) (lf 6125039693076896153626) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 118208171532435) (lf 819749693805658123) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 125351036928040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621101206) (lf 8781397851398063046664) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3449251) (lf 8191102056431446442020) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 1117002668079775816) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 8486466138791496826924) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122609909481630) (lf 6124994649384040972300) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 101166479114282) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 972881985465417790) (lf 548899)) (node (lf 10625473221738958618640) (lf 1026938369496236043) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172895966150788) (lf 9150485880549023481910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 720652913172807692) (lf 15772475619) (lf 15772475619))) (node (node (lf 109960827576452) (lf 3285391) (lf 109960827576452) (lf 109960827576452)) (node (lf 90067113590792198824411146) (lf 126450682773528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 9150620998433449492552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411765419) (lf 6125012669280108625942) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456905) (lf 85771235426332) (lf 11879456905) (lf 11879456905)) (node (lf 1369121227708629008) (lf 7527172387765978988572) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430134467) (lf 6051207670890045292552) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 765696606027989018) (lf 991351) (lf 991351))) (node (node (lf 10330573015638421454856) (lf 918834388602028086) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4094124061) (lf 1117009263874179112) (lf 4094124061) (lf 4094124061)) (node (lf 66526426767385) (lf 1071957875511640072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 972867685371658276) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3195211) (lf 122058139566174) (lf 1597603)) (node (lf 15235113123) (lf 1053968763756265483) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8486529194683838267446) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741858980) (lf 101164465848332) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1026937269984591896) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 9150639015030982262860) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726093) (lf 8191102048734865047574) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 1116978477548142603) (lf 12013723795) (lf 12013723795)) (node (lf 12013838485) (lf 8486466129995403804700) (lf 12013838485) (lf 12013838485)) (node (lf 121510599237829) (lf 6125039683181291503624) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 7010510433512864399392) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 1116992772475125814) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416589985) (lf 9150404810258172526636) (lf 12416589985) (lf 12416589985)) (node (lf 14967005387) (lf 7969903241739952013320) (lf 14967005387) (lf 14967005387)) (node (lf 3162395) (lf 909828290939273254) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 972891874627551302) (lf 13221568645)) (node (lf 56627600613411) (lf 1116978477548142616) (lf 56627600613411) (lf 56627600613411)) (node (lf 99135754527527676485861384) (lf 1117004865827602490) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108016365720846502) (lf 828747003763834900) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 9060171787) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 918820090991149084) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 9150639029324633423974) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 7674728322658879438870) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408773) (lf 116557561364520) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 1116987273641295912) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 738665112659066888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7449862207) (lf 936836688792567840) (lf 7449862207) (lf 7449862207))) (node (node (lf 720662262378037388) (lf 136347495383047) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 7822338316140471222316) (lf 14161633475) (lf 14161633475)) (node (lf 1810637) (lf 828743704692031500) (lf 1810637) (lf 1810637)) (node (lf 3211559) (lf 936839988938145830) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 963864884028997656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 7896125307828606435400) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282128667113555558440) (lf 999900282278887444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 112159246352408) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 9150359765465805717532) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 630578721601978376) (lf 5436416017) (lf 5436416017)) (node (lf 974947) (lf 720660607472500762) (lf 974947) (lf 974947))) (node (node (lf 963857191810515078) (lf 900814492534374444) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 954873077803057192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 765686708141637640) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 7010528450110397169700) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 1035940071326973963) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 9150611975841031946284) (lf 117111747289283) (lf 117111747289283)) (node (lf 5973352481) (lf 7674521151578461880332) (lf 5973352481) (lf 5973352481)) (node (lf 3178801) (lf 999892582744703018) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 107764488405060) (lf 1204357)) (node (lf 1335331) (lf 1053959969877868630) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8486421108292781178934) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442787) (lf 828753600296828940) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 954873077803057176) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114897932) (lf 8486457149184428113996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458493610) (lf 6125039690877872898070) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027202705) (lf 85770967138332) (lf 14027202705) (lf 14027202705)) (node (lf 1450157) (lf 8633977032190565351452) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 882790194058133530) (lf 974951) (lf 974951))) (node (node (lf 10404098780955983101962) (lf 954863185889493046) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576148511) (lf 1035953265466703912) (lf 34638576148511) (lf 34638576148511)) (node (lf 136903762043081) (lf 882780298453483528) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 972867686445547556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 936853181466984510) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1117021358502264843) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 9150639002936354357302) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 7969876222341210996748) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 1026938369496236056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 9150548947436481200212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941677) (lf 7969786155846221561878) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 94567328481320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 9150611967044938924060) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573217476) (lf 7231844327605877866504) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1693419988130267224) (lf 7010528447911373914144) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85837127537679366701088780) (lf 112159514787898) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12752126112) (lf 963864884029112364) (lf 12752126112) (lf 12752126112)) (node (lf 122060556353690) (lf 8191327221019652587528) (lf 122060556353690) (lf 122060556353690)) (node (lf 3293467) (lf 101166210678822) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 118754235842630) (lf 11074183301)) (node (lf 30239724199971) (lf 109955994943512) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311039013001) (lf 1053958868151468090) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365720846502) (lf 6125039689778361270292) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 85771235328024) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 1035913683047612444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 101166210785318) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 972859988790263830) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47830836387863) (lf 125353654517800) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 963870381587218472) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 828753600028393480) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 972865487422292000) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489035404) (lf 918844284206678088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412161093) (lf 8633995055385167888428) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 7453151215494289850380) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 1071947978162110502) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 100059450884120) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246211) (lf 7896161336625625464904) (lf 15772246211) (lf 15772246211)) (node (lf 61030211084331) (lf 7674728321559367811092) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5435957261) (lf 117656804573208) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 7822239228152575868956) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 6124985639985762959368) (lf 14027432081) (lf 14027432081)) (node (lf 13651122103079349665842) (lf 6272631660065350516762) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143619768341) (lf 918828891312324652) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 1053952271081603112) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 7231916385199915925512) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 1117004867103031372) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 900819985864540214) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585318751787155488) (lf 6125012663782550487052) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3309873) (lf 101166881767472) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 936845484885590064) (lf 286725)) (node (lf 14966841503) (lf 1035944471588290644) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 1116992771199549494) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806339) (lf 7969687071156861091852) (lf 6778806339) (lf 6778806339))) (node (node (lf 79791760605869319544422404) (lf 3359083) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 1053942375476805656) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 8412679177889687191624) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 81370840350740) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5436088337) (lf 128652189450264) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 918820090991296540) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 666607516339306504) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 6272640667264605274138) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 1053936880133685292) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 1035940071326973992) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 882806691161735176) (lf 5973385241) (lf 5973385241)) (node (lf 3260685) (lf 972878685588357156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3211591) (lf 130854232637510) (lf 1335431)) (node (lf 11476967587) (lf 1035953267681312868) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 8486457137089800208438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 765688909446594572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 1053937981793255562) (lf 1117002666804314136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 8634040108973627719756) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742797) (lf 720658410730946582) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812127763) (lf 954848892238331932) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 8633995046589074866204) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 7969669054559328321544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130791) (lf 6125057710773940551712) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 1026920779927552054) (lf 10537361555) (lf 10537361555)) (node (lf 11732412989545260630046) (lf 1117021358502264872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117012018962530504) (lf 8781532959386884407304) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227927) (lf 765703203097755686) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 107759119417412) (lf 4630618117)) (node (lf 15369347237) (lf 900805692213133336) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 1053952271081603130) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 6493929535256949604372) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 1117018059967332376) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 8486529212276024311894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960551) (lf 999900282413105174) (lf 7449960551) (lf 7449960551))) (node (node (lf 83418980732527781374738436) (lf 9328607272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 900814488306286632) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (node (lf 16711876792) (lf 101165808025632) (lf 16711876792) (lf 16711876792))) (node (node (lf 88521223397525) (lf 125351036928011) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 7527172396562072010796) (lf 5570601027) (lf 5570601027)) (node (lf 761941) (lf 5534689831825006821388) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 882796793409601574) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3375457) (lf 999913473465630800) (lf 73735)) (node (lf 88859811120685952352403462) (lf 126450682626072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118761216090248) (lf 1035953265466703930) (lf 118761216090248) (lf 118761216090248)) (node (lf 66527500754985) (lf 7969714097152671875092) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302663) (lf 94567060045848) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 7379472334386467536924) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (node (lf 15906513073) (lf 936831192845123606) (lf 15906513073) (lf 15906513073))) (node (node (lf 84023517546408279848181766) (lf 136348502523944) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505322663) (lf 109955995090984) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878962176150) (lf 7969741112153366380552) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3318163) (lf 7010510435711887654948) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1035937872303685643) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 8634031084182186917932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778271) (lf 8781316788803793485836) (lf 778271) (lf 778271)) (node (lf 3309867) (lf 792726999885283370) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 972874283515314224) (lf 548875)) (node (lf 2214846489) (lf 1117009264881107028) (lf 2214846489) (lf 2214846489)) (node (lf 7822338331541218279556) (lf 8412616117599299239990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772459235) (lf 7010483400919983849484) (lf 15772459235) (lf 15772459235))) (node (node (lf 900799099506311300) (lf 3506539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940888539839889416) (lf 116553870163992) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162573) (lf 8634103157169387765832) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900137643) (lf 972858890352525332) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879456909) (lf 136348770959384) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1035913683047759900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 8191020976244990836744) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 7010528444612839030810) (lf 958565) (lf 958565))) (node (node (lf 48930482233353) (lf 100064886734902) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584825526706189451290) (lf 1026937269984591912) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901705) (lf 972878683709308936) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 7969876235535350530084) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342663) (lf 114361558171728) (lf 1597579)) (node (lf 12013854883) (lf 1117018059967332359) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 8486466144289054965814) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 855785093665898508) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1035940071326973976) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 9150611993433217990732) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 828753600967917590) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 1035913683047514123) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8634031075386093895708) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 693629114103578632) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 738678306798600224) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236565) (lf 1053942377691824182) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 7822239236948668891180) (lf 12819308721) (lf 12819308721)) (node (lf 14967087259) (lf 999873890375745544) (lf 14967087259) (lf 14967087259)) (node (lf 3424537) (lf 855785095410728998) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 972885278631592004) (lf 9463472261)) (node (lf 1368103) (lf 1026906483658555416) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1026932871938015290) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 675621314945531924) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 9059893259) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 819740897712603164) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 9150639020528540401750) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 8781505945485701529622) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408787) (lf 112155286634507) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 1026915279751708712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 7674584199774221926408) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711431637323710524) (lf 7674728328156437577760) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 121506840682645) (lf 126453166161978) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713411) (lf 8486403088396713525292) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 6124985642184786214924) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 91266445000742) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 900814488306286616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1117019159478976570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731139051561) (lf 7969741118750436147220) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695903) (lf 9060171800) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 8412490002516081475612) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 7453115184498247565320) (lf 5436465225) (lf 5436465225)) (node (lf 15973613744) (lf 6272613645666841002010) (lf 15973613744) (lf 15973613744))) (node (node (lf 118209782145171) (lf 819749699509993516) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 126450682773544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 6494019600652427411464) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 747687705076613156) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 954875280517398604) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 9150548925446248644652) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376071249) (lf 828744804203675660) (lf 6376071249) (lf 6376071249)) (node (lf 3457325) (lf 7231979454286396899370) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 999903583229689918) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 1035945571099918422) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167501956) (lf 7822338321638029361206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 6272631652368769122316) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 128649974464536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 9150639012831959007304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 129207851638955) (lf 6272586621870053474326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940553) (lf 774704907143184412) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 7822320292945868685340) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 101165405093914) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421438472) (lf 918834384642424843) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4094009373) (lf 1026938369496236072) (lf 4094009373) (lf 4094009373)) (node (lf 103972048106303450790821912) (lf 855758700689211400) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326223) (lf 7969903257133114802212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 130854232637544) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1117019160485757030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 8634103147273783115830) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909249589412) (lf 7231979437793722482700) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350157) (lf 1035944469373550616) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 8412679184486756958292) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 747680008495218710) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 1116978478823964700) (lf 14161207443) (lf 14161207443)) (node (lf 12416491669) (lf 9150548916650155622428) (lf 12416491669) (lf 12416491669)) (node (lf 121510599237781) (lf 6272613635771236352008) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164312) (lf 747685503771656224) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888187405) (lf 112155286781959) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465954111648) (lf 900814488306401324) (lf 104465954111648) (lf 104465954111648)) (node (lf 14966939803) (lf 7969930263337716285448) (lf 14966939803) (lf 14966939803)) (node (lf 3195163) (lf 936849888703545382) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 999913472794427462) (lf 10000375941)) (node (lf 30239724216359) (lf 94560953106456) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013061) (lf 963886874261880890) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857387704486) (lf 7010456383720266088468) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1187979) (lf 126452897726475) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 954848888546983964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 666609718516678668) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 7969876227838769135638) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 117656804573224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 100059450884136) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 8781388844198808289288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652382) (lf 972865486348402720) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 990879889489084564) (lf 136348502523962) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 7896125292435443646508) (lf 15235375299) (lf 15235375299)) (node (lf 1810589) (lf 7010429357724455305228) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 8191327237512327004198) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 1026915279751708696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 8486421118188385828936) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 7969849205141493235732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140957193) (lf 112159514787864) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 819740897981153308) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 5534689829625983565832) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931))) (node (node (lf 963870385950048390) (lf 918828887084204039) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 963880277192015912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 7969759126551875895304) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 7969759141945038684196) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 1053954470104891403) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 8634112148975479734316) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585318752055656528) (lf 7969669056758351577100) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3211569) (lf 855785096081817648) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 114361557975110) (lf 1335429)) (node (lf 2617548835) (lf 1117010363385823239) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 8633995060882726027318) (lf 56630687948871) (lf 56630687948871)) (node (lf 8634112179769926238370) (lf 828755799320117260) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 963880277192015896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 8634031101774372962380) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 828750302432985110) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7674638256168252833928) (lf 85765799510027) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 9150485866255372320796) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 7010438362724686807048) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 7969876230037792391194) (lf 974935) (lf 974935))) (node (node (lf 10404224881745549475850) (lf 963870384875814966) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228341815) (lf 1053967664244621352) (lf 4228341815) (lf 4228341815)) (node (lf 136903762026697) (lf 7453367386077380771848) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277077) (lf 999889284209819684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 104460584534078) (lf 2483101701)) (node (lf 11611185315) (lf 1117021359777448042) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 918844280247222330) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 972854491232124940) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238057828838834188) (lf 1035945568885194776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 8486529211176512684116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 882806692101259286) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 100064618266664) (lf 1220629) (lf 1220629)) (node (lf 11946721428) (lf 9150620974244193681436) (lf 11946721428) (lf 11946721428)) (node (lf 990910679573217428) (lf 720650711867850760) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775325369) (lf 792721500045443104) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736280084) (lf 116557292929082) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12349472928) (lf 1026915279751823404) (lf 12349472928) (lf 12349472928)) (node (lf 122060556288154) (lf 972852293282758664) (lf 122060556288154) (lf 122060556288154)) (node (lf 3326235) (lf 1071957877524906022) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 122052770775110) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 112155286634520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118761216090308) (lf 1117009263874179130) (lf 118761216090308) (lf 118761216090308)) (node (lf 66527500755045) (lf 6272613642368306118676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695889) (lf 2684551175) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 1053928081825529884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 101166479220778) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 999881586957139990) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447000599) (lf 126452897726504) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 1026920777309929512) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 7010510420318724866056) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 1071944679627227168) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 954873081225707592) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 9150503889449974857772) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 7674512144379207122956) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 828759099868315690) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 900819985864507416) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8412670170690432434248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 59930564976683) (lf 7969876226739257507860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731785) (lf 125353386082328) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 8412535038512355262492) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 6493920521460625080328) (lf 14027399313) (lf 14027399313)) (node (lf 2023651) (lf 6493992588950267789338) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 954857688331354156) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 1117002666804314152) (lf 2039993) (lf 2039993)) (node (lf 5973401625) (lf 792708305905909768) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 963886877550231636) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 963870381587251254) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585317652275527712) (lf 6272586616372495335436) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3326257) (lf 7231979457584931782704) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 972874282441424944) (lf 548869)) (node (lf 8191210140627843104918) (lf 1035944469373550603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 7527172402059630149686) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 6125039685380314759180) (lf 6778806307) (lf 6778806307))) (node (node (lf 79791760605869320014209030) (lf 3391851) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 1116992771199516696) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 8634040106774604464200) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355929156955920744490) (lf 7674755343157132083220) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5436219409) (lf 136347495104519) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 954848888547131420) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 7453151213295266594824) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 828753601236353050) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 1116987273641295883) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584834534455804051498) (lf 1053954470104891432) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865737) (lf 101164197134344) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 101166076461092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3227975) (lf 111063023288394) (lf 1597575)) (node (lf 12013838499) (lf 1035953265466703883) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8634031089679745056822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678058756990325784612) (lf 7010555458514021908492) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 954875276826345496) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9150548943038434689100) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742765) (lf 6272631657866327261206) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570224147) (lf 1026906483658555403) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 9150503880653881835548) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 8191029983444245594120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130775) (lf 6272631663363885400096) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671579283) (lf 1035927978913873974) (lf 10671579283) (lf 10671579283)) (node (lf 12819292335) (lf 819749694074175532) (lf 12819292335) (lf 12819292335)) (node (lf 136354006221000) (lf 909801896486158344) (lf 136354006221000) (lf 136354006221000)) (node (lf 3277079) (lf 828759099599880230) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 7969903274725300846660) (lf 2483200005)) (node (lf 125905692565637) (lf 918820090991050776) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 1117002666804314170) (lf 48933166948361) (lf 48933166948361)) (node (lf 65427854647335) (lf 828744804740546580) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 1117019159478976536) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9150611998930776129622) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 101165136936982) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182981044251920580612) (lf 109960223064104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633159703) (lf 918828887084204072) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 828752500516749320) (lf 52232775721031) (lf 52232775721031)) (node (lf 893021) (lf 1071957877122252832) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 125353654517818) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 7822320301741961707564) (lf 5033746499) (lf 5033746499)) (node (lf 761933) (lf 5682263784414951669772) (lf 761933) (lf 761933)) (node (lf 3178785) (lf 936839987327451174) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3408225) (lf 999917871512141912) (lf 188423)) (node (lf 127005338427555) (lf 128649974317080) (lf 127005338427555) (lf 127005338427555)) (node (lf 972891882211803272) (lf 1053967664244621370) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731273269289) (lf 8191075026037589147668) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433735) (lf 94567328481304) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 7527046286976412385308) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 828739306377019400) (lf 16040845519) (lf 16040845519)) (node (lf 15973843152) (lf 972859989864153110) (lf 15973843152) (lf 15973843152))) (node (node (lf 84023517546408279781031942) (lf 136348770959400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 112155286781992) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 8191102041038283653128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326211) (lf 7674593222366639472676) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 1053952273028038728) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 9150539918246993887276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038159) (lf 5682272791614206427148) (lf 14967038159) (lf 14967038159)) (node (lf 3326251) (lf 855785095679164458) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 104465953243198) (lf 286739)) (node (lf 2214830105) (lf 1117009263874179083) (lf 2214830105) (lf 2214830105)) (node (lf 8412634141899923931268) (lf 8486403093894271664182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 720652910891106316) (lf 15369789635) (lf 15369789635))) (node (node (lf 109960357789828) (lf 3539307) (lf 109960357789828) (lf 109960357789828)) (node (lf 1400875) (lf 117653516009496) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 9150611991234194735176) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411962059) (lf 5903651740395191353366) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 85770966990876) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842879504) (lf 1053928081825677340) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 666607518621007880) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 7453250302382673575962) (lf 958549) (lf 958549))) (node (node (lf 10330573015638421454868) (lf 900819990092513334) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11584834533905444192282) (lf 1035944469373550632) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973286937) (lf 999900281473581064) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 909817289648947236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3457353) (lf 999917876880851032) (lf 1335443)) (node (lf 15235080355) (lf 1117018059967332363) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 8634040096878999814198) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497435301) (lf 101164465569804) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1117004865827602456) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 8634112166567665778764) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941739) (lf 7010510428015306260502) (lf 1941739) (lf 1941739))) (node (node (lf 14161191059) (lf 1053928084040663068) (lf 14161191059) (lf 14161191059)) (node (lf 12416606373) (lf 9150539909450900865052) (lf 12416606373) (lf 12416606373)) (node (lf 121510330785941) (lf 693629116385280008) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 6494001599448057430048) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236557) (lf 1116992771199516679) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308705) (lf 8412535047308448284716) (lf 12819308705) (lf 12819308705)) (node (lf 14832787659) (lf 74773770584072) (lf 14832787659) (lf 14832787659)) (node (lf 3490073) (lf 882806693175001126) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 1071964470836527172) (lf 10000343173)) (node (lf 25841275035683) (lf 1035913683047514136) (lf 25841275035683) (lf 25841275035683)) (node (lf 57729796874249) (lf 1035940071326974010) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 6125012668180596998164) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 9060024331) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 85765799608348) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 882787995034877974) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10537312389) (lf 112159514787880) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 1035922479140667432) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641470487) (lf 7969732104954111623176) (lf 52232641470487) (lf 52232641470487)) (node (lf 1941725) (lf 7969876233336327274528) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 128651921014842) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 8633977040986658373676) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 7969930279830390702118) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 918828887084204056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 1117021358502264890) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500509225) (lf 101165002440724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695919) (lf 9328607256) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 8486276978811053899804) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 7674476113383164837896) (lf 5436448841) (lf 5436448841)) (node (lf 15839396016) (lf 828750302701420570) (lf 15839396016) (lf 15839396016))) (node (node (lf 118209782210711) (lf 94561892663307) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 136347495383080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 828755799051681800) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1026932874555457612) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 8486529189186280128556) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376071201) (lf 7231799293808627335180) (lf 6376071201) (lf 6376071201)) (node (lf 3506477) (lf 7969876238833885413418) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 104465953521726) (lf 1106053)) (node (lf 10805813393) (lf 1035945568885194763) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 7896125297933001785398) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007331) (lf 7969732107153134878732) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 136347495383064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 7896161338824648720460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458690250) (lf 7010456384819777716246) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879587985) (lf 819740903148535836) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 8412616103305648078876) (lf 1450159) (lf 1450159)) (node (lf 1728707) (lf 6272568599774962565128) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 909828290133966874) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 918834388870463542) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1035945568885194792) (lf 1564735) (lf 1564735)) (node (lf 119311441764553) (lf 7969849198544423469064) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178773) (lf 7969930278730879074340) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3342667) (lf 882809985267433534) (lf 1089541)) (node (lf 1351717) (lf 1117019159478976523) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9150611981338590085174) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062975421309026468) (lf 855760901994168332) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416781) (lf 1053958868151468056) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 8486466160781729382484) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941733) (lf 828755799991205910) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 94567060045864) (lf 12013756563) (lf 12013756563)) (node (lf 12349489316) (lf 8486529180390187106332) (lf 12349489316) (lf 12349489316)) (node (lf 119311307415701) (lf 6493974564656153624584) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583272) (lf 7969741125347505913888) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 33537319477269) (lf 112159246352442) (lf 33537319477269) (lf 33537319477269)) (node (lf 12752191664) (lf 918828887084318764) (lf 12752191664) (lf 12752191664)) (node (lf 14161633435) (lf 8191291192222633558024) (lf 14161633435) (lf 14161633435)) (node (lf 3244315) (lf 972878685722574886) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 114356189265990) (lf 11074117765)) (node (lf 56628003282983) (lf 100059182333976) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455598217) (lf 1026937269984591930) (lf 114912455598217) (lf 114912455598217)) (node (lf 135255434215590) (lf 693635711173345300) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1187975) (lf 136348502523915) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 963856087935942684) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 101164465954828) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 882787997316579350) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 125353386082344) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 900819985864507432) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 6272640657369000624136) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652350) (lf 87967910117408) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 990879889489084556) (lf 136347495383051) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1017928978064244931) (lf 8412634126500250615852) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 14832804045) (lf 7231790286609372577804) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 972868785957175334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663461) (lf 1053936877918584856) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 8633995070778330677320) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757233557544) (lf 882786895523250196) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2214731789) (lf 116557292929048) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 7379517370382741323804) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 5682263782215928414216) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 720660609754202138) (lf 811091) (lf 811091))) (node (node (lf 963870386419851398) (lf 918828891043889196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1515703) (lf 1026930672914726952) (lf 1515703) (lf 1515703)) (node (lf 48934106603545) (lf 765686710423339016) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 765702103586127908) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 1053954472319729740) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 9150620983040286703660) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585318752055656480) (lf 675616916899020812) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3244337) (lf 101166881488944) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 118759604551750) (lf 1597573)) (node (lf 2885984291) (lf 1117010364392734806) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 9150503894947532996662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7010528436916257636364) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1026930672914726936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301387) (lf 9150539935839179931724) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 7010483406417541988374) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1204243) (lf 85771235573788) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 7822338307344378200092) (lf 1450129) (lf 1450129)) (node (lf 48933972254741) (lf 7231799291609604079624) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 936833390257684506) (lf 974903) (lf 974903))) (node (node (lf 10404224882845061103626) (lf 963870385144250422) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341791) (lf 1117018059967332392) (lf 4228341791) (lf 4228341791)) (node (lf 1117012018962530504) (lf 7674728314962298044424) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326229) (lf 1071946878650482724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 972881980096708670) (lf 4630585349)) (node (lf 125905692565667) (lf 85764591550488) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 954873077803057210) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 7969903243938975268876) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307602444) (lf 1053959967663112216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 9150611997831264501844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 101165136658454) (lf 15906676909) (lf 15906676909))) (node (node (lf 46730922074131) (lf 100059182333963) (lf 46730922074131) (lf 46730922074131)) (node (lf 12349374612) (lf 9150638988642703196188) (lf 12349374612) (lf 12349374612)) (node (lf 972894631594852500) (lf 7969714090555602108424) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712122584) (lf 101165807747104) (lf 16712122584) (lf 16712122584))) (node (node (lf 85837127663781805736280076) (lf 116557561364538) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1035922479140782124) (lf 1597507) (lf 1597507)) (node (lf 120960373571738) (lf 8781623031379431981064) (lf 120960373571738) (lf 120960373571738)) (node (lf 3391773) (lf 882796791127900198) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 1071978764487606342) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 116553870016536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211803272) (lf 1026938369496236090) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731273498697) (lf 828750302298767380) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302667) (lf 9060024344) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1116978477548240924) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 16040960209) (lf 82470351978518) (lf 16040960209) (lf 16040960209))) (node (node (lf 84022336846697872777953286) (lf 126450682626059) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1035927976698888232) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 7231871349203642138632) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 6272640672762163413028) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 963880280480464968) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 7896161321232462676012) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376054863) (lf 7969660049559096819724) (lf 6376054863) (lf 6376054863)) (node (lf 3162411) (lf 7010555475006696325162) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 918834384642424856) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 8486457146985404858440) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 882786897804951572) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 126452897726488) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 8486322014807327686684) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 828743704423596040) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 7010501423015074758682) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 1026915282369413164) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638710399019) (lf 954875276826345512) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882073) (lf 7969786148149640167432) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 792723701350400036) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 963886877818667092) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 1026920777309962294) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7674728336952530599984) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p41067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47be03291ed886e108285ad0b5224547ae07f84d70c82476a8f3d1e701a547a6457884509e9479e3c7918501051e563ca80d2a3cb14dc2d451e380ca06040b051e18cfe11ba8efc34104d947768c28848a3b70a2421e876180ca1d828ecc2a9061546be0c091aea3af1e2c06951d5a252097a85ad0b50621474e0a88540913b22dc44e86faa3a30c6c1dd51cfa30a1fda8e6c4b109fd472e0c080fd04fa0b8c3ec513980ca00fc22480808fb301948b388630fb2097400780052271459e032877b0f52459a8aad15504c5204e4498812a39304a419c47e590c61f928a0c0a32281471e17d86dca38b01bc101855b02e5207e44f881ea38704a4895482d902e20b28a7d14f01a547063c680d2a27f0e0c069913f033146fe17d86e6a37b00ec03280fd035a02043cc8142a377461c10951478446451a8dcc06501ea02b404091b7a30a1e0a8dac12502bd0a4e1c18292a22701c488951b3a33e0a2c3ee88a8a33f1c2c8cf51b1918a202e45b880aa35f019407e81e10426057c8ac87caa21701b4027910aa33701b48cd51ad9096205c3c447878fca218c3c35177813e04341669176a35708dc19e51a985ee09b28d3c737234b1d3445188b711691f7644c87dca347036407291608edb1db442a511385ee444a8d0d0c70bed467e3898736914b229c45247938f26034a8cec85d10da2322427c8b7109d466e0899160a3331c742f08758a32f07f41d551958cba420a8c9d14d07794646191839d07114536085914ca31f00bc00d824b06791e663cc88b10ee9463627080f0a27b0d5c1d5476982121da288dc0d901be446a895c06f040244aa3f0c0d3227a1f823efc8af0fbd462e3f98310a313088432282648fab227c3ea51878f96461644f8776a2f701a413e917aa307042404451818302084a8bfc06701a6455c0b34809918620228bec0ed07551fd63f087f50619022e027808aa2f700ec03f478191621e02843c6fb0e9a421c44d517991821d6287fc70b21fe23063a69087118144c637d913110e145de02b80bca2eb22c43f05155a2aa1f528b5c06922d545ce0ef81af01a602bc8a7c78b115e1dfa3e8c2b306191da604f804d01791d9641680d30ed21e523adc7d10fb21d6c3b287731056453a8b8c78f01a51d86069878b0f1e1d6c3b08773104e453e8a78082a2df227c413516d8fb2218c415516b8442097a8b4c3c70aa2109a8b3c07f0006057a8b2c1c50671458e056830b0f021fd645887f4a2c3013c044515f814a457626e80f0a2b7455c0695153a2a6034a8acc89f0f49455e3d29155913e1e3a8a9c791215e057a8a8c0d30f260c3c3fdc7650ff5453e0038420a29b027c0e5911a8f4322bc3d0514b80ce00f407e8181229301fc88ec0d3223a1dca8a3c30300e20d5413647b991261ee289ad1350fa145160f3815ea28722bc3e847b591621ed28a0c2250549208e4578822a27f1ed489ec8b10f1944ee1d582f907791f5e09481708f4f1e9c44987d6a273057c03f91378f4244d645787728f93084c0a187c9226722c43cc51319186226a893c0a3224d44be3b287d8a25b2314443c8b7110d44ae1ab8170a2531f6406987650f25449e17f82a0a24b1164047512384420972890c30b223f034c3f9911d915e1e2a88dc0550179446606c911781b60eaa88ac0710606444e111826c811f01b4047511186fa1d02887c0710606088c137510d8e261d5c83b8734a123014c848510b8222022283dc71320f544261fc88078bae14ea3b7c76f100d441e116822f0e1102d62ed80b4a20b167439f476d8eda22aa881c5c9041e17da880c7150cc61cd23b8c8a10ee2230487fc7130eb1436686c8808a1fb1ca41bdc37b0e8143ee10483bca1f30c9419c50e58e9a17e487288b4a1ef1ca41bd8742a1eb429c01a50f38bee1c3c281886910a2148a878c22500ae092a877c71f0eb143b628485d921d7054429e47ff91861ffa874c0ef0bd5439e42790e5916e219a39cc70b0e71438e2e98750a1c305741a550df8bb6437635c875090a3229c42847af8eda1eba86dc05b0495436646188a08ed71dac401834aa1af213442cc8c310b1435618f831701e102d610b80b503ad434e391857d02ba1552868c2ff0539433e17e829ea19b175c35e84050975432e35985d308ea12ea864c5f5218f22944538868a18b18c43a7853aa187006c018840ca18338ec1599000a17f028c11282ff053d42f60368113011142ee10c81f7076d42e685c8db5086a36aa85cc44b1b7210e46d450b7861a42d63e888af0fe542ce06e80ed0431112e22584331b5d022e0368111011542c641490af91261e9a856c0e301d200d2855c70d0c5642a63a68875114e22e2853c22704521c22852c06d0232116c04550a38dce1bbc17d90a189ce03c22b3c6fd0e06159a84fc11103ea086284ec111213701b40445099822201b422c808aa12f04a40aa509580da044c046456b8ad61bfc2b2509383f20862848c06d022a115c045508f8a2614543838337211b09241208034a1171c642c88738a113176c3a85087918622ca842c22b0539420e38587370c4a42064518873916e21ca83fc2bb20fb1d343f68899117541ee39b90798eae41de450907591862302839c70b0e2e15fc39c50718e061bfc32b8651060a09b2837c70b0e321ce2836c50d0a1e00d2835c22b05fa09d239ac70b0e69) (ReplayFast.packedGroup 6 0x44d412e52a7864a0cda952c06f040203c2951c03908861224950c081253f46dc057529d840605c294dc6b30d394a669338750a4ef1abc93b52978036426a94ac01921354a4e3068630a42701bc90952918dca1d42947c2ed22e14a3607784fea517175c3a8528985f208148ef5287840a4282942c155025a0cda941c6130d394a062cb8509221149fe1e0841ea4fb1b4c078527b8a8a05ca91cc20100de48e293cc36706be1c22850c307214149de306869ca4eb1e6c3c152738d5e1a72938c2e30eed49be3d9819aa4b349640a14573a30a1e6c8ac8573010149b60918142a4d712240575269822a426a933c10f03a212cc05f52658092050a931c809116549861a083aaa4bf00cc207525b90da1e543b9882d24b54976853824aa4b7020c003841ea16f0b8c31f90b704bd49663d087968ceb097c3e987db103a20b444183e9084615d433a52578aa2059a92ac51f0289494e2ad8176a3c703fc22691e2a47f48fc0b8525180a2426a927c641249b0f04210524b8d6a0b5a924c2010fad491e27c86eea48b1f5442452438d661d423fac2e10fea0a52920d0a90c5148fe0998338a4371af4844520b8f424512902c10f096203022b9c1450ae605828fac119043147c61e883cf0e110b4e02b82d3097203028f7c1eb10d947ae03f91372289478e26784f4a3c3013c84d51db9172475e43585f4a2c70b8c13b80f900860acc8b151d586e605ca8e5c11909fd46f63fd8310a37306048a243738e5e0db21b5c36b0e020dca8b6d16d08411e3e038878ea2c7025c8b1518980d247528aac06922a945ce07b9172a2d302748ed516185c647aa8a5c4d1241542d617190b48eb701ac3ad50bb83c2452a149c09b0525230e04e91e0917f027490248bd85de47d245dc06b231122de2699168916b048c8de48b1812e46e2457c5d92175229e0f0921a913f07848f1489983c2472a44bc4cb23dd225604b91f088971134225408380ca020a03fc06500fd0216032808481030194040408780ca021a313c70d0c4d18a6386862884bb01a412e40b1812e02c214ac09b0529066e04c819a833f02640cf442380d6108a210c06b084102b604b80ac88db0274236441f80d6107a213c06b084d1096035842484c301a4130426580d2099212fc06904bd098e034826282cf019c0b3416180ce05820b1c06702c50596033816482bf019c0af446b813a11aa057c097015d149e38785268a4b1c3c29245238e1e148a14bc09b052d11be04e846e8e6f1c2c39b473b8e161cea290c70f0a41067604c819c8c571c3431546238e1a188a312c70d0c49224e03791609007229c40147ad914e1eb243ac8a710e9224645b88b4907722dc41d47eb916e1faa3dfc8b70f7d1d7e44f875e8f9f227c3e7479b913e1e6a436c8af23ad20c64578890903322bc4184811903220423f8c8190fe11f1640c87c48f6320643d8486b90da21aa42ec86d10b921564368854908321b442047c390da1f0a445c899111521fe44c887e907f226441f482f913220ba43bc89910ed1bee46186fa910b230c442487d918621f240bc817112d220e40b88829097205c4254821902e2082431c8631129220643188808f9b224c3e6475d91621d7240ec8b110391d3645f874c917322f43a648b5916a1d32459c8b30e99226e45d874c8ecf22e43a646fb91361bea00ac76700291d8e3b180148ebf1d7c00a475d8eba005291ec38303d20bac1d2512380d2448a8a2c12500ce45120ccc1df033146a603891a8a19f028c86750d181464342062c09f0189030604f80c084db01c4136447d814a11f213ac07104e909c6038827084df01c4137427380e209ca152c0a305490a76051829c853f028c14f42a181460a82842c0a321090a8e05182a282e301bc0b8417780de05da0bcc06f02f102460368090817f027c05f40bd813e02f2061c09f018505d6037817482e701bc0b9408d80da02320d4c0a1035148ee392873ea12b014484a509980a64262835c07120d548e6183918ca46f1f2c109517b83be45ea91ac1f50faf01bc3eb41998132048c0d68198a377186401a517b81fe061c0d691bb22f51fb644c87ec8eef1ddc44f92338fee0c42918c2e5062148be07f917aa45b01bc0fa8170a457166c914c7270e7d489e081830aa36b07a40348345236948962f592238a2216fa910c6b505b120564318814906f205c41b521f89f212ea3d9c8af0f65487604b80f90566010c056521b824205ec0af52198062104a90bc0a103fe477a90ac07103ea0d640b8521383ea03c2908c22304951f863f082968f2301b4028808c81a71e440695183809a01b48c1520f80a24272906c0512179477e08d87a589be03c2044c025003a0222049c05301251e760a188930f391e3e03280d300ca1e3c44f87a523be057a8f4c8230ee51e2e06991e90f15482e032809d0eca47b285ac0652169482623f84fea40f09f4188478d81a620cc3c65205878e4782901c70b20f545568aa80d2a2470ba489150878b9e421a900c11b23f947fe4128833916220ca8fec0a305ea03c218ec31d01e147ee08b8218a2af034c8ab8160904f034c3c5878f115e227c3b988270102001c20f51f980e20bdc07851f583d202648fa51f7918a1d523ecc3450fb147d609291f3868a45fa8f8c0390161476e07f84d123b542d613e90b4a3db132403283c723d9)) (q (ReplayFast.packedGroup 6 0x149a20ac95f092a12b49b886b70d82102e205801f082912b64f2895f140e4cfc2568e3f87be4c8451344ad93ca257c50384950b024cfc04b809b1c763fbc1658750892b27944af8a070b02171499f809d012e026c4c19373144e0f7c3558e3f208e38ec7f78751013a025c256868d13e628cc277849521964c1271fd37313ca257c5038581013a025c7ca937100be105425384b91c7d3e569b98a2713ca257c50389830b024c3404e80971c2e3e5402c84a908294dce35b937193ca257c503936fa67e1d429b6c3cd08194d9e3828636a687215445c5341a6261d422c4c58912014cfe2e1809d012e16042ea892d0ba627cc27783db092a20f4428852726370504480495f8ba2142c29e41bba636228c8cf81bb12be289a995c6a326094c6e0dd8a2726361aa44f985d3110e4c1c3a8531b910e4c1c3a8883b0e16170c98d8890a653213c43986230dee1482990c6b70ea1125e2858540890f091419e41bba642228c443883b03764d9c50386b7267e0f6499489f3090e1a949a1448787b2171435b809d012e125c31885ff090d4ca699f83d92642228c0dd883b26ce281c2e286b70b0622ac43585d32656272c4c1934f01764ca24e5c39113954cae99f83d92642228c0dd883b26ce281c2e286b70e16224499589830d4e4d0a995d321114602640dd883b26ce281c2e985c50d6e22ac435884f10161efc04d936d125a02ec9a0932aa6db17149adc099012e41cc0df533f813a4c844518099037620ec9b38a070b8a1adc2c188a120ea221c427880b0136148428086f70df24db44f9935b14661a1c3a4933ea6b7174c389860d08ea16e49ad8696a6db06ec99088a310764d9c50385c50d6e027404b84990d4a1ab451989830c1a4dae1228632a6cf027404b93670a1617442a083d907fe10144f289f326d313bc24a53678b86171c4f9850b26cb10142a05321a6422794389858d0e714d8e397856ca6c31cbc1b753218e264c840dd87130e72160c2bd8a07142e4d7e1ff935d8a1214fa9adc6c30bba1d529acc89b11161a1a9abc7030c6618c402f83cf08194d4e284853c92bf19ac4af41bb83764d4c2e28a06a6a705449a9892ca6ab101431b53538b9206ea9a7c92d267b0e4c4e550c58bba16ea46ac60d0d2d06ee46a8a070b0604f499a813d037623545038583218a027404b809b0bea177499e88a3101620ec42788870a461bdc37c934f0e92125c34389f314664d462e984750b714d3e04c809b267d4cf646a933d140d4d363e188b8a197221441c50c58a0214442918a17109e178443385f491ab23540a8892d20e7083c48048d583761c4c48085910bfa431c39c41bb83761644480447187fe43120ddd0cb140e1c4c2388735114622ac43581bb269616da0ddd0cb140e1efc09e8099012e17c40dd85b782a224b2238d0cb140e025c839934d0bba17842f88a1708e2174428585bb0b7214dc2db92c71c2116de095805d039212a405f80d9035111c627488d5012a026404e85d10b6e14ac2dd85b90256165c4f284ef0cd227cc51386b9098a11c431880550c2200d29a6c4e90e264d3439c45b7a08e3c742db853aa0e713a41ec844113ca117422089e52196281c27487130b2e240450b85e120e64d3645188a1110e41d43aa86c3260e1b9a9a5d10312014d2642a934791561ce299bc8510a45432e09e89cb0b061c4c99b84e90132027404d880b109e221c29185270dee1be41ec8487071a27cc3a490cb268b1a1c519448787b2027404d848707c21a1c51386b726874a4c51953418df24cfe1c689caa67b160c99dc7130e714ce640e8846a66f228c39c533590ce21a44279333914a148c37a8738a66318443078034a65f2214459532d89d217d2995c5830a46148409e83d92653076c262820909d217f2993c50b0b714c961f08a06863b0c5418e5323914a41ba990c56f0e714c7e0a8833ca60f1a84983531d8b861d4298dc09d012e17542e9892d13e60e5424b898309d24c6618d86eea62f469439a5315844a0a7a989c6b30d7a28cc5139305813a026c98253118d42027404b809b0e96171c4f986c10d661af44c18a33144e180c343888f0fe24c3e15e930d8472257a985c20907714c264528738a60f027404d86b70d5e289c51993058c061a1a981c323073a0e3a980c2ff232d4bfe034882b22de44bc97ed1710016097a97dc09d09aa21b297cc09f021603c205ac5db016a03c404f81d6a5ef174c2df52f580b202fa979c78110494bc614492ef878e10f4976c42123d2020a975c1f902321e92974c0670aa222dc8588166a5cb010403380f725ca229c973c7a10efd4b960da80aca5c700fc07f82890892020a970c6130d2d4b7e01f843108424b768f48080a5b7013405f52d9826248b296bc5e70a2216e296ac1fb026206a2969c6c109854b4602f824b0066054420952cf8c7a1b3a966c13703514b2e0fd8170a59307b41a2815ea58f04ac0f981c503514b16125832706714b0e07d8045091202c23fac2a9043e1fd2960c6e10ea14afe22d8090a57b08142f551bb8c3646ea95dc61d0e114ae62ec8750a56f0d1491e5299a29a01541689298a56b026c17587e10f2a004c959c82d083d44fe04d82eb227d1f8604d82eb07061f828dac345236a1e9c12e52b1824649648da52af8966073c05f52ad87062962955d1f108194aa60e78750a26b) (q (ReplayFast.packedGroup 6 0x171c7bd85d913da160c991c76721c3229499d4f7b8b8e1ab41c8809f0142076409e81511ecb3a9c4f64efda6461d9a753c70b0b0622e43b38855266527b638588f91336469484548f587221c2c04f80a111ea265c84588a513de1d9c2e185c503b205444f649ef814a028c35386ab13dd35260518efd1cea0e0c7b28d4904fa3dea73acf731d4e0d147af4e6d814a02842e893cc9a0334040c283451cd9340668081851ce937d639190e09367140c2bb8522926b4e9c07080df01aa00640158df5126a26cc2e88a111d72243484d821904da259c0a0820f1df3396c67c82811cd126ce9d38df5126a26cc05280a1276a16f42df8a230bba14042858a11121a1734391815d0aee05042aa90d70a453ae6014801902a937d677c85d513664f244c4809f014207640a893b5121a28442c2809f0146288c2d1815d1bea3aa41578eb89dfb027c05180a11bf23bec1568efca79b142c2df53cb813e028419a81d8a793027c05180a105aa0b6c1d9874f03ad3be604f80a1066a17540ec4e919df20d1474853c7807201fa9e2c6bb05b1203e445880ea787226c43b8622a783027c05180a11bfa3bb40da8e50a5df134497753bf848a0b6a9dec39d12314cbe9978682a7770d2c4568736a77323043ab539587224e524f7c9f724ee27ba72ac705067938367068e54a74b1c649dc4e0da74a39840d88e0c9ddf202c400476b8ed6231a72ace551de1394e04f80a11dde37fc0da8e52a7730d2c39c88ad8ede22b29d8c0a501461a9c35593b113594ede2ee839d21fd4ed605280a124454ece01c8081236e22529d8d27713494ebe2c18a0aa75b160c4cd53ab8eda148a9d4c7270e854e9e01480df02e14cde99b8766a6874d0c29053178e164c5a72ace55036a38029d2c1ad035e3752708c1b11c214e8e17e822b04dd4e8689c939fa26e057a9ced39b044646a4396824b0d6e182c31883b1064a1d44384833906de14b40e69096a7370bdc9c8539980b203029cbcb8d16fe0f745b953958d4e0a444598809070d4e4e11882330e114e46111826ea71f13441e3842723fe11ba9c6c64508494e2e0929156a7130274269886ca70f0a247dd538585de07c48b84db78bde17cc6db5383821a0b0c060538183fa06a29bfc71b0ead4df608b937b83ee03c29bcc11726ef07e4078537585ea0b049b9c22505394dc68408736a6df01bc2b550eb8a1243aa9b4c6030c514d6e24184811bad4b7696e841ea69f377c0c28dc48f33050c3cc8080a69704640858ddca68b00e424180aea68311342218ed4a67f1ee43c280aea3bb477427a533d90d622e292ac04924a94c9605182ff01e14c6e181826ca623111c28f931101014c4e09081251b8d4c463cc8144a61f12d435d80c0a61b1d743ba515780ce455a985c05f00694c1e30a93058e5a1c228adc2e1043e0aa414a510989b218f421050f383f604c40bc507383c2456c0b250478de61d527f7c2d11c7f04340604a37877228ce0e68750944f0e7483790770eb1285e17c83aa940f41d43aa49e58e9617843f789e513e70e5c98549e58e9615c48794983841217da496c6010c49240628185710a4521f643e88708fdf140c3f7488d8bee20f643588c88fdf15c48cc852310a2231a3f4c7290e811eb628885ba8de304ac0d441bb907a24b499e81ba882b0c6c1de41bb8376105444641bba08e06ec20ad1090f861fa20ddd1090de2281c38781bb208e22e20ddc6f1140e1d243d687ef0f8a21bc20a883d125a06ec51b922b142e17842b8934a8fdf44243f4c83d26b624b23d6c749221220f44968099012e1eb498d81c08f830e5c8cc47ad907a24b483987c510de1f0442887ad0ade442441e892d037628dc2fb85fd0bc2285c2cd890113ca0504293844303291bc6884883d125a06ec51b8099012e1bc43a487e90ade166450b89010bc2083c88181bf0f7e219a3f4c6f11fde10543f485d713e61aa43528a27146618341ff86308fd310548848e3f144e1aa43f489f307f2150a378d109208e22e47f787ef013a026c37889832689442641e85c91259260e823809701361c34513860d0c6608dc12282bd1305411e41e934e9fdf20f449686a10d6e4c4c51389f30e1a4c142e78a3311721ad41ca89829f2b0f642904e3f882a1adc1ff853b0e0618c24e5c7272221223e2859108907b175441e93110ea120f62ea87510d421aec35b93071306289c44589cb0e1a226a3f4c09d012e1d4435086bb0d6e4c1c35c8983144e223c44689f30f8a210441e9325093112563578750882b279420a933f0ba2281a20ac4151086260a20ac495082a162450344159396105409e89e51f2a38fc3f448438d761d422c4c50b0a75125624a8843140e105429c858913061b043a84843892a16244c186c126de27922c4c9e5082a12542c48a071f2a272c4214f95a67e12b2421c9e507b2105409e87e98e1e17142c085b7a686149a2c4c539080a3e5451386ab0b121aac04b809b261d16263f488852681125620a89f3092a16242e785b690731adc3774589882a27cc24a85890a720f6404e8097093220e442188850f8a3fbc1fb8a27260a28cc41e89830d6a1d4241ec13d0132025c41e4fef882a125429c805d2642103a41ec83d1f2b0e542db483d838216da2c4c539095b1a843a8449593e610541ec813d13ca027404b8a070b964da441e88510b12) (ReplayFast.packedGroup 6 0x24663a080e301be029405086ff0bd61702475c8db014a02844b68391276239b44cd870f0b8a22e442a88f9133e23ac48085dd027a170448ac707067123e646d80e101be03549da85d5075623d610c83b891d74ec41c885c50e1e22e442a809f014215c428184ad0412148c09e81d3123206b472944ada67a17da1cdc323073a4e5205ac6f7067e04f429240a9895a02a4736839b0e16029405088eb016a170c2e288f921164ed42de85bf114227fc2ee850110b2434a05ac391016a24542c188f4922b029405189ed0d4e1aac5059277140523d610483910e16029404f891510d617f4274906f1146224435086ad13de176c26040b58722038c07080df0042027c05081d3016a04f447a86ad1ec923ae46d839b124a17142c1891510d623ac491820906460e4438580a501460ee41cb9395125e49dc49486ab1df9248e2c185c5014a02842fb85dd0b7923ae49285c50b061c641c8870b0ba6382449145f98d5a27ba1cdc3910e164ec448c8961275a266c2e288b910d6027c050839b041226121cdc5c51a6902a647580a91cda266a054c8eb0b9212b41c8870b11b64e9c05486ab1122228c736906f0af627fc05280a10a224edc2e040a98e3217241c8870b014a027c04a80a30142264445c889110d6228c84587390af602a44cb9277126902a619185c905224e547858eb71c3a3fa41cd8399015206bc9c584c909a617e24cbce6d275d2646052809f01461a8435686a713de24d493b8a0b0bae101426149359cda280a475c5c9095a0e4438588db014a028c2c1893511d61c6439c88a31142224483a86a10d4e1aac515869b134a1b0c3ab48eba7623a9c0a088ea92fb1b443744935814a028c93b85830b920e44385893512fa41bc45188910d421a9c4fb875092fb0294051927707221c2c9d889ad0e9a0a443f88feb0cde19944c889a90d6e182c3198631046e0fec15e80ab132d258e448894191461cea49ac5c90b060e4438589351122228c8378940926b029405192770d4e258a48ac3910e1622ac45c906f2761239e244852691b70df449a88db1382256c256c96d1a2e245447383930b9212b44e848e78e32239c736897c92ff0294051897e91cf24546a4858b11cd35262e1934911ce029405081410a4614042e0820f0bba4cd42fb4d1792da1c644b0897d0b8a160c39c88ab10d6345c1048d358bee17742ea80a5014216f268bc09f19cb02844c2c5d503ad25fe35486a512fe49dc4c249d18e162244451908b11cd273604f80a30d7e4efa4e0c8db12e2256e04f80a306364f124a9c74f05b1236e1be8935274e236c4c6894512a6253c4b088a312b626fa4b0c09f014217640a881d892b7213c2e2809f014217540ec93b5027a24044e04953920a2514385891f072a17248d2894f8e3241bc39b856f0af6160c33289c1137e273428489138e5615a2482c0a501461a9c35589d124ee271a46dc37d126a4e9c4a988db120a253c48980a5014649dc06f80d512b60cd410c8e15123224bc9de83230b861c2c9ca495b92b60384015826d01463d7c4b08f7104fe3dda4b0c0a101463bec070802b04da0eb41d98df892b70384015826d0146256c4b08ce51aae0a1c7d24ce5813e028c13c8d491a2e33941d683b31ae234d41a281af1231258606a929492b7028c0508f0504f63c4a489cde71225253e48288db274e0df449a895312c2253c153802b0032092c4ad82391252379e06f80d50ba23ae410c8e1492b7028c7bb494f854e00ac00c824b01c209b41c880df01aa028c4a0895b06461aac6f38387072e39d42e98219129d379e2e1870b24c528a6385839d20f52586153802b0032092c070826d01be0eac4b089a50cd60e744a049a5873a26924b0c09f014602847b98fa31e1a387c159827b1fbe244c1d981af1e75241646d874f274e0df449a802b054e029404f801901460a4448283ad13ee49dc34d824b0da2379c1c18e011452256c32e8960945319943358a289c0338dc1578f889bcf0a9c015801904960384136809f0142379c4a089a50cd608e47814de79bce0abc7488efe9bcf379c6fd83451c0124169d3837d126a254c07080df120a39724fbc5c307221c2c4d687190ba2174c9d789f71c131ab46b6d3090ecd236e9d3837d126a236c4a989049a9309e413b8d6c94370abc1548e26920b037c06a821891b74e9c1be893512a60e443858d49120a286c19a8e1511b6246484583231146202c1ce83869bf339d46fc8918929f027c05182391226238c4a7820f01563822482c2a705220e0c1c289051435394607180df014a02849da85eb0b79286e05280a10b7e39b43838eb9067924160528019014600ac1259277120a26b42c893b5274a057450d4d499ca20a44153809f003200ac05087510d721abc35b89f7125e258c1258d4914553946070802b04da029404f80a3014237f474a8f051e1e394477d82b31e120eb494887511e1a1ae478883450906265a728c0a301423bb419a8e151ca205ec46d4f278c06189272ec3ab0775385605193c11c2a06bc0d88e5c9c2b4f0404f80a31b9e06b47044df9813e028c70a81af1e4d352605582391bf1254e06a8019213603841c880e301be008404f80a11ef623d42ed80b503b24f2c1d983af027a05443a886a10d7a3a9c070802b04da254c4cd8a0304723522753c5c51d4d3dee1c8870b0d5a)))) (q (q (ReplayFast.packedGroup 6 0x1b46a084351a79166e1be859b0e821c9490c88ff204201c47748fb89f471adc3184f6787ce3cae40e8774930b1aac4c24edd80de01b482e4eb3886e110c80c4d278ee6208c20f4925a5e602ba2cdcd27124a13a403690fd1d66166c2ce846107b20df4693856f0e821c44392921920423f8476e8ee98c8240ca76ec9a7140a28542e2850302ba3d9a759ceb3124a0df43a092191f4610dc8104eb380e201bc4c78f2b06fa1d04392921913c63acc76e86411dd13cae0ae89cb13bd39ce13c827d1e560ecc7be4d27a0f62494274806d1ce6435c9d38d2700e2419c7ea53a79a4e01b486b8dbaa0f7349c49290d720b301b46dd843720b13f2e03784371db606047aa4f898a061482739c465128d349e038938b06fa1d0c9d4907b21ae1c9447d8f891a4e39cc2a58fcaa7171ca41bc8f0ca5bf0f0496f536d80e201b4219844d1ac14d9e2b8858113bd4cd613b82791afd4cce8e7830c9e5701bc0368ea91a9e06047954f3780e201bc0368d651d62060479b5295a52a15f42c789dea52b23c42bc88faa50701bc2848568a43303a407287270bd524961be8924a0cf0a0483351a5903a0f92739c07100de3acc73988de9f13237c7c488e89a4f01bc0368dbb1a4e152c6d64925924a435c037856b00e240bc8108ec51f72152c39f87250e52449650a899d04b2255286bc0e901ca01bc2f587270a2215a283dc0e901ca01bc83d9125030a435c762512581d2039481790d7a75217aa83dc0e901ca01b49d490698bd6363a7fbcd8d0306346a492cff71249417672f905d19fe4196037806d20bf05ec68d505d80de397c0368d389cbf397c0c081871c8d397e72f817d1d39415613287a702cd40ae844892a9ffb03a406b84ff1fbe438a7fbc0e901ca17ac2ac91109fdb05f4760492586fa24927f4cfdf1fa314d43a849259fa2249407480d7205613fc7ef928a9e8706047a14fdf81d2035c35c84fe9fa324944e585a09f4701b46c7492586fa2492739c2811dd124967d180e501d2166c2f58fe10fd224a44928fd11fbe1b8c36f83bd00da039406b806f04321d440e68d8f1d8a05f4739492581ca03a42f5806f134e249450a4fe180e20df47dc4fdf9fbe417431f905e9fbf190432290689fa301c483290550c823f427d1c0e901ce03941be87e911d21d0439385eb075640541ce88ec9b0309dc6c04efd9dfa434a730c3451cc13e2612c88fe9f0712bc3a84f7b8ea217642ed840c9ee701c421e82811f8d3dc678288fc9df301c40368ef89ecf155486b85209a9b3d9c1408d4c9ecb060479f4f5f91fe23c420d88fa9e77237c4aa815d12793c4613e82791ef13c3e35f824526ce0cda786c07100de0c941b84f0984f236e2782c0711e07182c32b4eff80da361c13e8ff69dfb21644324efba13600741364eed8ef220a421b841f000e0202769c6930d2a194275bc2e325fd3a9e17191888eb71d6c12f4e958e061c1c11a4e918baa076a73ac3c1085a107a729c2f104bd379e0268de69c6f014c8924e3581ba036c36e4e27824606c40cd4e2185ce03e48b84e1fa20e09b270ac06703de1e4a704c3d50e11380617482649bf3017420784130a6e11926f9c1c90de137be0f681669bcf042404647e7852a1f9c40b86ce9ae3139434783d508f9355e45188730c4535262848d358e5e1c2250dc6a91435345e027808e9457180c3114a1b87ba19a4311462983ee4c9228ec6f70a3a18a23f7c5c50fdd27661ca89d894171d3c501c1d703aa015406049fb88ea130a4fbc60b0c6127be24989ed908221e24f5c6330c62017c9b649d98d5a02ac44d883f093527463978562938f0ca40a6833c93831b0405d82d8937f0fc42018034935b006c90c499f80b203124c6c0a501464a0a4b8cd5b1f5e253e2188fb0923f1b1432449059f423ecc33f8fbc91f309647dd42b192b602a646d80a911f22764385898d12e224149d38945129e267c4518891072a247c158866b138e26a635b89a58baa1d42158c09f01463fac1588e32933f171473689be932f1c2c2c685c91ad9262642688590aa9248e05280a30dfa49ca475c5cd028226ca054ce6d015223e449188eb11b6029404f86b9131226462e984c0931328444c480a5014613e44c8927712da28f24c8c96713d628444c4802d003200ac518841104960f7c4c8496d8b8a1c3c1cd4923815223e44c488eb1246267c51e82910bf227ec50885c50e1e0e4419188db132e25b44d2830920fd269637486b7076e28c41cb83e10c060e1c3148875101925b646d80e101be1b8c4b6499f93f6284407080df014a027c0168019014649dc3578a3108260eac34d83e1073a1b8c7f68e35055a3ff24cbc0a913f628444c488eb01c2037c052809f005a00640518997147a49dc3578a3108260eac34d83e1073a1b8c50d8fec932f02a44fd8a111312236c04f802d0032028c14889970d6e1b94518841307c23f841598e20932f08dc4cb899b8c661c1419b492391b602a447c89890bf228441c880a50146248c4b3899724ee1adc51e86ef05220c244cd8feb057609ec7d0499b8b8a1c3c83e499792ce27ec5088989005a00640158a310826092c1f0899184723e0a4c2c2390c552466393874091f3236c47c891892db0eac1db49358b364ea2497c92f1be612046f7492f8906121476949298e4a1d02492c15d1d89248e070802b04d9) (q (ReplayFast.packedGroup 6 0x367a75bc5dd26de01c403793df086e3f3c77183350aa23e5c13c89549a0f039406b88b7839a086237dc65927c622dc51286fb1fd201b49ee46fba05217749b7806f27b6341c37d844d1db240142a48efe8df7341c8299007066a1bec7e08e3d8be23d5245bc65927c622dc71e8eb69d1303fc13e82e310da455c3b9800300fd38f62ee936f1d1201c40378e3d087a40347eb93e51dcd38f62ee936f1d1210a407480d709fe01c403780631d06401c76d8fc908a203fc0f7827d05c6127425890511c7a0274269912105663e4a75bc8b727c619642ee936f00e201bc75b901f1d863edc7fc93e58aa23bfe13e89549d6f19642ee936f00e201bc21d8ebf1f623bfc2a48954916f4f8c32c85dd26de10a494a842901d2035c27f807100de01b40318d7f1b5634946b284d703de36f4217864104fe368424e84b11b6633c445b80f91d6d0d0e1a1910ca7ab10e42228d9a9d1310a494a4a25944a3a24741844d1d013a2621d84371d1128960368a251a0940a69ea93e5087610dc81453e5a03e113480e53e380da4a447f483cb27bb42e46d74fe980da4f6c85c93dd086636e2228cfe9208611448224fe9888e3fa29f0c431087a10ec82653db88764f6a9efc06d1a7e17c46da4db78bba01b469e8db71b554f7603690b91b794f6e21b843d20c54f661109188a2d70ba48b54f93866a3e4a3ecc1ed0fb14f5e3b8919ea7ab01b46c38d8d0866362a9e6c64511fd4db66d7842d1b454a0e13b8ea69b6314dc7ff853722c533be6d8848519dd458e013801708221af42064d859b2210bc6c24a078e6a281c450507b9b4210bc6de4fe98892416a7e0c0e501ae08640d581cb22c638f2686c3452075341e0388fc926da3f1a37dcf93089a3e421e5c3cb089a113c82d43cba0a6114482b4347a79a34121a1c64505e245c48b7842700220f2c1e4917f068e0d0c39a86fb1141289668584331a11196603684ed0cb2166c83d8fc11a1234345128d0a99f720a48b790af22e200240b04a25885203a406b84ff08fe01b42d485a70bae4d942848541093a341c036807119f634146878f1b0c82289451a4fc1a0f6166c32c84ed085201b47e08da91fd236aa83dc59b0cb201c4036856f0b1a16042bc907b141a287c51a92830e5e257c4d88fc11ac209644b253d38d8601c431e8655146a19bc4ae53d1885e367a6d2cdc3085e3692880c6030d4618927b8c9090e72440439d871111fe19a47b84fc18cb23f029e7c60b0c653f062148fc11fbe03a406b93cf09fd2896331866914494f3e3a893c18bae3ffa8b9c7030dfa15a26c0cd811ad13ffe0118017211205527e0c4ed00da3f0485c8db89f8301b427684290b3647946cf842f1b713d3604c91729c73039406b80711e9a3f0410c83b3039606ac7ff91631c714ef641987d2a76f180431153a785de1f6283dc58d0b0215e450f8a0d20b31cac941501b9fbe1d4232cc65909da10a407480d720364164228844920f6410c80c9052a0f7166c8f290411fd33fa42d450598852166c9e090571fbe166c82d8fd10b51406e27684290b3603a406b8431087a10ec80d904d209613fc7ef9037a51616a280dc43b0b3610a432c91e5087a03a406b84ed2032418a32cc4ed085203a406b8659086210f47458e7f203313fc7e5cfdf1f053c6e1e384d101d2039431d85eb0a8a4e9c213465989da10a407480d71d023a1427f8fdf08923e0c73b46558cb21bf432a4ef38bae4d4a759c1e11b8939be0f08eea8c97192c22484312045192e80c843d203513b6214859b00da4edc2768d87089a3acc80f864b23ca39ba325d3b700da13b46c3806f1d7e05f4226901f0852166c32585a69c1f025c01c80af0f061dfc8c2915910da01fc12a815e9c0706d483d490392063bcc0d88e0e920706d40d68e0289e71e840af44ed89da4ef422684290b3603a407285a70bd64162276d3bd088611349db84ed09e610a42cd806f0a8a240c9e78f1b1f96479476781811e953c6e07280d700e201bc0138017043207140e683af26421d4435c840f1d9e3efc81b88bd1e354f3e48193bd089e4edc03793cf02fa3b7a9e7d3b7277a4f362278e849c93061c0c08e48a79701bc750817d1cc5240e9de864b8886113c22693b709de10a42cd890911e61cec45188a9114221cc43f90750c96240c47e53658a12175c9b24903a0b6411420285a88c97192c47f89030d864f2638987548c971c54300864b0c4e09e446f490380e21cac32d85ff0c26188c3518902a78b11d434b53bd8b364ef49e0c58d0b1e24229dfc5450bd54ef69db806d1b5601c46b0806f1a4213b427984290b36039406b85a70a8a4ef469e8219075e36540f6834505de22f469681c7038a33ac6828097024245fa9dec4290b364edc0368dab0b5201bc69084ef1b5e11046cd91e51a0a05ec48488f30cd2101447e53b7886e10d421984290b3601b46de85a900da10d421984371b7a10ac6d193b18a6610a49d7c751275b009c00b86b90d6e103a9d3d1ff08d54bb62ec91d2a4eb1d4490cc0e9004e419a86bc3c708d534ae2e8875099ef018c1a282ef11a241ca671cce119f2337c0d78cf699c3338467181b11a5533860da81ad19c141ee05792750289419e35c86af08f9417612c8eaca06701b46c384351b2140860368d0f086a34127f0c013000a4bb27eac06f00da34a421a8d209dd3) (ReplayFast.packedGroup 6 0x10c421b8ebd1c7a3fb2058c34700f605f47a5806d00f60d1c0be84291c7a362c03d834702fa40ca03dc06d00f602c48198d8a8163177c03680b100f63612058c34700da01bc03d8d1b024201c46ad85df0852093c67380410c9611fc24e84af1b1213441e380b10f4634b40f78d8f2522364478d8d790c8209fc4ae40b1812e01c40368d5b01ce018c01288330f021d746af846d043a35bc33c8d47053e0a9c16080b101f235e2696c07b00da0d1c0378d1b0bbe048407480e502c215142a8906884b7010404b812103c2347c07b87830efe45643af886d04b6057a325c42901d2035c27f424f81d2035c8e6407b849e01ec46f424f8bbe10f421b902d0c9610a42ef843d01d2035c1279027114f127427f424f8bbe10f46be834700e23eec9178ffb00de3b1c090803b00fe018c04e84d1078e093c3d192c9202e0ec47a288a703c234b412a9170849f01bc76380711f76018c3ae8251049e454c0f081ed1e8a0ec480b4d7d8bbe10f421b8347007610a407480e701ae01c40378063004a1dcc3ba88190f02192c7dd8ec7205a048427f847f093a12c48138e3309a20f1c23680b11abe19e4153829f1fd535ee2a888fa9ae707bc32cc55102c1177e32c85df0c9619641a3806f0bbe3afc0be80711f6200ec21480e901ca035c0119023089e0a0480e84ff08fe12c471780f500fe1dd43c080af035606c40d48f149a1b009c00b87d9893a257c20645df88520d1c32c85df1a0e0ecc686817d075e34340388d731f9a415c804903d05c6040413e87d89ae701c42278f731f8e401481d82e301fe1f62686c06f1ae5341e07480e501ae3f7c10c908909fd217671c84430892415a2efc659068e177c79f885d1e7a04f49e5806f1d4201c479a8377075a23a41a28f4890bb0d1c32c85df027a01c479a827d2796237a2efcd0710ba34342ef4d739db2113c76f45df8cb20d1c0c3842900e201bc2768fc71db24014090922f04fa0b8c3b987a1113e15e482988cf0bbd352e28d81449a1b13b442e8d070cb20d1c038806f203a3f1c76c8121075a34348d745df83c204840c380fd0076018c3b987750f4221b4899889f028a151428d85df0b36167a42ecd07068e039401181ab035a21740d48f1e90bb0d1c0d58659089e217401180e5035121760d68f208aa71c5c2a9885d268d34f63c080ac9a5b456409088a704a21d7a683c4291ff933ae12288fc8cb301b40378d21068e361c32c8d071a7a0784090817b02c21ea43fd87a3085233ac6d484ed8be213b2675c06d1a7a03a406b84ff1a5a352c020804919d612c46cd4d4b88fe1e04036806f1a4204840388d6100c6347c67584b11b36128c6a58da71ae60f0c6af4d4b81ae005c05e82a700e201b46b08d7b0586352c6be827705c6489a68fc1b51a3d35ee06b8017058e02f2696c47f22661e04036806f1a4234f40bd8121035634b467584b124ca366a6afc09b04421d72696c0411a3f03dc0574d0780da01bc6908121085203a406b8d071a3e36a427f8fdf2111347e036806f1a420ebc6ca81ed00e235841d98d7d05c60d1468381071a3e45fc45e80971a5a071c6754d1f80da13342648dad1b4e16ac93a4d0781ca035c10c4d05a6de23ea681c485015d33de02080f71c051bee31887030a8119660368d870a8a01b421492951b560df42d34347885203a406b806d0cb21bec1a38cf71ea613fc7ef8d031d9e3412681c4291fbe03a406b84ff00e201bc03684d71f22340c6af8d1f1b46341c0f785510c8234ec7538d7b0dc63ffc32a8da5142a16649e94ea78c8209fc171810325fe109c00680131d4d3e4621480e901ae13fc7ef806d085e3b3c6874f8b8bae14242a04f4b80da3d2a7a9c34719ee01b47aa8f531b353d5673f8da3085636e27a9cda9088236ba7a5cd851b0d3bfe0388e818e56195a73fc43527a136c668f842f1a5133de0388cf71b6211247e68e81085239fc6d8844919ee1bec74280e901ae13fc767cfd11ffd3a0673f8db1088633dc80e8e81066a3e4413c8ece9db70d1444c4ecf80de3b6446f81811a0e3d4a741c72b0ad939fe6d88449088633dc2148fdf20ad39de15980b09b6333dc1a38db11c73410422790449b630d1c67b8e7700e23efc0378ecf08523f7c822828111be06046838f4a9a131adc4fb4cf79a1210f421b8431068e10a4037864b1cfe33dc0c08ed699ef33dc7ef8f511a0f341c3a84d098cb20d1c2188437087a34242a881ef09ae412c466807100c63f1474490030dc619549e6904e9a1301bc76b4cf79c720cd47c5434380c603f40c088cd121233dc1a143478df610a407480d7004e005c1a38db1081a14dc6848437087a13fc7454d0980da10a40138017081a14dc07480d7204213fc6844db18df610a46d88e83068e10a476d843d1f963a2a76dc06d1f963422741c34700da10dc21a8d0e868f01b47418edb068e3a0276dc6fb0852009c00b85371b62103275bc06f0e061bf42b64e83885238f607480d7203136de38387010ad9289638b87388df7289437d86590bba4dbc21480e901ae13fc2578db7252a01b46858e83086239f26dbc6fb0e9e10a451280e901ae4f0427f4a258df619642ee936f205228946838eb71b6e3b6c71e90529db710a40379367088e11348208ed90a7215244fe4eb78bba341c9b7842900da3adc9b3843b0866151c21689fd0a72))) (q (ReplayFast.packedGroup 6 0xeea7ffc6a30c064d627fec57b1ad927662e789d8944f1c7c5134fed89a24bc27f4c1e9227d1f860f487e0828f01240a344ed8cba13b2776c1011dd9388604b8e2091f3199447c4fdf820e0c427eac06927093f460f792e89f9b13649674fcb85de46d27e4c27f216d3f1e080914a9f8b03fc85a4e398d4638e2717c4e91c5d380e04f8e029cef010c73b4efb85ee3bea73fc43d1cfd11469f084509f8307ac0cf49fb8ba627ea7dfc10f261d3e5e26c938c9f2703ec9354f9185f24df27c5c1f90bd53dee35c92469ee703ec951429385d60a4a7b8c1032461230e26a88c2917f134445f48bb85da22ea45ac187116922c601c88b09a77132469d4d1f8082347a7afc18720c93d560fa8172920317144804f5382624b2a7a5c10b255d225607a88949e7f1c2c84548d58d6223524bfc6ad12fd3cf602a92669e6b0bf48424f218c8a1d6a78fc4e7060203c278dc5710a413c56111826c9e0b165c29d4ef58cc208e4355892c9dd30bdc13941478a3e051a413c8270002003496e4ee5844609c276fd1b7010509867f082609db3183435886329daf06049d34ecf81fe1d6a75ec70706e13a9e1e084229ca7043c061475b9fc21d6a700c2211c0138f681390350cfe3faa71cc3e126d138465248a450b0e294a127c24f1c223bd2717c43710b9383e396860b0ca10f2e1e590b888970f2c6dc844b1b790f2e9ed83ca9c0b0f841ef8b709c0701b408490a09b67116c6f34db182124b6a6d6cae715da0f845744da5844a092a6bdc50b0b75355e30b8034940f1c4c5034d3b878612042354d238456433a025c04b088218841f34d07826244aa4fec6b30c3211cc34b43698caa19441b4872b02f1233617b826e905f016405e47cf887e122402284cb078215f473a8825103a16141f245df8d52188a276c7150c02355c39b44538b0615ec4fe44178d52420a1a3c06f0ae2160c47d89090ad617742cd423b8c8a394a03dc06f00da01ec2ef8429068e105c6888d070475105e214843d00de13b46838ea4868f01bc03d85df08520d1c2188437087a105c229901b1dc9114e0378453095e3b5a276c43d086e114e0378ee4882f10a421e843700de03a406b84ff1dc90d1e03d842901d2035c037806d068e13fc2768d22868f01ec037806d0bbe10a42768d231fbe1d442578db084773f5469140b18f061f3c11d407b8bbe20bc2188437087a01ec82584291a0e0d1c417817d119a177c21e843100f602c4090813d085203a406b807100c6114c27f85451f1616a42cd8f511f8a07bc26b80fd082e455c80182f10dc6413a47ec5d70a8120be1a385df00f623f40bd882e9a1b071c05f482f885201b47aa84e91a0e20bc2178d3a91fb01ec05885df068e10a42298d0d0b52166c47e85dd1d6d343609e85090ba2150247ec42900da16647aa8eff11ee3f7c47f863111fa0f7c32f8da288a735ec2d3434382c21e8c899814680f7343421480b100f6177c1a3834308a64eb40be84291b4a369e29987509b4b009c00b8411081a458c6d2860b1e0a3bfc39e85a49b4b01c4036882f1b4a19046b18d071a6536965028141205520be0368db91a0e3502229c0b10bbe114c41785991af735ec2cd482f80f602c4229873d0686343421483d90ade177c0378027002e104447b8f051ebe166c2e285dd0ada1404290884f10ce17f2229c429016216a41a18d0d016215bc1a381210bbe10a403785290b4e3dc445188ab101621ac2fd85fd0bba07bc6b9874b0b9215b43d1872f0f6a23a40cd919111d90d0e68683d9016215bc1a38121027a10a40bd81e11b4a169c2d489091ee2151428d88a902c220bc3d1913306864d9447e866908a600ec0a34343868e05ec058856f1b4a3dc4455886b115220bc484870b085216a429485a70a8a078468683d90bbe03a406b807100de13fc47985c70bea177426b8eb70ada3bfc39788ff0cc6114c1a18fd29b4b0d1c0bd80b100f6177c037873d0b3617742a888fb1b0b14442b64d7d8eaa41dc39c4d0d89da34326afc21d250534362ef8435086e10a40588d0d1dd2039406b806d004e005c10c8d5f081a103c29987510d7e03046794d5f8bb64eba686c5df01624ec4214843722c6009c0538d0d002e1034696c4a50ea134362148027002e103427480e501ae34342ed82191dd134360138017081a458c2604d05a67a17f2325c6d10ca910660f0810322ad105e0f080fd024248bc13e82e30ee646143d09143113e106c20b92fc84b710c4825424f836a06b470240b1868e02c40be85df049e17742a88d04849f093c058834702fa166c484424f885203a406b841909fe11fc2ef80b108760d1c0be843d086e048409e807100c61cec455886b27c23f5c686824f20c2390426883c701ea096c2fd85fd03de172470744199fd2177a058c3470162177c0bf854b00de23ec2b585dd0b36163448440b1868e04842ef813d085201b4058864b1a7e078469684cb0832105c2688db511fe23ec0b08db320b21e8c68688f70f0236841ed804911e6347c2518cf09a5b02c40368347027a192c69f80711aca177c21480e901ae018c6968dbd085e3684686824f1b6633c41e3920904b534b60368d3f09da36d2325c5df1fd210a468340b180da177c83d806d068e05ec69f842901ca035c013801704323dec21493ac80f70d1c03d806d0bbe10a403780b11a36) (q (ReplayFast.packedGroup 6 0x183c3195411a836512ca0854ad938e0cf41938034a9570a0c13b8d5aa953054419f54a79b223fec13e8fba834306840e954a58e5e14541968708829717648368035029614f2a51c5dd2059505612282dca00f50546144ab1a00e2ac26bccfa71e2235e2413c06b104d528640188c6a93b1ca4a4e549f825a04bc38454818e265202a4ec32d06d94f269e48fa7050235e2969c5db25a5526e2ea85b8a6d7183435a936aa933269c49e86651361525e09985688fc308843f0458189de1602a4ac5190b754f2613f82891ab516061ed8581209140b681693c8a927005c013806d0826118aa47d48f0aea162c55f5491a92215d42c58a72a9232f7c2bf8a70a91f32e42bf8ab6894312843a8548d97ce2fb42bb8a78a91715a494e8562a35f11948d7909a92e701ec4b94687851e1a1aa44c71b19951a1e23486868d03180c34054878e5a194a1efc3e107bd521643b862aa18343047c654838e3a46743aa54818e3a1c7c618547f86fa0ee21efc3df18f151f61ee866d130951ee2bd8591157551e62bd8cb49ffb1c2c7fe5477a1aa0ef2a3ac72b0e12355e30a8d56a43f1ae41fc921ea8e74fb401a54718e324eb2a37c3f30a814d4e28493530a82165ca36c05f081e51ae019824aa33b46742aa53ad8c061a8c9d65469820a1e2aa33c84f267940ee389903aa48f491c31250e1a33243844634f278d463c9aa32c59726a5518e02f925ca75b19ac9d654618a2618549f0545f87c248c471c545d8a264c1aa2dc6ab0d462fe29d5c8190efd4b3e9d5873aa1031c349674f278e6a4204793545982f61552446c88d0eb1515e300889ca08f411c34154558c061a0aa29c2bd0fe221eaa28c7b110dd192612c8648a59f4b3c3b352cba3e2103a964d2c92595387e377920d08c131ee1ec8fa293130c1470f47238e4605744d985710a062622558cab118f615f454d544f81ba17aa83cd0790e71513642a88ab2675512e2c78c82a89303b427f54478a26423277ecefd0be951160bd85f6a67b219c462933ca887144c3845441a2662092558c5790b1e2ac2a1fc14f04920cf2a1ec7410e8a1c9c2d0533d8e3a178499e543ba83e01640ec5439880618d2a1bc2230cad47de44891f6a86b138c23e54338d864732a18c60b239950be4508736a85b0c14136542b844a501aa14c60b0c69509e3968656a84b1adc9e754238d6e18e2864d0c90e715086a1086ad0d4a2f92a10cc9d0d4e2f4aa0fc1d503b2042c06053058c164c12a0ec5c718e15066a0c86630cca2dcaa0dc5852821506663f866f171d505e38c8715184950562c08c12a8232a942c08ab8a0b3138c2f548f180f623c2804d00920b25042825c5c52095504e52d8aa1154a19948865411997615e4641540f82e60daa6b6c70b1ad950360fb81d4a3a7176435b86310e06474aa05ca790afa2fb254ec5910af6163454e540980e61182a03c2f5053d50161e6847ca807500c35286a717b9500e5fc86ad1965500610b83baa0f71af483d4a078bc215ec50353ff87aa18c29fec5e122054fee2e485c716494fe610784aca143142485053f780aa02f29fac1710ad91f0683a87c0837b083c0de53f38d861ba29f8cb390d562bc2850c59921414fbe17b86e8a7db1cb430b8708a7d713bc2fa53e9a3421ce29f3c3d90a814f968408734a7c719ac5ac53238e164c8a9f0c72b0e114f7e35186a715d94f762e485c7164d4f6e2e385c916414f4e2e8850b00be016c2a053d18d6e1b9a814c6bb20514dc63519371145544b696d912d27614f363558890a797218c415533d8eaa4cf42fa53c18d520f849a153b18d8a1c6c3aa53af87c24ca29d6c239210546fe05581c2a2c746fc8b1538d89ca1b9a9c2c5511bc13bee0898efaa6fb22044155231a46221e29b4c5e10ea9465630087152329265e3538996a37f46fc37751c7a38e1bba9b3c72d06e14d0e3879342a6cb215c3d88194a69b057442b87b1031d4d1e27c86e6a67b13a4987c6c30dcd482638a9208a5fb015c06252f186121bb2704c3d31c114ba69e786550dda383c88952c98d464b2296dc6090d8a1a02967c8751c714b2e96586ab0d522f6a965cbf10d5a32aa964c6a70d4a2f5a957c5010a454a8e3a680ab0f8a070a94ad07d0579210605588b91082126258fc5c50b92171c58f528380ae02fa597cb2f0b9e327a935c01f017d499e35286a31959499608780bea48f420439d523190aa149a827c4dd209d489e26e847ca413197439b51cd8e5619428dac5e1095946be22e805308c9458e27286dca29742a43124b9b8cde198c5cd513f8e56196a867c83d0be9431e2c68591153d27a603d89e893cf01ec4f34ffd8e2e3ff285cc513006942de3798734a16b1cac2b150a18e4e158a845c3d5079a18c2816d02d118d421638186fd0ac541ee1fd89f6a0e721ac2fe506991461cda830c60b20c141969a681c2a0c31c9432850078b0a401a82cc57b0b1a31ea225c5150e110f2e1e5844aa0a3041c3c5504f89ca1baa825c5830a4d411618c82dca07b431c39d503b8ee21ce2819c5e10bed40b6452919ea05707cc078502986361baa813c8911146467a810c06720e54076301901ca03f16042c18c8ea03b1c4c841501b91461cd2490c07b1241277603d89dc9fff1c347ff501984560bf415250098b02160c2b88c88a00f16042b88a9ca00b15ec5585003872e) (ReplayFast.packedGroup 6 0x2f74adb8bd486f74c3c5a3837b17560df45ee866b0cde2f5c5e2860b284a34241ff832f07b22f4c537858b0b8a3cfc451884f0a421404384530f968e0dec5d58bd90cca199c3308bdd178a2f5c1be922b17aa1adc3a087450dfa15bc2ce8fa317a629bc2f084550a060574987948286f70dec87e8bdc86f72d1c332866b17b22f5ca12872d168e56d45ea837b17ba56de335866f17ae2f1468483d907fe2f4c2e2955cab6b2d1c192897712f643f45ee866b17ae182ca2355b38c2a195a967c5030aea4b3aad8c15121f156be38a86c50ea956b638185bb0b7e0f54a1a5365a6ca149aad5c15112bd56a62c8858314e1569e5f3858514f15236a48948cab4b175c26246538c26194a827d04f0da61a5aad1c6c32051568617f83aaab3f0ddc87c559d87262242acdc70b0726173c813559986ee4a9aacbc107099a4482acac05f1c45564e10783931a0955762ba955d2675408e322863f20453b3e1718ece8ed71c7c3b590eeab2333443548cb2a2bb07cc050811922b9563e0f981a8ab1b041c27a51e780ca479aac5c6e106021a4c27282a50066438c23e404b8902012aac4c1ef0a9253f2ac3c4d71ce91e9608a806d040a1e92ac2c0a305fa03c2ac1c4d1078e107aac0c12303be066a950c447090a4a82988c03b2621495e0f79256aaff0f04216851f07c939160c381811c8955f630686989af717446bd4ea983023aa2809cfb7068a404aabdc0ff010555e640f83e6aaef1c743b59198aaeb44bc13255738b8e2242283c1210a0e15527a1cec51e86363aab8c69308f955be1cb903a824f049c0908522aadb0c8c1a4518781fa084c8c38080aad7178447d4ecd8bc2277a765c07100de3b3475786451d9555a61ff8fa2aacf17844ce50a9a152177a9f4c5c50b064fa2ab2cfb10aa23ee2ab1c17d02f63502ab0c07100de1c1437e8370832704040828192a61b4c34041555f8d760c6c374555d9146556e4278f88aab301c4037872d284e1c141ba55578e5a3c32aaac37706d5554e2748460aaa31adc1ff89f6aa9f08141d5554da7260a92776c4cb1dd93f7e1738fdeaa9705ecaa54fe38d5e3f8a969c0bb25a51a063518680a8ab1a8ca2a521f8bae487a515c6a314554d5635e93549c0708147014e7781f239da4fdc6b313f552562ea9494847f1afc11f45898ba2162295ac1291ea915ce0bf8572a2a707a495a4d0180ce454a67dc17d1a0112fe0338cfa897b12fc3a784bca2db19148b6823aaa970784a7e52dd888600fc040489f83023bb421b90af113e004400192dca79b1c349e6483d8bea20f43ac554980ba430c0aa5547809e0232206c05d0819551608c918caa8708dc315554185f64de28e3d1c70dcd39c67388d8d02fa3b0a3b8c7710e75411605990448987027c05284c2a9b711446d094db1b7954fea5c94c6aa7b1bfc380813aaa77042406055398c1e0fdc318549b8baa526aa0dd41b0c7154de0c3817b1a3154d638286fd06dd4ed62ea93b4a9131c4ca4455338c9e1c22a4dd49b0b7e4b5c0ff80f0a83b1714a0e54ef89ba13fa803d4ef200d512e204944a9ffb171c7fe423f8c2208fc31955318da21b6415253b5a76a42b401a41d383ee074aa21c72f288554be7cd8dbd04f23f5aa96c2db05ba0c54152552ba72a3332983c24929993dd60ed81d702923dd282fc325260d397e72f8d3920be33faa94c3f70a1a1502a80c6ad0d4e31427f1c6d10d31112e395844a9eeb028401a4e298b8a171c64f4e23814a540270bce171fc638a41578f7c9c2f385c15482b31c45385e70b82ad1ee9549ea5c8d34a447488c2de952589be17aaa91c5c50bf954862ee87aca92b0694a4a4d358a2234d2a8fc2f505f61a62a8ec60d0d6e4f3c368951ba6ea1a62a8cc2f50539545e1488386aa2b1adca87551380a6023aa88c0d92891543ea5d950d9c6a1ba2a85c1fb02e525f635b897caa0b541476c55098d6e18ca7c9c0451f25541e11282a2aa0b1adc30689eb29c9540e18b82a0aa030f3401a54ff9d46399468581811c9553f60908160a9f70c6c16e54f9860e0eaa8bdc6b725713c762c18a8c9d4734fc69281871d4534fe0bd817d1a7d39f67a78fc31b42400473e917b1e3953de18d82d7077653d617f82a4a9e719fc14a54f186e20db41008172a9df1634a695447a9c6531ca234ff99b1a3fe413e8fb6a9131c74a4454ed860609ba82cd0590b7d53ae18386dca9d338d437654e7840604ea4b1c70b12c54a4e35b9292a9cb183435b88d50d3a0894a6251d5864a4752a71c3251a6953861c89190a3ab47541b554df8b5215aaa6ec6b7048a18e2a6dc42f1b5542b62ea8519034a42b4a6cd4350b7d42b62ea949b0b7611f40d290aca9af068c2dd54d58fde2dcaa69cc090b06304aa5dc6ef29761ba2a66d08d297e5332a68c72d29721c22a67c6b7048a4f3aa66c149067150662c19418a99717846314f118d5a0afa6bccd791a8e3c447b154c986e204d438454c78e5e112aa62c69d0daa0a72a61c6330e0a183c308833d2983052401a54bf864e0ca401a544b87ee512aa5cc32b2971481602c9204a97b15742ab8708a9571444a4d4d79a95635e2a5dc4e109fd52e61968034a96f137c27f54b58dba1bb24a3c07b128d52ce182826ea963160c2c88a9aa0f31c4c83c4d7d8e2635f2744c0691d1152be37a8520a8970544a56541b881a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c44259109084a3f34ac683bf078e178433c847f1bb650d46f056a5840205dc2ad8ddf0872378ab51d6a31b9248b40988dc703d20ebc6ea56a383be3d4c6e356a19bc65a7e13d920d1b955a763a98de0ad3719141e084d9084d02ce05981da94171ae45055699ad32368421b9048ad3310ac2188db4a8235044a58c58d29615a5e524858314a55a5619b90f92d27016c0aa569194ea5a3e3568aaaad1b1aa453755a98a1215b27a0c28905063e6a74ecf411a72061474e55a7830a062c0c68e42a30303f48c054d7ab52569a9adc5d529ad39ee9ad8e7a9d0f5a3474384851bb95a3624484811bb55a2e0c08164ad1300cc117950908255a1e1e09108ad0b07842a58164ad07017c20953b381ea4ecab40c4f5108e20cc236544d89025132b3fc58316e559f6665866b172d59ee0fa81f3027546b68d684f4acf31c94329c6d10ca559de8ab84bf2ceb004420f4f879a8e3e1c7dd82791b21351eb3a828104f6351ab3acf63050e356aa53cee92ba63f8a7b0d3c9294d355613d82811aa9360679282811a613566143827b1a6535168e58e5c80c31c14198832f064e0ca41eb80610069350e6c08d591ec2350c6a256418b8a59026a2cd811ab23d846a25547822a551a54dc51f085a2a6a670c18b19c135666c08285050e09ec6ac4d4384fe350aa8fc6af2a3e1b543745671ace259ce1be8744ace31abc4e58d2b0b4159be3548bc49b4710dc2158da2acdb044c048566b93d6102ab34c2411db1599e2e685cf1935599633f87569cb314249f049ff8b0615ec4ff402d8a0615d42914021805a0084acf82b0849f093c72c4f7587fe3c1245bc591264500b615895990056256c00c824b0562567c99080df01aa22da010ce6d0042027c0168029003200ac0aa85d51ee94d1e35c9346acc70df449456618d6a2632b2fc6c12111220e38087050ca119de01c86772bfe220c3be485d887a21727b0c28105120a1c7b0565d8362381a72bc6411b0d240e4818e56acb7372c3108dd6acb345bc2105657905a57f2b2ac3770561594e28885c0aca31c0419b564f8d7a18c2b26c6a50b9e22429f2d3e51455592e05180a524ed59261ca85c91121591e1f08a2a8ed30b0c3b45271a41a0ef2917c0ff04fa49c491741638242058a430c82310c159169e58424a3d347a4ac156438d8a2b22b20c5c7154d44c68988622ac7f1e0468f563d8ee601fab1dd1e9010958e6411881aac6f12c497a492581f6560c2418924ac6b07b4a7e563382024b72b18c39d1881407e80f8c7cac5f164455a562d89fa1bbab15c6d92a8958a636c86e8aaff0124abf511f820e447ab13c71f073a0e4c9dc56258d6a184c34c56238bae490a324c7210c915886adb8ee90dd1587e7dd8ec7068a405aa4bd49729155876181911504da08b419b561b84724402b0cc36d06e20804a648d4902e54ca6994901aa4bf007492f561780aa0312b0ac327066d584e35f8632ac23044410c556d88864002a9fd53f0069550627395409f570e7438c86651eda22b48cf4f6d84b255b26c0cf6d1b02354a7b6cf6d04fa09e47bf4f6d9eda0a0c7d5560f80ca019c0358d20abaf03fc14495d6a6673fdc1419332a33b1c748ce8758ac1b140c38e91990bc215c48ce553b809a54eab05c39d06460e1a7f1c6131fc5582635e8638ac0f17642a04f058a123c12970c6d125c1581605183012a8937ee0da81ad1bf5403e80786411f59580e6658ac70aee3302789c09b01323c4a790c4d91e4158062a5954a9ecf00fc1e184851ece57fe07a8082abfb078c08287949ff70c041524f799ef23e1c7fd82771f753de67bc828504f63e9a7bccf7904fe3d8a732c3dd0bbd398e38785cd1121395e72b8dd89c9f393c6e64e599bbe39640d78e649caf398c0d78e569c9f393c0d78e5aa2db375c6e68dd909b208741e0842d22d93bde0da81b11ded57ee1ce8e0c8163010c15980b11ced57b619a83bc9fef00f4af64eb18512021a754c27d1d6135fe7fb818d03023b0a68ccd19031a060475d4d199afe3462689cd13031a3aa26bfc1831afd344e6a781831a2557e6139826f06b6441aafbc039015957d60928160a72704940cd4e8ba7260a72742ce8b086e3a12af9c1e10302461aaf8c3d1081d57be170830e9d2f078c74b55ed850601faaf5c1ab2701358614086410eb50e966b08d9505de0d141d255e9878e134421055e780720202a02c4dd280957960558a78abbf006caef438986460e22a9bc1ff03513916101817699fb3914a9b8cfcabc7026c04c8dfca23f0b9c88f8fdeabc32abc653815d183d577e018840eabbb05ec6e955db81360b84aecc2a92241575e17083108f1320843c452bf822a4afaaeac6bf0c61574e11582fd04d9574678a805101b6426aae7c1f503a9542e098950aab9b05dc0ba80d900360232ae5ccbd0b06333aae4d2112b8f0c941bb805b0671571697f84212b8700340099188ab830f34a1a53cba7961b3aadfc4db099e17d2abec6b12af956f635d82d6ab7711d497b55b9825205d2adbc30504e556d61008176a99b03fc99980828edb1db4512544d899213d2870c57b21c14c3e2e689778282149a1bdc97712f62d1c987837b2b6a2f74335866f17ae2f14a128d0904920f641f883ff297e53345e98ae70b9a0ce409e8a6f0b16513429355b586f624a4987437ba61e2d1c1bd87250e56) (q (ReplayFast.packedGroup 6 0x29840b78dc48a93377c10082051b8a15ac6f0854914c15c6e26b8dd8ae33372c1438de2ae2f15240ee80eb04de09b431d83411bb2378c0b284390f5620b4b85570fae1e06046e282011baa080cb4e571589b23762b87cdc903ee37540fc969cae17154421253a1868208b6075822d04d940860ee82f309b240842a88de103fe371c98980991a01408625f9021013600346e784270c764e8a8decde322cf337c07e8dd503ba03ac07280df2e1637948b391bd050e372c6e982231e2a4e6c1ad8351068219346ec87092e1e37840ff93132742375c28c930aa37b459cb858de519be03f46ea81dd01d601948de83412226372c01e95b704da574c03f863b0c9e373c8c291071bb25b7497784d71bb616cc6f051bd99be03f46ea8dd9087a5c3c0438de10ee607fc3d091b91b8d459eb858de519be03f46ea81dd01d6374417282892e260d048de9166ae27337c1448dd505ca03f478a8dcb007a4ccc15382a91b9e08ac835829f1bb218ec34992ef1bb55c2e66f80fd1baa5c2c6e381ff2d3942ee85d9711aba6026c6e7570f81fa077421e855109ae209c44f82f305ca37746f2970d8dc63742b85d70b03ba337c04c8dd90c7a136421e87612e1a0a1c1118dcaae1b049404c81dd01d61e3ab85c0ed01b203ac0728cdf01920bb417982e71b9e37546e8822b0c5208040fe8dc91b8a371c0c093751b9600f414391eb2e130d0413657078202479ab82d09b19bd5be62a2802b004a37642a88de109ce4a1c10296f91f165b6c08e56d385c25be46e856b580425b046ea96d32d6a373ab60c2e505e65b02b69c2e105da5b066e88de5023613848fc4261887a0a043208260ad6f574c6e7403782260bdc137909b0e5a37140258dc92dfa378c00f803700a2014cb2d8dd306aa3754b5b8dd71bc63774220804b1b92041403381131bb2132c1e096d3104a45bc40e96dd07ce373c23f8e871da650d4b5dc5f11bc15ade0298dd70c76012c6e48de306824afc6ef8445030637642a5968521623a9a77dd6c9050e372c6e98359222509ae26483c308d9012eb5d8dd90cea378c010806d0096377cb608ddd2122375c1e08dd3241e4274b2d801d003648546e2854b1df609aca5996b71bc909ae135942925d615ac5ca4efba13a00746f196bb0096377cb608ddd2122483cb2d86752ba63bec138942927095aee6f1920f2d76372ab81c7531bc95af61a291230fb620b42a58ea68ceb3734b618dd11bb2378c13f804b1bbe5b046ee90911bae0f0421c864105c6044484d920f006e372cb2d821d0ce9012e6f192bf241e37746e58dd900965b04b5e56f7860a379407780eb0ea65bdab80c383033d5bfe0f68067068a41548b8917f0faa003c13250558012002c82a56fd83c2078cb7dcdc506c637528ecc2e123b15be608d8ddd2dea376408b8dc90226337c08d8ddd01e6037406c889f0aa21514b7bc5eb1bc15bd62658dd8ade7374cb78c3ad1ba95bbe0c081711b8905e62a2855102f14b660f781eb03ca37146e392d91b91531e181802f026e5bbc38494c70e5609d2b77c02f06061934b598274addb208cb59906b1bb218ec21296eb887a378ab74c3ad1ba55b9e6e991471b955b9633c82a4adc701b408980f0adc306ac0d456df83c60b9443656dd81360bac8b8520185c60ba46e892011b9d5b6e27085eaadb3374c1ac8dcca61747c498556d79ba65b561ac8dc4ada71084884863b0c8237946e680892965041e083842b10925132b68d1c51bbd5b3e1018172ad9b10ac6eb80530852023ab65c6411bc55b1e088934b19be5afc141803d2d9105e60bc8dc4845b088c116833ca70b373c6e58dd105aa0aa41428b4ca67317cc6e447a589ae1e946f046738bb2125a025c3c12d7e132c01096c72d8618846e8810726fa19046e683050ce6107c9c284e51bb6513499c804aa70b0444036921301e237140fc93848ce718841e08825103a012c3398ddaad770a14b62467390562204b5f96c72d8613946e896bb0ce55b260808082ad7718f46f286411b9a0c14038882d0efa45bc01084cb00d6041c97196bb19be044407881dd03ee45c41728dd4a6fb4df421056c79bca1ff4b62cdd12d870ecc6e956c1822213a42b796c108ba0242b60c05321395afe21b84330856337cb5ecddf2132375ab5dc63b013a376c04d8dcf0ffa379418084e50d261b72b5cc3591ba55ade31e8dd72cb610bc884937da6fa19ca3f3c2ed0fcd5ad6ae996b386aa374ab58c0690f2a462441b801308dd4f6604d93d8a467045491984290f2148ce9198103241e3722919c2f12d5e5ab491956af84fe378ab56c64509b245bc3ea8421002608eab55c10705e209f421b8f20a80b1274a0256a983f237823d2c4d10996376c6ee80a50f493f2624e8dd6902f18fc13f82e32d52026c0058dcf1f92097c17f82a70fb60a8440b86790d9d5aa617180692312448410d8221054e43446e74d079a0e374ab53d6a31ba53f7e3fe8de29f9b4e8c6e747fd85ce041c265806b086a1ff47ef828904fe0a1466f8dd31b9a372c90791471b9237540f196a722120efc00683c70f2a1e2c6ed88170be211fc7e68de10cf250d2b53c7fd1fbe0a146e5828919be374c9078dc904fe37348a38dd503c6041c173830f054e132c035882b22de218c8b88fcd013619e46918dce8ffb18f421a82e709961fdc3f987fd22de) (ReplayFast.packedGroup 6 0x10a4a8996eb19bd5be6b4e97151bb23914b798dcd0c8a01a40988dc7013208b40f48793225e0d04700826522aa373c10e96af1b964dd46e856f3ad725bcab72d6e508dd5a9e18c8de509b218ec04c8de3087a5a9c3b0422d85be00bc116826d2df23794116832d2e425c8e28c8318ae4308b416f971d805e09bab7cc22d05be00bc13682f31baa5acc11656f3805e09b2b66c1672162560ab61c4372d9a337aa99cfd11b89480613783198c9a54ca116cdcd05c63744044802905be08b41778dd5004603c41748dcf005e0c64868422d804637349008ddd05c637441778dd505e237942738de1076208b2900c2f11bca02242709200a27b0b7c044913cad530ebc6e44d0783de07ac0f88dc51b8e341c6ea569f811205cab42c3452de557660f6918500ce1964b6e8dcf0ee6208c0ab8009002221b417782e51b9a3744b428cdf2bb24e8ab42c22b006e574a7e6c1ed00ce19640c096592d0a1dcc8c288230f42057c0088dd90996225cb6e863b1f995a1632c88bd010159660f68007000600f40af8dcb0f564e6c41695d98c76225c6ec557b899e0bcc8b8555389b2191421054f384fa55ea989cdd71bb20f04265806b014a10a432c808909c64c4c6f296c31b92554c03681132dc647e48fe82f91b9a373c6ea864503c65964b6e531389c613a404482fb2dc611828c6c2fb2319493e07e818d0101459e17694f29f97026caec44bf897e107a76bc115012122f62278de28ceb0a046f14659820204148b3408981123762116c5f11b910596215927e811305946ee80891b8a07d46e482032d7502260b28ddd099602246e6806903ba19646ef86751b92041445e85511bc208140ff8dd51b8e4c4c1778345013245c4680916f0302337c1168ea7885211646f1924f1bad22f60b28ddd0cea372445e8dd5040a5aea45ec1651bba19d46e484cb020a02246e682ef2d965bfa33ac1651bba132c0448dcd0cea07cc0fc81f719be371c6f08dd50202154445e465982ca377426580891b9a152c32c8dc90cea07cc0fb8cdf1b8e375408088bc8cb305942f98ddc82cb02246e6816519be378cb7c8dd12d3e059466f804b1b923f2c6ef8ea70f563b5c6e28dd9030602246e696850cb25aa276bd6f91ba2059466f8ed71bc602246e68201241a37546e582ef043a5c3c12f4fcbadf237440b28cdf08b659b276bc7db1d4f20b47e58de302ca337c0448dcd0852116c22b8ddf1bb2375c3208ea70a8e152c76b8de0adf3378c0b28cdf009637240448dcd03ba09fc17181031f9610a422d84571bbe37646eb864107825714b7c84d70fb6378441682030846152c6e2570f8c8237627e5c165045a337a76bc2031b8908b606c809082cb378c0448dcd05023b5c07e8dc903ea07cc0fb8dc51b8e37541a2970f02ca3f2c85780050ef208b2b87ced701fe3744b8786e31bc93b5e76b80891b9a0a040ee8dd90c8210f4ae282ef1baa5c7432c971fa26e021ab8ec1f7040237240c08dc49daf02246e6828101963b5cb8bd71b1bc13b5e0448dcd03ba080c10281f91b8a3b5c6ea56f981a202246e6864109ae098c6f08203040a3714b54c3451ba94e866ed869305493b5e76b8dc8a6fb1d3c37751bd820603fc8b3cdc90096337a32cc1dd040207f41028dc5262619646f0502185ce0c42116c085087a37620b2c1f503e637148a28dc681130224b5c822c811346f40b28de522ce03646f18dd90c7a4df41168341009637240b28de51b8a022401b8dd102064084956d6b31ba9022606c8088a37b05946f28dc519be5c3c8de92ac82cb37148b380d901d65aa4137826d02ca18ec1a08dd926fa337c0c08dc91ba607cc0fc81f71b8e4c4c6f08dd52742495a9becde31b8a012c84d80911b92014402984290306375cb2d8ddf257e0f046ee84cb26f95aa606c801d2136337cb8b8dc92df25aa2b8bd1bd1b895be61118dcb007a08ac6e7809b22ce07746e481f303ee371c6ea838305d65be43718de31bba113c08084cd23cd5be66e78dcb1ba20b541548b42a7431e8c3d59175105a4e8410d82230456372c6e7829305520ecc6e853a184de18ec6ec8de309ae10f4b8552ada2ce05946e481f71baa07cc6e3916704564ab46e751bd99be459c07e8181274237940b282231b9600f403f87730f4246f40ee81fd2df24c4c0b053a199be060407e81dd2e2a4e84b8b8001000600f46808dcb05ce0bb46e893751b9d5c5e0c09167274203f40ee971700fe00249cf5717ae1e01948b381dd01fa4e848f591491b8e0bcc0fe8dd4a2cf459c6e280d901d65c5c66f909b003a5ae41365717a2ce37140758dd32e320d6478a516781d65c741a0971719be459c0c0807d1b925c640f981f927224c4c6f0863b1bb2495c2a884d70f5620b4212571d81b203ac136801d0446426cb8c8cdeae2f5c5c06c826902ae378c01b8dd1050a49446e5571781b203ac044826ea2cf378c66f80eb050e0a246e58dd31ba23c541ac83551b8a459c2a4c3b31b910596075826f1bc6376413683410c76077406c85492e2e337c21e971d1bc2135cb5c8dc50aa25c2c8588164ae3b080c10281f91b8a459c6e457179bc6426c71b80512852596c53145499bb203ac1378de31bbe10e413683410c7603642a497171bc2080c0fc8dc51b92459c2a5968521361eac029882d1d4e375ab8bcdd901d609b426b85472e2e))) (q (ReplayFast.packedGroup 6 0xd147e08dd489f708ec6ec87d31b9a01a46e281e7023e0bd417c8dcf1baa0e0c1a284fb117508ee6ec87d31b9a19140348dc5047646f446696851ba108ee6ec84d90fa6373432280691b8a079c04c8067045a1e4c3ca912f105a3f449448dd12d5e19f411d8cdf00260014213815d22914a260348dc50fa63734b428fd0a40f0d14b784fd19bb213640348dc503ce08b404c80670f2a20b43c9912f0fa63734322811f1a02455413296af002608746e884211b9610a403e909519bd23366ec80691b8a047c0118029011203cc32c80f11bba137c26e8de11fa2376a3e9c02f240e1f4c8de88cd1ba11f4e0cb9207251200bc95b82fd0606373c6ea87d324894ade903971ca5133764034802f09b237941828275065a498628c813aa4a75acc136524580d2371404c81e7045a019c3c988152479481e0348197240e0c1432680310036008c014802f0a3253441365207aa7a220c32887030275421e1d68dd09f830be417f8dd11b9e46f413e93d89f2f01a46e2802300520224944811b1baa47e41a28dcc9abf012c99c4cd5830237221c0c3811bad205e40b8082912f09f4a798817800a09723fcc7a71c011f4e1a082708f77337c1c0d2e31bc50d9e3dd8815256d01a66ec836700d237941828dcd07020c046e78221045a006c06d82fb1ba2191cb65825e8c8f09f4b82438186ce01a46f281311b8e0c1c6ea83011b9e0e0c1c0811f09f7191c3e9406986ce13ec6e882f505ee373c6e687f90fa601a431d916b2d4219d466f40698ff21f4c1b384fb1ba20bdc6e680690262371c17c8dd505ea373c1c1822107020264116971523823764322823b2d42337c03c8a928ff304c46e3836709f6374417c8dd505ea373c1c18381023e191e3da819e89f7376427d8dcd237a191c66f87e11ba604c46e38133026a08b401783592d4e09c23f0c2891bc5191e1b380db252d13eeb5791bd09f6378426d86468cfb46f43228d5f1b963f7c9198ddc8c8f0e0403481311b8e0264116917122de1e4c89780891bb2191411d915500260d04213854502ed13eeb8a8069237a0e040988dc7013208b43c987fb09f637543238cdf00963dc46e44647870201a40988dc7013208b48b880891bb21914b56915508760d049298dde89f746f440b8de287030d9c07780db0262371c09a822d004600a406381eb03be07a46f08dc91baa4a1c0258f910606379466f8dd11b9a09f46ec8f212d5610a42188ddd1bae52dc24e92f686cf37641b38de50c8e00a40118089070203c407987e11baa5bcc6e681311b8e0264116864509b213ec6e481df0cf913ee079804b26965afc7908cde86cf191c014802301120e0407887e11baa5bcc6e68135026613ec3fc8ddb06ce481c38486910756373c1a091230fa620ccb7a436781121f841b38dd48ff31a3c1b3870889f7191c014802301120e0407880f30fc23754b798dcd026a04c4116803129d618ec6ec8de30ff2376cb75847d08fe13ecaa78ddd0682132c21a84f5248a098a3fcc6470052008c044838101e203cc3f08dd52de637340988dc7045a13443fc8de1112e077c6e4804b26965afc3ad8cde912f02648aa95c506825a923fcc09903d619f693091548c8f00a41c096f30c8737342a6d71b1bc50d9e1b383aa87031f846ea96f31b9a0e04b578385add237421c0cdd92d363774b798dcd1f2e1fe46e78221098e01a40988dc7013208b408f8cd5112e379427384e51bc2376c0f596c3078e034c8b8879523121ee48b788370c86191c7e0819b2b0611bc2358381070a153433e9086912f088426381311b8e08b400d823b0c8a1f6c9ec882d03d6225c6f083c709c6376ab4dcf970ff2373c26380dd0fc23754b798dcd0262371c11680292472137c6ec8de51bc219140f593d89f2f04c409a86591bba137c26e85c08ff31f846ea87f91ba60d5cb514897898e037421088972d351fe60988dc7013208b426396f31b9a01a43ca88370ff200bc7cb82a4ad37337c214808c9f2f37942638099045a01a43c988630cf2376432286ce8ff3131c01784e51bb2376c1e396e48fc35bcc6e680690262371c04c822d023e00bc0f48f972d3a1fe43dc87e1098e139c27287951bb237846ed88371f820f1c1c1969b08dd1f863fc87b91f2e5a740988dc703d25bcc6e68099026a04cc1168029005e02243f0863b1bb2378cb8d97011b9e0a94b8b86790d2637846ed84d72d615c060f4811f2e015c6e044827f05023744b718cdeae2f0a9434887090e5617aa3f0c0290046022407887f90f723e5cb4e81311b8e07a4b798dcd026a04cc08f802f240e5c5c6ed87e1054a5c046e757179f2e3764b4e81311b8e026411681e92de637340348133026a00a4011808901e2481c3ca8837078e1b74b7cc67908dd5bd633c846f078e3762b75c47d0ba616ea3f0c0690cf21a4c3f08dcea40f5c5c0448dd90996377490384d11bb5481e27d8d710e1215842f547f99f2e5a740988dc703d25bcc6e68069013208b406996f51f2e04c46e381e9013208b4b798dcd00d25a7406980290046022426380f12e3637843fc8ddd23be04546e8920719bd5a760118029011203cc32c80f109c237727cbc023005202246f28f9701e619640788ddd09be5a72b4dc679054a373a7cbcde50262371c0f496f31b9a01a404c822d2e2a45c48b796f90a8a3764b4d8f971bae) (q (ReplayFast.packedGroup 6 0xde11d8dc700d23714116811f004600a404483651bc2056c09b821d1bca3f0427380f1006e37749a59217022a37246e88cdf0302106201bc03704c6372201bcdd9006e3734b5f8029004608746f283651bc255046e882650096337cb658ece84cb08746f280371b9a0d946f080230052098c6e4804b2a82337c13e8dd084c704dc10e8de51f820d946f0838502b600dc6e68dd900d23714033822d023e006c0f0889f22ae45c466f818322de3a9a10ec3651bc204dc1c2815b0476371c6ec80691b8a006c011821d1ba2485c6ee82631b92227c85e8cde84c704dc1b28de1043a37440ad80691b8a00dc6e68385045a376432296ff1fa108766ec80371b9a19141b28de1026e0e140ad80691b8a08b401180292d5e0d9c0f08dc900964bac66f96ab1bb904de0ad80371b9a0d946f0823b1b8e01a46e2822d023e16d46ed809d026e08746f283071baa07b48f9421d826e08ec6e383651bc216d46ed815b006e37346ec80691b8a08b432296ff271e375433f82ff1b9d04de077815b06ca37840348dc5023e031c32c91bd1bba37447cb82fb05ea059c6f28dcf0f4620cc09b415b806e37341b28de11bb2056c32c91bd070a37746e880ef1f2e0bec17a8de51b9e191470093bd026d056e6ec80691b8a151401b8dcd06ca3784011802902b607840f68dc91baa012c9038cdf1bca08749758ddd2d560ec46e8421d81de3e2a0add055006e37346e9815b1baa3764b65821d2d5e421a10ec0371b9a01a46e28067045a00bc9ec91891b9e08748688dcb26ea0a9c8908dd082b737640348dc5006e37341b28de1068a056c1318de51f82139cb65822d006e3734014854d22a9098e0ad80371b9a0d946f0823b1b8e37640348dc500ce08b4011864520aa45c48aa916f0faa5abc1328dd10026087490b84211b96377421b920d19bd056e1b28de10476371c3e9815b1ba2036c01b8dcd00d23714033822d003645c43ea82631bca0c046e786472245098e6ec822d0c8a5abc131415b806e37346ec80691b8a019c11682fb05ea37946e78645013644a4700403786ca37840348dc500ce08b401b82fd06060bdc1828dcf1baa37446f2809b03da46f43ca8837026f08ec6e38dd90b6a22fc6ed403786ca378411d8dc7027204dc0348dc5045a047c0178089070a056c01b8de506323f042738275068245fc0f68dd5298e17aa01bc15b119a37640348dc5023e00bc01b8cdf086e5c7431d8425105242bc13683411bde4ab20adc8cd06ca378411d8dc71bb201a46e2822d005e1e3c0ad92011bca00dc66f85b51bb61fe47e352018476371c09c8137005e48023c7c8cd06ca37841c2823b1b8e04e409b80691b8a08b408f802f0f1e337c0258dc903c200dc6f283191f8209d41a08d00806f3764034802f04da378c01b87fd1ba11e3e0348dc506ca37841c2822d023e00bc82a878f03da37540179252a40f139c7c5505586ca378411d87d31b8d23361b28de1070a08ec6e380691b8a08b408f8023005200bc0448ddd25d6137c6e480f103c2045466f81810b6a376c04e878e8fa7027433ec5b51bb50e160118029011203cc32c80f109be37721b2c02f070a373433e83032e120e146e6867d060601a46e281ef1bb2154411d8dc7027204dc116811f005e495c3d5882d0fa645fc04d809d001a373c6ed84270c76406413a869506ca1c223e9c02f119919f61c28dcd005e375433e87d3237a374417b88cd919a1fe631d826e8fa737546ec811f00d2371433e925722b20e146e681ef0aa2019c116917f2dba373c17e8fc12e0519f61c28dcd068201a42ee823b1b8e04e4017827104da3a0cb7b438580d2371433e8345070a375233ec67d1ba237643e98de50c8a1fe40348dc503de1544116811f119a41548bf43858cfa0e123fccdd900d2371408f82f505f2373c6ea83450ff2495a3e9c67d1ba201a46e281ef1bb21544116811f05f65a747e0917f0fa60d146e48fd1876237527e0c02f013602749d08dce8fa719f46e882fb2d3a01a46e281ef1bb21544116811f22ae45fc90395dc8cfb01a46e281ef1bb21544033822d023e006c8de867d19be012c6e487d31bca3f048ab8795030620b4753cddf1d4e023a7e0c02f013602746e78ddb11771a4c7fd47d3a37a01a46e281ef1bb2154411687a58c8a5abc1b3467da37a01a46e281ef1bb21544116827d09f75b2c1b3d2ff2b86109a11dc367047637943e98dcd00d237140f380991bb208b408f80230052022417d969d09f603c4b7181170236337c6e48ddd0302132c6e992071a0113ee11d8de500d237140f380991bb2019c11684c709ca139c27087951bb637846ee882d078e1544b61841e86cf01a46e287d31b9a13ec1a28dd506820d9c04483aa89f737441b387d31b9a37640348dc5004600a404484fb1baa19f426384cb0f4a03c49a58cdf1132372233ecdd1237a08ec6f280691b8a079c04c8dd9045a047c044917f0a8a15446f084e70bd513ee1b391bd047637943e98dcd00d237140f380991bb2019c116802f09f6470492288331b9e0a9433c86931bb60f1c23744fb9bb201a46e280230052022426384cb01e2377408a934b19be3b6c6e44367847637943e98dcd00d237140f3811f060e0c046ea8dcf07060d9c0cf423b8fa637340348dc503ce02646ec822d0c8a136411d84fb1ba246f433e8fd119be) (ReplayFast.packedGroup 6 0xa248de87fd1bca139436d8ddb23da20ac3fd95d70626373c1538d22820f37440838de284c70d546e44261886e5b220bcd6ef1b91041e0258cdf006e022401081070c760a141318dcd0f524e6c1308dcb007a376431e843d1bca020c27284e70ee6376c6f088232b06374c2a896d502f1098eb8781078096337c08380711b9a0a044ae8dd3020e0eb40258cdf00e23734140806f04c6371401b80891baa55640f693a72dde15246e941078042012c66f80370112041c14082871b9a372c6e991f92226088c1ad84c706a2098c9858dd71bb24b7c3c78548820f041c132865504ca041c010804b19be02248fc84c71bb2220c20c8ddd09ba137cb5a8ddb1bc2193c8898dcb04c60d72327c04b19be027421e87d304c61d8220cc04b19be10f401080370cb20d746e5911304461cb49858dd7113200fc416877d2d910996010804b19be09946e687a92736372c130835d1bb10d9e883826e86bb012c66f843d007a131c01b808925de020c6ed877309c6208c6f084252e165b5c0bc4265820e37940258cdf05e209946ec84d905ab10f43ad426180960992083c0210096337c044813705f637740788659089e131c27284e71bb2376c6f091ed013a20ac8b7882d225e1df4130828525de00f46e5939b020e3732142c04b19be0a041438dcd2736372a130c089004204dc6ee804b19be13946ed8dd923da20b43be882b225e45bc04e84e71bc2131c2278659020e373432782611df602046e28dd307663352130c04b19be00dc001803f007a375c6e5911304464c2c1a083612a65041e0258cdf006e02241408fd504c2021c6ea83412dde0ec46e4404b8096041c76b8dd0820f012c20c863b1bb20b546f28de3004201b401b8089020e3774270909101e2375c1828301060e10bc1e08dcd1b9e375495f827f22d6377c3ed96bd105a371493d8422820f012c16a8de5004201b40448367060a205c078404b883218ec6ec82d51bca378c010806d006e036c08981151ba2377426584351abe3734327804b050a372c6e980511e2a088c1a8803506324c2c1df83d31bae10846ed916f020d012e08a8ddd009622fc6e2404b88320b546f28d5f1b9a193408a8ddd0226374407980dd0c7637646f1804b1b9202242f88de11c020b841728dcf1baa574c1ae8d350bd538060f08435099601ac8c5882310da00342104d5f9bb2378c08a8ddd086a132c0898dd101e6037406d84190c7600840258dc92e360b8c6af44199bb2378c010804b1b9238046e686410832036c06e80f302260454b8d8dd11bba0b8c26584351abf22fc75995c48833380416a8de50042012c6e4806d01120d9c20c8dd086cf373416a8de51bc60084036808904fe357c07884e106ce37726afcde304fe376432082d51bca012c6e48301060e373c6ea8d5f22d53b5e16a8de50042012c6e4806d0112106609b82fb1bba10640784ea780a6426a700c2d51bca012c6e483052b6e4e8ca5993912dfa373c00e8dcb2136026c6ec806b1bc603cc08981151ba2377417082a9050a132c8904d5f8faa1fdc7b842d59bc60b541b4c63d1bb10b566f18d5f1bba424495f8ddf05aa37341b48dcb04f645b21b4cd5f1bba376426c8de32122375c21783c1084220ac8978e0105aa373408a806d011248cc6e883691b9e5a848b5436989ee47f216ac369037638046ec84d91bc6357c6ee90911bae10bc1e08421105a045403580210096372404493a31b9e0bb416a96fd0f2a46f47538dd085ab4e8c6e78de31dd23b946e882d51b960a141548b4e86d3376426c8de31abe37748488dd7085e0f04210916f00d61b0c010804b1b9201b401b80890caa3b5c0288223006a185432883690e5a371488995d3222a07846e88dcf1baa46f4b6e4ed78d8619547008d5f1bba424408a806d011250a476b84f72b093b5e6f18d5f1bba4244b2d8e01022a008404493851d4f13dc8fc4e019abe3b5c6ee4d5f9bb2378c3fe8dd12cda357c6ef8dd91bc61ff46e884350cb2012c6e484591bae22642f8916f1bc22124989944d1bb5233601b969e917f012c6e480370be217ccb688de09133132c215924c902f012c6e4841989ce5aea1b3cdd91b9a0b8c32c84c71fbe379427284e71bb63784b6183672d9657121b3c037011207940f78dc91b8a012c1b38cdf2b0620ac416912f0efa106440b481583ca37223fccde509ce37840358659098e088c1158dcb1b9e0b847e592d90fa707bc0f896fa8f53022433e91f88f1f0604b6b467d9dd2045c6e4811b1bba0d566e9834106b20d546e28fcd1ba9191e01e80f3249e020c6e48283022e374220cc34102e10e16306863686cf00dc044927a86cb115427f426599be098e07e8dc9237a5b1211dc6b505b908b621e9108843b0224038877b0ff6008407891f9060a37446f291bd051240820adc1e5271104de08d918c80d3372466f813700d25c3209bc0210112056c17d91de80d301a40448071026e37320adcdc919be37440ad8dcd043a375411d83411b92337c03480cf098e02242f5822d0a8a1cbc2888dc72d16441c3d48815247a373c15286911a6a0d446e9423b99be01a40c097131bc508766e48cdf02b608746e6422d8b6a376c2688dd8843b022403496b30755056e0348089026f226476d834107563752034c305060e373476d8dd4806f376411d8dc7006e135c268867d1bc1)))) (q (q (ReplayFast.packedGroup 6 0x12c66f800b050609f41318dcb04463732005c10701e6012c66f8065043a37146ea81ed001645c43ea915910da1f1c3b9815f1b9a0d149d3889706ba01dc186415f8012012c66f815f007a372c0bcc223020e036c136415f801208746e28dd503da012c66f8065020e03cc005886d0ee6036c01b808922925bbc6e4934b1e2a0e046e5400b8012375410e8dc5020e036c06b803701360274000800b1b9e376c0af8dcb044a56546eb826302f21dcc8a1825d1e2a373212ec34504b9098e08380db0096337c13e826d1b9905e608380f30096337c01b808905aa01fc9a5817882bf002410e8dc51baa012c66f828302be37341a2893e82bf5c44004c21d1b8a37540f6810701e6035c0258cdf006e0d041328dcd06b6026c04e80091b9e376c11582891bae56546e582631bba4d2c08d8dc91ba206040af4263806e026c6e7822b013a376c08380d72b2a372c04c8dc7001200041a0821d1b8a098c6e883810ee61e846ec92570b6a37821c0c04b19be0a0c186c10701e622f4041415f82be44dc7fb428986b600240008341043a37140f6810701e6012c66f82891ba2046c08b8ddd1b92110c0c0939f01010a261ad809b1b9e041c079804b19be0e043bd87fb1bc60a2418682a71e690e0602587ba86b70d0410e8dc503da041c079804b19be019443691710ee61f1c8ac835d04c60d6c1c08dd086bb08746e281ed020e012c66f803701124d2c6e491b91b8e5b848c0435b843a37140f6804b19be041c07980d701aa00dc1318dd11ba60d441ad83531b9600f414188bd23cd0d4e111930a84c7041c0258cdf022e098a132c21d1b8a37540f6810701e6012c66f826505fb19d49d34265868208746e28dd503da041c079804b19be06046e4934b022e374413e8dd9086e0994000800b226a53ca10ec21d06a6373210ecdd905fa208c083821d0236377446685450096337c21b84cb2d96109217ec107043a23340258cdf05fa373433e872b06ba377c2ab910723520bf4b6c435d919a041c0258cdf043a0bf46e6867d0e561dcc08b8dc90236377407980d701aa00dc226818d0c8e4b746e58dd72226088c1b0930a85fb1dcc0258cdf0cea041c10e81171b92046c6ee88cd0a8a03cc0258cdf05fa377c2ad8dd91bc2132c0f2835d05de374c89e8dd485fb11340c68086843b37646e883531b9a0b8c0258cdf04fa23342a2821d0ee6208c8a182fd2d96097c009842285fb08743b98dd106a6373417188cd0a8a012c66f843b1bbe5b2c2ad82fd1bc1087601b808902e2012c66f8dd106a6373413e88cd0a8a041c07980d701aa00dc1a0872f073e37842af855b1bbe10ec32380831b9600fc10e90a72616375a1cfc2e30096337c13e810709ae0d740f28dc926965afc1308897000e4acc3ed435d820e03cc27d4353806e0224b5c817085fb135c411810701e6012c66f8065084a109c21b800d269620544364107820e376216ac03f08865b22142c1e11b91087601b808902e20d4c6e94107806e022408380cf0509041e0258cdf020e46f410e8dcd05c609f4b6582d51bc50a5e26f8f8a850b0a5c93d829700de0bf426884d71bb60a146f042fd820e08746e682e30096337c13e91bd09f50a161428ddd09be012c66f808922be0bf421484311f9213fa17ec107043a3734171804b19be09f48de8f211bca378c18086411b9e45ac3ed9143105a1dcc211800729e50a5e1428ddd020e08746e682e30096337c13e91bd1b8a0a5c31d82fd1bca378c16a916909ae376c6f0835d00d10da68b98efe86bb16d42d581d921250bf6083821d1b9a37141428ddd05c646f404484d90f4a15142a895251bc10a5e6e28107043a3734171804b19be09f48de8065052e379432284d90f4a06ec8c4915510da00140ae963c852f37141428ddd020e08746e682e30096337c13e91bd061202246f184e10c8210f40dd8ecf22d245846ed8de100d20a5c6e7916b22861dcc04392e3269e375c22a88a6852f5814349802713c63deca1a4285820e08746e682e30096337c13e91bd086e132cb65875a84cb0194436917123ce496c3b987d5000a021c0ae825c843b0994182810725e20994083804b19be08743f082df060a379417e8dcf0606375414291bd06ba462c04d91bd0096337c03287df103221b40f881e9073e37846e382970b6a004c4618dda86bb0c14b8a8de4850b012c66f91bd0852026c03280370cf219fc6ed94051bae00fc04187730ef61fec7b88dd31b9248546e281ed2e2a21b210ec26505fa373c1828de5020e46f40258cdf1bc60a2410e8dcb0fea476433c867f0fee376c8c2940525c6375a10ec10704ca0c146f28de30096337c14482fd1b9e0b7c03891bd006e088c10e95951bae1124971835d0ef60a143fd830d05222d921aecfe306d22de2142c04b19be0a24a028dd708922dea10ec223020e012c66f828904ca0bf46e783051bca03bc0708071006e376c33f821d25c6375c02f803507a2376434f843d16f50996038808904ca37748af8ddb1bb209946ee807101120a146f084df004203c2142c2651bba01c46f181070096337c044802101e213846f2863d05ce341c8b4426580e2041c0258cdf0112378c0108289089e03c41328dd90ffa37943fc84e709ca09d46f08ddb06821f4cb6b85512d9a560c001882d0efa0982132cde31bb218ec0258cdf020e) (q (ReplayFast.packedGroup 6 0x7940f187709b7717a49ad42bf872a02ac2e7907d057d36ae35696489b3b0fec7d14565a5aa15926c0c60b27c135ae2b4812929150d3612c815d06990d9e1b7837106060d9a6b3cf311d5a06046ad4d639f420e0c7d6474386fa0cdc38087429abf0c94a2343858d620e126acc39d17852276191889c9aab14449a84d51899613d23c4c04507ca1e240574d37a4562a22066c0cd0e0656ea69ac591267533962bd8a24869f15c40af41d7a1aa0eea08ec307040a0eac27392bd040a17540eb81db025634dc67280a109ce0c1ca3b84950ea20d3c36e811d1a6935362e393ea9a6f17540ed8205060e34dc87e83aa9a6f01b401385d5060e0e5c27385dd0ea2125436f86b70d721b746fc846100f601bc4f488f1207615bc2bf836913bd04766ab804f0dbe1b8408e489f8996227a672cce5250d34ce0c492549a63156c7224d278e0a0cb419589bf1f45348e1fd96089a0f0e541c98bc28b6f1c3c2db44538c86114c4844d01835207fc2dc4cff9b3e120c6ce4cd5925e3b42505ca0b19aa2e0a66fc01d005e055266ad39714160f6c5bb4a2b829e05246ab4a0b9c0a4e5a4fec10b018513162e984c4850f0a1c31080851e560fa24f7c123262127b617782792e0d278e269846a92bb09842658d26927f016c02b81d8901f04bc85c46838d06203c1c348fd864a417ca3943dd8d4a0f7432f849b13da28aa466c6bb1a5522fe99895d4917b384c2428f50914f015493248978216210602a80be906f1a9433483dd0c0627bc73248178a32145c8464815a97e1c223fec6b327891fe6019829d05460c044fe47f78b064c5a3fac7f50fee34dc13c8f2e8fef0a0c13b8d328feb3ca4698827d1e491f8602280f7035e4cfc0cd47db8d76282a3eac02f0036092a047c051011d1f4e1c98d6c8f7b4cc431a47bb8bae43723d4c7a91fb63e7c13c8dc28f5335546b582871edd1e963d287a91b021eec2f88d4c8f773dac1408d508f533564143827b1ace17c46b147a58f4a3cb47ce85f11f311e963d287a904f23ce42f88fd88f5335042f88dc08f4b3c247e9478f8d5e4b847698fe28f0b1aec98c47778daa49f23b0d4bf06791d6e72a86348bbf0f842ef4407880e23f236dc60b28711a7eae395988cfb0c9419b9361048605b401a46758e76063c3d788aa8cb31854328464f8b9a050499b46438b22190a323c5832c5d0aa605284e326ed00260048e2b1c320aa471246438afa161465d454d83e658422a4c4f3157215c456044fb9ce213ec723818b1a3513ee0c2817f19fd13ce2c19004898f2a9c2c18aae884f03ac137442386360eda20dcdbb1b7e1d4c6cb4419ad32110c6d5439f8d5e2354af8869687030ba49ec435d9afe3a721adc50b0e26257c2a0856f07b24f921aac3290292121a186c3950d5a210217ec3950d5a02ac2e7929485ab0ffc29f87031f450a2635f8636850b1b0cabe41458f360512132c6c32abd098e1ce832302ba15fc9d2425f85220c8c1ce8391070d0976a70839d032e431481d422b8aea057a10ec33d07b2550a0f8c2911fe1074e2d3853c82f3176429e84552c0d057e28183e10b961482083c3f90b4d034600d8149283d033623a929a8167090c0a9833c81131c1437e836c80ef0cdc19f812d00aa074405f85d702a901a626681f110d9012e183937a806f043402b80c1211245da003c4cd01f6120c0cd87bd0f7220dc3c2846b000e02ba004c0091fca0abc7bf400985660ab47bb400583fa074a001d59f2225000600183410012373410e8dc50002041cb6996b6800700246e6821d1b8a012c66f80031b920604000810701e600dc0028dd105c20b946e78dd51bb2378c115843d1d6201a43b9920b1b8d0016000821d1b8a041c00296d31b9d001603b8dd500123734002821d1b8a012c66f80031b92060408380f3006e08ac0348dc723d600f46e582c121a101de083811b1bba00246e68005043a37140258cdf000637240c0800101a20334079965900fe1dccaec84f280d34e0486885d5016500266e9800105de37541719086800b041c06e80db01aa190c0018dc90002041c06a804b19be02240028dd505ca5b046e88ddd06aa01da001c001020e045c6e882e51baa0b846e782e71bca0b8c6e680d1043a37140258cdf1bb2000c3b996ed0a8a15449038de08007041c08b8dd11bb200041728dd505c63734b6396e6800300046ec821d1b8a041c02584cb09b2135c6ee934b1bca01a46f04001801200046e68003000b5acc0258cdf222a5c62001c009043a37140258cdf000a08746e28003050a041c001821d1b8a079c6e38009006e085c9c04003801200046e6815f043a371408380f30096337c0329149000600f46808dcb068205e20afc09b013a02646e78ddb1b8e08ac86890190d6a002e2d88750800300240258cdf043a371400080059ba60604b5440018016041c079815f1ba21ddc005810701e6012c66f807f04ba0004002425d820e08746e281e11b924d2c079804b19be021cb5f8dd8800b057c6e8800b043a371408380f30096337c032886d22e2452474487730faa0014043825f083637620afd6e90011002e08380dd01b603542a64009843a371408380f30096337c6ea81ed0016374408b8dc90302002417e8dcc801308746e2804b19be041c0058dd1022e372400491131b9642ec03bc04b19be444cb8c400b8012) (ReplayFast.packedGroup 6 0xa0c6b2465f87220e4c5794435886a197c667866d1925197e3338661191d10d65be8b9f0cbe2e8a12dc4351b72096c82b48838e0a1c0438386571312220a778c05f25893b861c8839315c93a2e34b869d06023a2a717c2ff0f4d36be07783aa886b38bc21a8dae95eb2e9c1ca8af48df71af420285d70df53b4e2ec854288e31bf437f859d08e13a7e2e681410059383e30882230c6537c624188949133028481541398272023a25fc489008a10ac1e088992c720f9a006d677001a12fa66ac0a10631264666387ef197d24be26c84248c871cbc2b491730e0e0fa22a4c8bd1eb1145e386870f197d1286836854087d3510ca9f43d38c8615221b0c49f09410d4628f804907d10c6638482c98a32145c01a4139827257441b08e9f00a2426c06d939101aa088c036833902523bc4a2e80348273574487e95d113220d44028909b01b64e4408a80d5241a088c03691070592014484d811500da4834ae880d501b64e444c883510632088c22e90f5027233521a9c3d320bd0c66ae8899106a2014484d80db2722045406a82c9044601b41a9831908ba41b44978cd5806a51742d1492f8592014484d811501b64e441a9845d01aa088c03695d113220d4418c906d066a24bca5285a2925f1c0c7f64651925e33543288df093235744028909b01b64e4408a80d50592088c036835308ba0c9418c906d0672203c2d1465189123b82326c643098d0d4e028909b022a483437642c980a201b48488021241a574484d80db27221cb419283530c9a574419283390042014484d80db27223d5cae8872d00da0c94906835323061164848914722423b4cb918e0f0ca248444d682c913213b4e01080512136036c9c88f572ba21cb40368223241a460c22c8f391da61942890c06d00a2008484d80db272257441118325241a4244883d06d21eb0c64376464da93e19343764ed39da60a927aed49f2b3d194639688831c1e19441b7835324221c0c19a89530a7a0b6436089ac9eaf088c74f90f9067209b47728305110534f669e88249e730f34028806d0446388c05294b3060a193478a851929a13bc609491a302e53a7e1ac95d09d373d747ab86451e713a4e25b92f49cdf39bc0ef81e71d3539be7378e929d2f0614b8f81609d1f3a3c0f381e103da3bc2747ce8f03be07a474f4e8f9d2e3a3a878c70b234d435e27295708acf159c89f4f1f81463c7a862c09923dd42f60fe92cca17742ec56f865d15b542ee330866b167942e60298412a06b1bfc37e85bb0e9e1a62811d03520463eea597cb2f0b9a172c5935081a2160ebc8404dad8b9a36b285bc395177141462679050a15b0804843c1f50771415601d80fd030e01fa218c43120a94206907833ea0fb026c1709170a0c3151454e857d1549415693f803f2c75414e7bb91ff2b05091e35f8247047e26fa417c5cb07c248c42ef44c1953a2b042c78c888977130441784baa09f413c65686ad17e5413e35586a917b9410ea2d8bf30d4e3342820c6ab0d520dea81ecaf90d522bf2813c7150cca1cda810cb190cca2b4267ac27d1415060e0c18cf4848f091c3185005851e3f8a123d331048e18e27fbc0f5278d3fb609d8d569fcb17245824fdfa0ea4dfa7edce692ac63a927ead09b08c50bae17782eb1f413f4e28885650f5909d68358275060a55f27e8c45522e53f362fe90e720953f2e2ad92d50f591e9e38087072a990e1e1c483871c321e9c8b54fc99a0216fa7e3c39d23313f061ce90ee9b9f1aa46e74dc98232372248fc71b123d13ce2c884f29f3f0814b6d4da38e3a4da221ac4351b453e760f091809d6303fc7584f99899e56327cbc6af209d39560178e549eff09f49c34f7789a2435a7b7c48104d5059626581649edb1b0487146598e5619627b5c2c721e13d462eb946e9e8f03d4af34f2f863656f2796c0392bfd3cae39595b29e5305fcac44f258a8e561a790c1ad2b013c262cb935e9dff1aeca7d4efb8ba24c9a44bc1cb112d3b6e22d95469daf1abc9704ed1812e578a767c10f2c6d3b2635d94f68ae704842b94ebd80d6454a759c51129350cb619694c89d3b1abca624e898d7654b2738d06713493996354908099f701cc67d4e55803642b2723c5cb28bd0d1e2b783469c8b03fc7f64d3f82fe34fa195c32b27d92e6e3348b9a9c57042c97a4d0d82163432712c05b21e938660f395f4806f0b3401b4e13855a57da702c1fd2649380618086932629379621796869b3f1bfc75e444d89ee1adc36b92e888331064b4c843b086610b46cf441988321134223843f1b511136820844d1b35106620c90429bc746ac3154d4d8b8e0f842c193289437164481e910290d316346a6886710d221cc45290b7143531ee280870318f614822ccc7270b321cfa6f0c80306911c863908f6c9bbf0c7c35b962c9bbb17841ce91789bb705746ea4dd9a34228926ebc2251ff521662ec8f048aab1c948308f03279e0c1478a45078a061c5c2c185c50e724fa445188a11156213c42c886b005a3e242aa85070bea01240f0817b028604143cd92369bab0e7419195768f3b1e740694dd3864637d26e8c70f266d373e2e593ae8c9f1c3c32745638e5614242b14dcd8e16409a6e5c6010c913726270804a9b8f0e543b34dc5880a342220cc41920a5370e28593d324b93706b3891c69b7f3d1c76481811b25247e304891e8ee3))) (q (ReplayFast.packedGroup 6 0x23dc2d188131f110da6129807911a23394451884f0af6151401285d10b460d1c4cc85d51d3d0d1e037815d1d8639cc754425380f2234401289b1121215f42a285d10baa28342d18e4b126101e601280e501ae008c00b8079121217442ea8a0d04320554498820f02823be203cc8d1004a01e41a385911a6a22ac43591030baa094a1a3c71311da1c2c2e885d30baa23dc47988d9068e1ce481d88a3072e36ac1dd831b11c901e6389870b004a01bc01180170bba0da403c956b26de0e942e885d30a2217542b788f711e615b40aa88d90e721cac19e88a311fe36ac33288e51b9e33aa1b4c02501ca035c2ea821880f316441b488d1004a01e44ce80d30ba2168a03ccd35115621ac451884f0b2217742e180d700de008c00b936f074a165c2e985110baa02fc2b681550e560cf411b88e700f2266448b850511a6264a03cc6651a6a22a43ee825905160c24801859120f21b0c03c48e7802e035c05f8a0513e224ac10788d3828217f4473800086d30094011801711a60da42ee936f074a165c19c85d502a90da638980250b8623a447683b9072e40ec68c856f0cca0da2476c0e501ae082410c93e90bb223da474c5911a6a40ec455839710d6260c1dc48d391f6039406b806f00da17442ea85a304320d72468c0250e9e01c403783772b32367c1b595612aae538c1cb88d1143e23ec2c8907911a61b0c46bd3750dd1234607280e906ee558403780711b3e538c2f5836b072e567c09e802501ae01b446b890911a217842ec82191e85235e037837700e20dac1cb90e091a72854332910d0d861b1434c8a1891a328343f78a1e804b0094990807100da095c7c347a59fda0cf23b6c151263e1c1cb03445382a24c7c383853c80eb0e54878402580ea01c403684530b2e00946a1932104ad00960368017004a0ecc3a886e508c20ffc89080e901ca01c403685eb0f49114e038806d08c611941ff82572522350a12bc017004a210c125407581ca035c03a821904ae168c12b845300ea01bc0368023002e0554a7f890911b223dc47d87170b921db4409c3d908be13a4ab590c89007285c1dc47659a72363c3aec5f11b15141648b820f11d10f168578eec874b01bc6db42779d6e049a12bc51100ea008c93a8fc884a724c448b8a271235064607480270d6a1b0423e412780e201bc1bb8d9f29c501d603a8209024e064447b82530bba55ac12b88e90a2223b2129c71327d10646093807100de164412989bd032240ec51383972aaa2662129c12700ea0824129871327d2177412b956724ea52aa12bc5dd00e201bc1bb959f1b3e4b1c2dd4255827a567a129c12700ea082438c93e9032317743a881910b463aea093c0750412242450689d50b0a171409383770ea226c438f839d111a17742f08a1f03234864a55412780e201bc09381911362367cab094e28323275407380e500e201b41a0839d075605667d68d830502405a093ca0d1212161407480e50b4617ac50f85e1205d034e739827680f301c4037806d1ad23ad40c08e9a80eb3c3479b85a30ade3a0c0ac82550a8a039c072806f0e2634d4454887f0eca23444cc85110ada0eac1d2872b2932269c03a891f13564d444c98d4d1006268203ac5e50bc6171469a88ab10d61ebc451884f0ade10a4037806304ae094c409920300ea17f4069807922e245bc1e48ea1024e45fa069c06d1a8101d62e2856f00c6084406991c1215e01d482f8523032214146f740758b8a01d40c3904b0a460f14282875c902701b436187530c8a3b2c7a481811b291d9669a88a910fe228c405871301ce03940378511295615b41d5872b0eca26f44e482590cca247c4e78475136e35344e188038d621d423b2cfab04ba47444c0425581ce0394038806f00da26c4288856d07562754395839d146a09647998eaf030235720accf0d1e6e15bc2d18e830a8a10a407380e500da018c2ee83ab074a235c4d88a0d13aa1714191839d0e3e43bc41e876b118a231c4648159109e200c43582550bee08440c08d9509961d941e443a58e260e944cc898b0b8a1d4435086bb1ada0e444b44255864609541cc8348874b41bc455886b1146213c38c85450852018c513903b1afa0e5c1d083a3137a234c2e293e9219256fc10884e92bfa034c4168813074a0f260b29057079214821d2c07100de01b48158e49074a3482815d06f1146213c036813d2056149a741c9091d0623a2476c06f0ada1cac4768fab11fd3a0e037851111da3eac51388ff0bba3a0a79bcebb0ea13c36038806f00da567c1bb8f0d027a0dac397839720260d7447d87ef11ed34669eb89089a270554acf47f582aa0cf213bc07100de01b4a7f83350fea346413b8d129ce701bc03683b3075a3cdca7f83351ce6365e69283451b2d3aa6037806d1d523492891c33529fd0da61b488fea2430b3c1255107839a105287ac7c3038542a633093b69d771ae435b94929c9701bc011801702ba05040aa8e4a892f174424b4ea980e201bc7548ebaa0bf01bc036817b030e34a282bc4cb083d40ae1ec8460a02705442d14fed8e0e150274fce9f122d0da6037836885070544769427780e201b414182771ac937662bd8dd89eb302ec36082dc9eaf031c0404d4d8d5235325d1c06d08c91db62ba876d0b9a2e8a79cc6a90c0242a26dcd0131d8524560a889152c0d2e8e2ba8f889313) (q (ReplayFast.packedGroup 6 0x43c24e1c665191526fe3dd89a6937b14244ab49b7963a164452249b1a18e323a4d5c5c91605269e2e485c716251e962a087a50a1e1434121823d006926860ed80591fdd00960128cef09021224676499d840215b24ccc1fd2819264e66f833c894304340614017802e12824c7c0171e3d226600b88988c87005c321498b802e335218cc01706310b2600b82c887d3005c1f44983802e3892123c017048d260600b8dc892e7005c70247bd802e1ef24b4c0171a4d1d8600b8760902f005c40b48bf802e22fa154c017055119f600b867c901f005c4074965802e355a4abc01728e9255600b8a2a902b005c40a48fd802e23f20ebc01703ad1dde00b877692a3005c8af494b802e4c2a4a3c0172b2904de00b81368097005c0254943802e4cc2030c01700c1250600b962a927b005caa24937802e457249ac0172a8124c600b93b49257005c7594921802e530a48dc0171c45245e00b9526921f005c9834909802e357a0a5c017029523fe00b94be91f7005ca2548f7802e52b2479c017297123c600b947691db005c4df4629802e18a2474c01723f9239e00b937891cb005c99248df802e3e4218ec0170639236600b92f891a7005c97548d1802e4a1a467c01721a9219600b90a29027005c8464807802e423a078c01701e100d600b80348f83005c8364787802e41c23aac7170aea4c22339c4690b81166e4218bca8a431aacb3745058b9a172c589422b97a22f141158bc889f70d5cada44c19eda2ea21e4d3430dea35b21d2c66b16c90da66e7901a868f1c646b642778bb6490a05dc6c101760b6a12bc3912a2d064677f914105b1049e335865d16f103a66e7894081cf035c38440e58ba239b4ad680d7802e46ea03dd061098101e635990e280e30fcc403406f80860abc10f80ad0f0e0a4a036c017029e5302031c269290d009e0948172804b33fc6744017802e0df403d80170b361774012806300de277c3938d84804b005c9c58063002e24d407480e50bd6005c49a899d1252285447d80e901ca035c038806f00da009c4aa9125004a359c6ad821902fa175473581c51ce216f2031c0170bc2166a012c07100de4172011c3c107c9005e012896511be018c09e859100f224f479f88a31156213c3d7801712aa3cec480818f12a2083c0a8890e802f00944b288df00f224f4031813d0b22251c79f88ab10d6039c4a88023002e05542ea88a3109e1714291850110161d444a18a2704ba177449b81912955039e2cb936f0bba0544881890e80f3039c038806f00f20ecc1d8836a80f3009446f80e901ca01bc0368377024e17ac4aa85e11e85018e0128965128e10a446f80e700e201bc2c8825704ee165c4a8807907660eb41b4893d00c615641a3890f041e05047218e611cb5018e1b4893d1e7e228c42787190a8a233c03783a500c617746c240638b8a1644038806f00da018c86493e9030e05ec68a8d211a3a0f2426582ef2cad0e9679f88a3109e17142c8806f0a4614042b685dd144e250a03cc02512ca251c13b80e711be164412b859712a201c40378edd04120ec41b5893d0e3201e213bc02511be2594acf893d1e7e228483a88d084af01bc03684fb076653fa129c5031ba1039e0128947004a259412984e901ce0ddc49e88df0e323cfc2c888a3115620ec427886b04ae115413b89510b4617142fe90c9041e177448783478a220e9213bc0250b2e0d1c2e48276868f00944b288df0b2217f41078277921e404c33942578b2213a4036846307b2095c4a883ff07f2255c4a586a90b8e124c86484690bba3bea12bc59100de01b42e2904b0bfa082475140e7804a094c4b284e901ca035c037806d11be1644073846306ba13ec6bf83d9043204f40a889510b8a3f32073c02512ca094c46f859101ca035c22a80e70b2e24544aa821910260ed43e0886481cf094c012896511be164427489510b4617141b4893d0e3243242ee80e684a7094c5d1827704a600942b7825706ee24f483788a120ea0d1c2cb88d0868f09dc2b7802511a6095c46f8377127a41bc455886b114241d4451884f0e32233c1ec806f00da018c4a885c50a42149c280813d0282243c1d285dd27d217d43aa820d068d0e962ea850484af094c46983d90ade09dc01282570b2e0da446f8951127a171483788a31156213c4358527027a3d7c19c85f70bba0e9212bc25311a6168c29983ff0a6e095c19f48d384a601b423048d192aa3f1c4a1481391be24549fe890e8a0b03a401385b920ce1d42073c3a506d2039c0728023002e0ce40aa85d50f5a0eac96383b486d30ddc0934347ab7e447c67e4277804a2592093d561024d094e012894681a717748eb4025804a27a4129802506d227742c5807b04ee263c2e285a920de22ac435807b00de01b41a389df26de17742fb820901a635fa1b4c25300f6009413b898f0e163cfc45188cd12e60da43a8928b0bb2276c6d5892086d301ec0128277131e25cc03d86b70d5e2784a3889e684ef094c012807b04ee277c2bf80e901ca169c2f58ecd06ee40ba13bc02504a609dc03785090e5e15a49b1856f0bba55bc03780712aa909de038806f13ba0da4aaa858b072e40ec2ee827686d327742c5807b13be2894451884f04aa2402129c02511e101e69f485dd074a0ce2012c0250ba20da4129807919ca228c42787170af6151401285c300da) (ReplayFast.packedGroup 6 0x84aaf87851302108a47ec37111fa0dba6abd4ed27360eda17bc2f72bf123f670794ec87eb2504684942500be182c39686b700420fd4a9c88f316310fd61fa8d09284a017c35b802126ae430c47e43f59a12509402f860b0e5a00841fa865704d23d7401a4cb58f0a12bc99046738ce6160c65a457f9aae32dc2bf8ab49aaf162c2ba8abc9a4f172c5914d218b8a171c64d4d1d8d52328a68cc58315653456354957299ff008435d831d0ddd3216399870b0cba19ac85d8c8516da564c5324ce999d219743358cfd8b222992674c59119dd2e6e5cd85e119d52e6e2f08b9a99ab32342a74c8f8066007c1254c858cba19ac3548b8497f7173c64c4941990a0e5c4a087330042049c58d87850d3e0ddcacc959f049600cc1148cfd17f656c43dd8c8f19aa43846754cd58e661c2c32e866b19d242ec66a8b6d2b3a23125fdc7850b462fec22e91af25a20c7c7bd4cfd8042245a677ca630cca2b0a642c377190933b65bb8317063e24ac27280f099d72e543328cc4990b108c6424ce98cba19ac3558b4e99cb1bc46bd84e318e533568cc8b9a990b0ddcacc959f190a0ee4ae4872f192b4ad41b54c8fa7b6323632e866b1917171c5c24b9b8e661974b3e4a03842a17540d18a0296ef14446dd4b658c8e199432e859114c5270e10a83b8824f2e6c0938b9b13862dda4eec9dd16c9321619283772b3257241b64c7d87520ddc2114bfb99be566434f824a928325041d4837708462fea639c50b0ba2310e7e4812b0b7d25066218bfb0042557c4a08377082931c636186d70db241e446780f1072e5002622c35706e1310e3c28bfa98830c7c3774bfb8042566434f87d52b922594a134bd18042233cb1480f097970364a274bc98d5e1b443734ba38b2215ec55d866b14c12c6e1d483a7162d2c662858708962f13dc27e80f0962b556c4624a9f8b0628d43359478946b15ec5c54a259bf2118250ac01d1429287e10485fc9433006c4d68fd4942b090c19e80551d110d5e1928357239205ca506c9550671203e0a9880e940b07fc2df49df959e19ac58549dd8cd22daa2c3c7330b0e407c335967e8b0f19bc33485871719273e3a786e8937f1c0ca1349b1930615024d5c6d70ca922761bb95b08a0f1784283483b8d5a0afa407c14d0069193e281864e8ce715fc2ba8ab28b3709a4a13454f8b8e171464c4521859223f2289c12906e10cb619694f08a0b17842bd8d7c8a03203c9f044f18a26255a260c12b02a90f7e6de952f1e8246a480643a58b8a172458a438f96320e545e64381819a323c6098c470e1a0e0458e83930b920e3c46689e717a21aac459438f819a323c6098c4707022c74641839d0b920e4c386871f071e2f441d2896d1bba22cc8bc8c95191220242ee80790a2246441ef8c79032e19cc186438f8e1a3db463c86a904ca589a1c0c0cd191e304c62383230e1a0e741c08c830bb2125464a88cd0f76273c5e843818baa12544218c9512da2f42115c1f70443445c10c40cd84561c2c1c080cd04420e3c2608393136223344f383a5137e22ca260c59115110e9635090e30a410e3e1158381019a26dc110d33b114208841c7839313cd0e3e110933b1146310c4d58493119a2ed2110d33b11422c0c4668ee113cd03361c0822b0442277c4ee901f0b920c8c1ce87190e16160c0668801114623141a492090eae093463f86c30ca903361c9880b2b3a4644b0586a90d46065c1478c71019a3202110c3810e3208ac99d88a31142202c83a87ff071e0e941ce8323144e0e4c83c93a5069217748c8960b02ae065c26085c90442055c26d85dd0e321c2c3e98a2b0d521a8c3f38601113a14042a785bb0ba6537c63944c190160e4cb05828f2322065c3618c7d1cc63f1c33d8c85191a144481a856c874b08ac1c0838f2676228c4278c43187e173424983a51769124e1ca93cc874b173454481410a4e0f847b68c3c871f4cec4518b1716060e7483c86c32abe2c544058ee115ca4644b058291279a065c1478b1b019a14121c0c22b181a0e041c78a0487031c4c57b8bfb1812173480387d30d521aac2608c06845708ac1c085d90ade43ac54e438f8b2229f21c0ca05074a166c1ce933b11420c8c3ff87130692289c83c84db274a07bc2ee88a31076202c2ec849502a2142c4f388cd04ba35ec77d87bb0a821d243a58bcf178a065c23483d90d8a0d6c1c784930cd613c41c043a59886176424a8c4502a20e941ad4a05a676228c6068bfb119a1eec5d48c070722171c9e6422ba822287c1158a148b374cec45090751146202c7e38c850baa144412e859a8457289c2ee8a0d0baa289c2ee933b1146281442788430ea21ae4a0e8a2b04562f1a506ca0d1431285650f8719188630fc5128a35072e285251ad1d1176a2d9433593ad01d2311413b8c3c942b40ec87085dd1429289661f820927d217742f08a14943f30345fd8c0929a64cec2e288a3144a0e5c5158ba923a2082450f4a2b87224f3250fc71318124fa42ee85e1143d2896a69903b21c2177450fca0d1815286654f8263190928566208a0d8baa28163d685a91ea615aa4f4c15d06460e744f48df493cf0e7483a880913ce43ba4f8c15d2aed27a6400876b1016279e2ee8389032e35ea4f0d5d30ca9277e58a858b1c21277661f858b1511276e29a833893ab1c349e149cfa72a171c63c49c98b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f435b8ddf17a20fd41208eb30812195447f8b1b0fda0cd44d3c817034e539c2e047ed84821adc07580cd004223fc58d8733067204bc0958ddf0042168c8d785c10dc6234caf6423f866e302419c422184420aec110823f0fda269c4ef870b13ce22ca4d3c221047e1fb415d87190e1622446b688a30e663cfcb4b47eda7be4fc215dc9df1b8e0e443358aec847f0fd4566866b15f90886606822116c21eec964823f0e3235b42b787ed066a257a110c2bb076e0ef40fb83f504410aee5b087bb047e0fd415d8c0f0fdb4b244e387191ada269c0a98331004226f45d142bb861208dc964870b112222cc44d88a30fda0aec4f38bce85771c2c15f82bb187e0a445c3866b195530fe79f8a8a981f220c19b4b6196c230361ca8393179d30263ea9692979f2d0c3358bbc96c32d845e6c6a121c64b224c9c32713252d8611f871907ea2d843ea8d6d0ade2a7c3958bc5a9161c0c5bdd4370f0d2d861fa8d6d0ade2a7c3958883067a35ac66f878695ef15bc54f872b22e6195a4d8c56f235d08fe11f838f0d4e0e543858891114622de1fa88b70cd634d454148b7916e295a4d3c3f511060cf24cbc3f516aa19ac5ff498187ea4f8c60c4941939e0edc377898107791bee2e38af88cc7198c60a85cf15f5198e2e685cb15f1164e74185cd1ce510263958f02871f0fd45d7866b168108fe1fa8c350cd62d82066c0cd134e198c1c780cd047e1c2c81084091aae164c3328b451b56228c79f8e048b2703343318409071e355c810823f0e162f346d588a31e7e2a821c7c3f5019a08fc33185930df60e3c38a8665074a2d148108af728320e54744438f874a303c4d8838f18fe1c642c18d6c8cc7033411f89a70cc508fe01086bb024e091411f961328461c14307848700ba203c65a941a8df7175c35c84050df6508c0a689408cdf1ab43528bf48cc7198c33780cd132e2d3c4ecc39515b5265e4ec8719019a265a4ecc6630cde03344ec4af7819a2dec3328c9086f71c2c39c837b1145265e331866f17422d3c4cb8ada93b30fd45af49a79352049a36bcdc905ad164e066812688130fd45ab8665181d03361fa87330b261024a6780cc8b0f042c16c450f8bb20544a9484530a7a143c40944098b0e302468484090042509412087c10d6e54e447f85931b8a2bdc11b83d90e6626a430583f513b2269c38c8bc51ada3b8436b4bc5a7c201ea5d4cc7312bd27664d4870b13b12bde57b8bc50d4a2f3a57bc6a70d5a31da4eccc1117522bdc60386a7057e27641848d129813164c757475587ee0c9c40745938eaa533c2c94bc7821e0b6242ec85d1cfe366c2208da8976b043c94145938eaa19a43378a63181a164c75a4ad796962b5c4ec8b808eab1d542c389dd8d6e34aa3aac58d0cd219bc606906f21b2277236bcbb51dc20e54581459fa22619522c3c5870d6e0fd4385859f0eaa1b5c6048bc7190230fc191839d263a4e523aad4cf0b0d1b5ea5883f50b0e1adca1282411d66167c68483d913523aa43a885c30caa1b0c36b955d2c6241e236bcc1117521a9c3aa459f9d52161ca128d090e661adc1fa8d7f04823acc2cf87510dae12bc1e546d78caa0f2c36b86d90dc6472ca888e5c9d67444cb14826c9d5300842c3872b284a342402f860b07ea090444183189b8f0e4c1c88aca98171c2c5b08b4116aa2b3414882fd21c62d624eecb4d173a097c4ee47558e1630245d48c0b15ee17343aa8dc68b0f161c1fa8733019a3acc606866f1d523ad6aaf86c320f20e745b54eb387ea1ccc33480cc9d5f0fd439980cc981b0fd45ae866f18193aa61fa8733019a19bc33489dd1d522e345ce896d16993aa61fa8b570cd22d72751c1292d9d14a631685289d43527c0aa4e9f80ae016c0ed4e9b8b5a04ea460c5c71182368a744c6a71ad93a0e5bf85cf15a939ce2e58ad29ce31afca0a4e638c1e3612044c6fd0e0a1c0c1b3812902e603ac1008088946b160c51a4e2596d20e445a44df5a676228c3858d6d1c460dec65789d917e9362e40785409aaf2dc43328c74936332443538bcc928354e401086310e061bf44d8437b91225934353837a91fb3f4437643f592821adc0108d8b1c4a1ccc4a088fd07e92c6e0108df491fb1adc0108ddf0d3e0ddcacf95990482355c47e85a3163637d647689430c612c6e0108129235e2c6c1b548fdab3209041bb869f1bbe00844b486b70e5e23f46fa909b11da2c6c2304e619a4217142e3866516fd396e42788910a4e5082725c26f29664fba724c6470cca390e2c1859114bd0226308826f01112e2e65b8665171538964a083f5004225a435b89f70e5a5094305840304820c6262ac57b18a92c4e05e917729d123f61bb959f025223f2572cae50d5a2c4a711caef0d5a2c8a294c5290e11372694182d887eb250435b802107ea362ea9c95992b3e053440943f586ee0fd2689c4e910710fd66e4894113520fd4861959900be344a1fac94113520fd46e48e230d6e18c438286fd0c2237d41d48d8b06ad388e35b8d9f1f460c9486196949c230e5c1d693f320f1367e3828d9e9c1f04a419e4e059c0a19943378aa09c0b296c3318a649beb0db41378def862e0eda6e4c9411b771adc8714db7849e29126cfc6fd11f93656409860f1211363e8b186e69b171cbc1bb83252d2a05b447e4d858c22203a6bfd091212a20e26afc4151abb) (ReplayFast.packedGroup 6 0x2a062c18591150115962b296671a4d2c365868b2d0b962c92586c5cd0b9e327257fcad90b9e2e0a110cc190b9e2bf20c8c10f0dad052e10785fc819b033401081a1044206442ec81510f4a10041f788f7047a052c57bc4550f0928562cb935c932f0ffca114221844203340d084f90f0908860d087850442068406684e909ee3984aaf871329d6392439c91d11156082483942218342033450a81a10f0a0684a6781910d7603341fa802109fa0c6caaf8d5f17a21b6410a822123a248e457b8996832303340c884fd0342037406c8cfe832306840668191142b13dc3c242d79ff60b62110d5d304da08f416b41918342064401082212abd06460d080cd07ea220c35d831b2abe1e1436c84f9142a02fc0c84ad78cba2aea566c4fd18811fb67278dfb2cba3baa0dbc1b71ad9099e5d187ec836f1bd438c8715282e306c9e08c32834306840db86b7019a008413384bb287e24841208b1b153f00c472a49df8d4e32ba25dc705064e0ca41c7c8ed1f45099e0d0921b036d06864ef81a10ade56ac0db41a1836e277c0d080cd0976099c2ec80cd134e0e74191838f19de098c6758a4f82a251921c7c70b0cba19ac6468b4f272a2e82133c71325920e3c1338d6c93bf06dc0d0871316ca437c9648cd5267635b4450838f0ffe269c1c88323073a0d2483c863f169e19ac5f749a7934e2dac32e8b6c934f19ac3328c6492ef501423148f1966e0e545f747ed97f62ca22b2d6671655088636e94eb01d6277a0dbc1b703420334110856f19d20b5601086b72ad254e46c282d4844308844ee81b686f70dec5778393177d0dee1ca8391161908860db81a106f60334110903b0bba2e6c2e885971fa50dee06681a1036e12ec61f871306f512ee35c84f91b1e487a20dc58318490dee99185650cca106c1bd8b870d5a2d4220dcad30d4a2b7215fc05716250aee2c88d18836f06dc0d08e48836f0fd40d08713019a1ccc38584bb163e0aec35b8ddf0e72228c42781b710721b9c8e383090d8603b427384e520f246bc2d196530de24b3419e82371c3e0f6420d87490fda1994478839d189e2c3415f8bbe91e32bfc3e98c008fdb371c7128acf12ee296220dc3f50e264c8c20d86650acb388c337837b195d106e605839d2a022d0a0dbc0cd09ee13a425d82bb0d6e068447887130e7222ac43588a3109e377c58f80211c22277c07589a70dba0f64a028455212215943f6870b0bea17f42ee85e108362e2c56b85270cca06dc0c38a4e8fdb1ce4451870b0fda37d43328ad68acb14442f485650b81277e10c81d6934f0084a118fa304920cd4197860f1286489c4d348f19bbe1adc010899b0492090458d803106520ce4095812f11e21b9c8e384e709ca1702478c4f7244e170484988f1040a0ee215dc4bb163e068438992c913be1d3c39c93231156088443590790d861b9c27485fd190a33bc10782ba93bf068425d8b1f25924c8c110903b0bba2e6c2888fd30f5a16e47e5856d0e021fd423e80ed0de2463c0d447f5806600c400f824b0fe91e1e85e81fd0de20ce225dc1a1019a1ae427c8f7b0dce471c18f84e50ba612ea110c38f073a277c1ca8bce834308840d087870ade56aa50fc151122a0ce44c0c40107de23fa3c3c3f5044230340108c7f019a08840d0815107ea0084ad58a03092e1154638840107de167c47b42678b8e26020d0c1a1284a033468483f1044241ec0108e5510250686133856f0342170c11083f500422a7c3958883181a14442b487090c2a185c4aa8e5512620cf49168e9e8bf7171c2e28c148a032ddc288949527e9099e11080cd07ea1ccc0108c7f143e14042d1826709ee46ba133c3f50442287c0d08501004231fc50185c3119e03c42f586d90dda1954133830303ae220c3c385bb0b724b1c913833d003e4842280c1a10e2608842e183f500421cac28888830e12185430b89550a021ce49138e55006a0cf427488ab29563a7c43585dd041217ea50fc1a11433170c86e49b1a15a0ee4102856c93331c1ca4b46e5866e0cfc0a788fe80db01b419e444d80da23fc19c4347840a08042b541a1981a088406683f5004231fc1a386b7089a3424a128bd107e24e6410a8241102601b40d043478442303406683f50e66008463f86e5068e1404370c5a3235d14061fa80cd044200843958acd13621d3c28083350b3e31c4370821513320eea2cfc59f0dd914061fa888300420cf4280895518e247324d8c22100421b9c67686ee8a031cac010833d12aa053c8d185010cae5a2423046e587ea15bc54f8c770e561f545e2434784420d1c1c7871907ea033439c88ab10d613dc274802118fe26c436f86e5143e00843ed83bb03fa03c4181865493630fd4066822109ee008463f8c0d14062f424cbcbd11c2222de10a83ba871f0e3c1c88996868f00841fa822118fe303496480cd0e1622444518a19116e26c41a34c7f81b6036406e82170756075a50cc3f509fa22dc38c87390ade2a7c3958c7f14322f1263fc3f509fa31de3958a1929161c0c3c38657003a5a247ea4c0d8d72422411046fb8b921bea110c0cd04423034aa887bb187f4f6c3358c0f8b8e17245694c0d844230265b08b1e974717342e58b2096c31ae48714acd8042220c19b83390faa016c90889650cad1fb642788911f125082110c221019a554483d8021284a342420183f1089a)) (q (ReplayFast.packedGroup 6 0x1bbc1d883ab04924e741b58db90796304c0d09030875708fc1928aa0874b0a942d0967320120eac35b86b9047e102c1d243ab8006046475b82a50b4259cc804875123ea03ac0fb9511262a0edc25783ab0492593c9ce95351b72536c5ab8d8918210eae804823f074b0c9464042a580060c6c3c2823d0486210c7a58ecd054a254a0f8c701047d000e42e81f106fa16948048003077613eca7f8aa307560f2c1d243ab90ba07c41be85a52012000c1dd84fb29fe2a8c1d583a529b6017c7178f02874b0e9447c4e2f8d6e1ba418384e10db90eae00183bb10ba07c41be85a52012451c27d94ff1546567c1d587510dbe19521d5c5a52012170c4e788f9060e0eaca8884af29b52a8e1dd8785047a090c35d884329ea0b642599264924353d41d582d909665442001c1f106fa40242d2885d2b3e000c02f82491901000e001831b03e20df480485a510ba567c55194ff02ae24840d083cb19052a8e001831b03e20df42d2900915464c842e183cb11f12a8e0f8800310ba0df42d2959f15430f2c1c0400383e22174001837d065e567c9488aa31c5d2a260d08b1c94fb296c5508aa515123eac53e4e2f8b860c6c2d290091c5e536c64188f9034224840ab94fe9c5f1cc479f48f9954a068447c4aa38dc61952536cb7b148a0b8c03f4a45aada402a47ccaa3148a29b455283951ce507c642e8eb7082a397c1de83b9067245dc71790bd0e021d042d29009049e294c5288a43148206840f8485d827a0cd402d95ed1d6e10541998155025e0ee485f85a1287a0d747a491151d7621741e58a5b15422a9447c8a7c90bb0e5c18f873110b93aee19a83b90666016c0aa812f082a08fc7a493211a1255242528eba9e93105411f9321260a02247d185d32a913206a6d838090bb1d1480492911e7e536c42e8d8919013cfe25792aa9c7b0a047d88f311d5a3ee47da8551113d362694886e3093e38f448282811b11127e24f94ee9e673ccc6b24f3b895e102a79bc05b214e1c244c1860f04952dce5ba8b73259e2df2799cfc308863f3a791cf631c360abc7d04f1f893e489a188c25918e901fe07f827d0622473c03f4ec5a02a3b141a28fb89e1b3bc47464f03a8d6104277cd113222a0eda778c17d12413bae13e900c9dbb00c400f8154974304f41988ba09cfb1f4c1ca8a6a87b7093c73e8a4514920f6c5234ecd81b603ac10c4ecb872629aa75dc2450f0e02a46d788170b813ade5898325190d0b06160942a988b0c94396836d07520c943968c4496f700ec01c800090bb53545ba425b90ba096a47bc45126d9101e38186ff16f50fce29b83f3080d15e62c785791581236e1bb88db11ed3ad668b808f067d14fe68b808f2a260cf4383853e8c2b1c1430a86171d67203c19c4eaf82ba2e62644ccbb02ba30a2641cab119122c746418aa51826083c4758141269903be077917c9b5f08146d792bc990f0cdc19c805b212d320664387ef1901374628189e51ba13aa60ae8eac99db33b419f4e9f87c2188a574cae90b9e2f4a744cc4d0b9e2c2a2dfc50b1cc20f342df410792be041c24b4c9d8b8a3272311c873109e188c37b85248aeb15d41b442db8146027c16d4e839bce356a73fca290cf6582a05dc60326e202ec8804e738d4e258a732c5d11ee9364e3528bb69b1336246c9867f1add1d8611e8760880f101c19c4e618a1653646bd4e5587b21db2727c6a70d4a29ba539c57b14e539262bd8a4a90d309141ff88689c7f0a3cb054e258c1639625a5c15d1695388e2d4948a9c2724544b083f70d0d381652f836914b9247e12c891e9bf752a40a88ef1122937d611c8bb6993b171c64e4dc998ce0da46284dc78f4e0cf26e2c70113310d564e686bf0c661c141aa4da98d4e1a945d540bb846e0f6405d4d9b82ee43ccadc95ce92433b9c0bb95b92b9a07d47468dbd030e3d6a1aad43f1241091e4e68355048d349e3539648917f54045e04869938e22fc1448705016510d607a8d26880f1c1c20340e98b0603a2093c127086919a633488689b1f03d4709489f81fa227a47dc8fb23a5287e4b08a1e8a1f258428740638c2e018a229c5d908a5145e38585169b0b1c343b349ed807a27b26bfc0652291018638380609ac301949864287807a0a1a186c5cf06191fde2e287f69aaf0b9c8284d27808a4a822b9c03b0ae5346621e8d6092bb10dc4ae49ef831627ba689c1032dbd001e0f580068aff15fcb014cff81fe4cca487c5cb1cc922fe4e688be8d0f243c37240bb81761a1c9694ced80ba4a12674cce9072642da674cb0707222ba2587cce9072a0e445874ceb87262b82674cbc107262bc247dc96111f5315662a85750b162a3a61fc707066230fa672cc7308fa03b46724cd587a640c265ad1f1195f01742094c9181664b2a646c72b0a12165ca454c8592c231de3b68981263d31c60be8ee6988308dc19a93e70c5530fe7a88407864e203c20388fe984b3c8c7468f5b116a36f260dc39d1ba5303665c815d156d302e0668dcc980303344b145438a76150c286880e97f7118c934845c97a3371c567839516852f3e9079270978b2f14585839517792f161c8839315d92e8e53a839115212e869578708949f17645274b9b8b922932501c0d914052e2e2e285c716fd2e1e204942d28612dde1028a1696530b3471f4b1382ee56d484345638b2e158a36dc2490db5) (q (ReplayFast.packedGroup 6 0x2b2c5a68b4716a22d4c2e7820f117a20da03dc3bb23860df41bb800300f650444c9954904da104429f8055018a0a9c1718a0b22e60a22171ced51b423f0c80082e31e9d14fe1be9411082255248e180030a7e282c8b986348a7f3b546d08fc320023d3c86082e39f1a0b8c0c08cfe80f7054c03d80c5114e1e1203dc153138e000c28483bb23860cc4b2a837d06ee255c03d91732a11110618195f880f7049c1dd850923863bfc2e8853b0ea2125492f86a104da15ac6a185dd0f7a0f2ca5b80db053e00245658a5514362d4a001c07b0006345c0488de7042e3a421f9cee326823492044c60b01110f7e6a783df0882110c6de43df9b6a1124831407b80060f7c2d3837d00f6384ca1e407b80f6000c1ef85a70b42114c1be896129520fcc421946c88a717642ed840a87bf01ec00183df135214fc0a88453133614f229fc003135201ec86e840a87bf01ec00185d90bb626a4205407b80f6000c2d3837d122a168203dc00300f659cc48a90091abe0f7c4d494db070259cc80495c9188a19b21efc0032ce601ec48a900913525664640407b800659cc4d4837707be0cd4769807a87bf0ddc001967313521db403dd0091901000e00183df06fa01ec2d3853e80f70f7c1be85a707be01ec19a895f000501ee00183df06ee271c0ba89e106fa169c03d87bb11b62a8c99087511086267c1368aa10dbe4a4432a81270e8509b613687f49547174400149edaac634a24f0c3df06fa169c2c4800293b71b444f08fe29337143402f87bb081d236e3dd801d0066497c46d89498a724c8247cca691d5e2d8a3decb71168a2df456885cf0eb70e546e647439c8240347cd8dbd1dce0acc7a0899a8af31d6c0a987bc8a5b173c24944af9a520d146b443df9d6a0f7c00184af067e125429a85390b1112be1ef80030d5e1254257852d0a720ce4380870506520c9c4a38d5f1d1512be00183df092a15e43a084af0e8919b609390308b4b2a8c6ad44fba2ee464a1efcd5f000613ecacc8337067e02a43dd85a50a6e1d5429c874307020f2c94883df0779169627d83370006566438287070b4a1d0c29d807b0e9e18dc64045a59312169a27dc0030f76357c27d805f28da4c8412083f70a721074acf80a889f7000c27d85798b4e162227dc7451abe000c3a087010dfa0ce429b8fa3191e1eec67243dfa166472a03dc3df00f512be38089da883b23fc75943df953a15e21d5cda119e212246da41859f6e061475642a5ae0e479c07a8e30811f023c31f86412049023e7d8863d1f79000e001807f811e0244acc80db01b20c7c0888e5c8007000c24a85c3075656644c48ed90b4a402425783df139e1b44adb81271a8636f47cd8fd7201a00f4171807f11f23bc415283a529b62dca1efc3ab095e59544c490090b4a264c0018ed92b321abc18f91a9075a13ec3738bc90eee049c1e581dd1b7a0f7c7cd905b20c63f5c81f8b7512922de420e89ec89f740242d2866c895f262480485a500063b64acc8ced19010eae00184950d5e13ec1d5837706fa0ecc2d29009139e1bbc36991cb095e4a4c64043ab89f6000c3578aeb0dde0eac1db4aeb89f6357475b8003092a1abc1d89375287a3f8c57585a527361b8c1b58d7489f7000c24a86af168201f41de89cf2bda0eec37785a520120ddc19786d109f6451c39894ff19064a4ca6d812714b636f47758fd69907017c79f4b418006125418d831716820ddc1be85a519061b8c6bac3cb07024a4ca8284a529c9320e35786e7201216949b9957d0cdb19b41c04b4180063adc1dc839716821b0c36886e3287a1694804835d0796504a5a0c31b00061abc9ba8aebaafa1a64382823e95473ec421b8fb491f33c346de48ad86020a7242ec6990d36029406b407d86fa0ef2001c00300fa379c77f89932b323ad468b809106fa0cf406c831f0222169480492cd05460eec1278e17072e29045798ae115d62b8c0d087190e6a22b46e9407d80fa000c47c8aa30d6e20e442e86389547000cacc8993131201f413688f91a8640242d283811546000c4c4959907022d042058b4b8d723e0a5a0c0031312169480494da93372d045a58a5491f3000c03e83b319061adc4cd426d9d9a09b2152c7851dfe3cf4421407d800656644c987f5131240242d28ec9054623e41c0807d19060a94551c6ef0d72102c5058d4e854b000c4c485a520122a8c4c98ec911f2320c1dd84fb054635d420582a521b935d600189890b4a4024acc89931d9223e46404c8380062624acc8d7491f3000c4c485a52012566435b86392a124c84382860f0b860cf420695b9095e0f2c47c8c8303423d6c6de81811dcd35d680485a5070219b41e54d4fa09a41242278da08cdb4a4479d94da80fb54bc33681a118d233445f98ac5052201f46ba4aa393263b24acc87f513123adc7c3835d20620684534498986fa59443a047f5a3524c6c1dd441188224cd46a7827d1ef910467d489891ed10e96198805d0fea1042152cecf095e385caa4833d29fe42f41278a408007023c00185a12ce60e941bb83b3054a20e455042a5874a0cbc19a965500060a945518d8904923e8c8fa87032cf6250a6c4c003054a1684b399009074a2a8ca6d8c1186ee0e02551c05f1e06217699091f5095e54421d5c1f723e90e9615285a12ce60e9442e86b7075521761d28eb700060a942d096732012) (ReplayFast.packedGroup 6 0x3c0a1d2c2ef00860684b2a837d23ca16a461f833c85df010c0d08b4b0f0a0684021800305de0cd402f8ef31e050bbe02181a105de0cf4194800306ee1c1c380948a8623129c69642ef8f760e920d0c0431b76068212dc25b07010686334804306fa1142030c2450e0a584a021c2ef00c2010c1be81a10c5e1d4429985a88343018417781a100850abe29b95488343542499087050c1e14cc206833c80c3010ca6e807b075a010c030824100065954197824907b60ddc889833505de0ecc1be84a125261adc9908fa30e061bf43078943055e3d4c2ad83ab04b61b9c53e8d710622068458e8c472bf6304a188c5810a7e0c442c681870a910eae78f85c0855f3a6c2b64061a846010e177807b00c2102c299875100860b3ca36404380f60c6c1778061081614dc92f807b2a320ddc1be8381067a000c299929107661fd4aef8883024e267c29b833d0e0214cc1d683b3092a3f2c284851b0a8a56a4ae08d011d1e0abc1d5804316f60d0c74240439aa6343c6b48d9919e634bc671804325610eae7558ea51a52393474c8df7008603f477b87bc855f0eac2788d53095e0abc6bb406180c2096c1be8c10862335a4012831080c30df41778061066a125c2d4406180f60c6c03d811b05de59541be8e53252216a424f853500c20cf2177d655000610641f985bf0c6a0cbc1248241048a18bc31683db0ea20f2c2e1807b06ee444c8bb8335065e0eb41d9837d000629f42d685a1282226dc284870919c61fb4706890319c2569c0c682ef000215847348e6701ea135c68c463588320ddc00186b707bd16fe03d85bf2521093e612824f151116fe03d800306ee046ca5b849f0ad63d4cb2943df87be18ca1f9c3f300060ddc20c8635066a091403d917707660df42df932087e7000c1bb841907e618d61ef8634883301ec3488419063651b220cc37d06ee10641f986908f7b048c3e443f380f6046c19a800326ba0ddc8bb83b306fa2c7ca0894b707e60c6c2b58f530b411a461bb80030d221d0e6e2833c8d2301ec1be83770cd2102c29c92911541106620c83808cd30df41bb83f3070118de1ca80ab1e2116fe9ae94110b8610642d085ad9ea616b42b545a1849e2c0c5728b1d1dc24c8a2c7cb21164a2b9c593947115f114fe2c08c07187a31e47d58c7489e313c47ed44af9b3234a46878cf31a8212bc97244f1830e060472644518f7616a203dcb6100f50fcea6d845127aa23da1d5c0012ac637da188c311180d0b8e309844a84fb298c7028a6880f701ec19a837d06ee13c417183ab2166472c41c90b323963b34a0885a90f0a09f21d5c37d05c616a4a0884f100f60cd41bb83ab1dca54540938f5b1b7a3a348068fd7030e48ba1d5c07b065e595400183ab049209041edc60b08950eae1be82e309e201ec19a837707560eec11e87852abe1aec42186d912410eae97e87d5081650442d483bb222a44aca7f938107b50b8e17190b3239620e41d5807b05c642cc8e584f1066a000c3c293530e9e471a1d5c07b05c642cc8e58003066a0cbc3c28509216638948e5946d0a7d0b8e03d8003065e0b8c71284f12a290b8e278807b066a000c17183ab0d76543a1d5d3530e9e543a171c00300f60cbcb2a872b05c6577c92f894a85c701ec19a80030a120b8a13ec40b1e2a0ebc3ea8c8f13fa48b423e83ab07023ccc1f9827d148913c627890b3239615e635786ee875735941d58d0b1b2e2be453f814118290fce1f98f330af229b467d817d0b1a2d622bcc3ab1b2e2d62278c37d0af250442d4807b066a0cbc1bb800309e2092412292932556031486187110b1e0eec895938129fe36da2c7d0c3163e50442d483cb09d254441dd8171270215aca7f824f0bba432452944f18816276c77281271fae36f48068cf52099112e22584f1006915e62bc86b1252601ec19a8da712bd0d0e09083428b1b3a1c73d8e788b032d143de86ad16e115e603d832f066a59542bc86fd0b0232443d286b5139e52ec3778691178d160637e8dc28af301ec1bb83350af21ad4a8f8f9729761bbc06c8d448af351b424b44418c2639621efc7030e0a1bf46b5833c80f72d8403d42898b525044640407b86fa01ec19e870706520a242d483df2166563c8e584410a7f4df42a043df87be0eec03d837d051216a419e90bd088314cc24a85be87bf0df414485a900f60cf438382e38a820ddc1dd874f0dde273ca8894f885130ddc001807b067a1c04194870705120eec916856885131c04383912b0ad101eeb2a837d06ee000c198807b1d9a42cc8e582890b5214d40a989c707be142417143df937a09ca171c2e30e563cac4b28814851301ec85991cb112e0ddc91a8ecd075e0df4144941113265524136841107be39c41c2829f1c2e2d245a3858116890f7e2088a0b1b4238ec860904920723b548008fc300ca025c17781ed068a565c5ab8b5916c619a45ae428980f642cc8e58ecd2caa000c28489c702a60a244a1894907bb14ec3a786368513054c4e38003066259541bb89bd04e6350c144853905c71254a5a428986fa0ddc1c083df0b1e1634534407b86ee0eec03d9119108101ee1be807b0b52054c4e38535000614248f283bb066259543a88957088215e40938d430d420eec77f84950f7a3bfc12d8d4309d20a2451f8a6314ce299452e8a550b9e02ac1ee42899a860a2489380088513)))) (q (q (ReplayFast.packedGroup 6 0xc0c3e08e950542540c89388028f4b264c47694228a534c7c2948dc284df47c43d24235928608d418c422f845e250c070826e849f1ad41274a458ade244a51ace4f14cd26f688584649207240ca054961a3e226f247bc8f714d215f45cc493f95be2e240558b528f4b429c95d4761927e507a068c5d5034a0342200c96102a21e9420083ef0ec200d250bc5c70b8a2f4a3b6c0c127321db2505cbef072231924ffc057165127f62c88f1c93db3bd4a6b476d80ae1db247dc7d5138d005e001815111f617642878597002d27864d38b5516d61c644e7452991f6384c28791d3065e14a24e7cb691a9a2d9a20dc41b12c526fe93395908837106c87849bd995e5a0c19e48db8e320c8c9dd414b8b22052a259caf5072233aa18ac6bb01b60c5417f86d705b212cc375485191b632ea37ac70b0ece4c5c42886f50e2e1c642918c208b4339b42c485a112bd163e2c7839507262eda4dbcff9065e10424d8c29d26e6264a4d0c23907e5267e6188b0111d62a1a4cec0cd186a309c0748c1c93370c6c35d8003048a377c7388e930c7126660668dc918b526361388ee52c2925fe2c88e4892f71c2c1b4873517022e14451850328ad255e5488dcf1515254e1f08f38869b2cdc598834d149910760598337047a10724a4c5910af62a3a495cb17205124865f680ab194d00b639c88a3109e00b44908be917aa19ac6e749218d561ab4650491984820e3a402c18f0f5e201248ad47b0472240e2c88a7291ef16442bd8a6091eb39f452043039dd209cc181880291b70f8465348bd946a2e642b88b92906f046c27f438f92860e3a401cecd0775074e94980cc802f090412480170f820ffc0e945018e5614023fcc9c719191fd62e48b3e8fdf330c2e68b3e8fdb172457947c98e1e33646448ab88f7b172459d4755803a02f238ac1a724c11bce59e85cf19611b060558c528d7b1c3492045498a923342207c7030c32103c2a046b999ca382463942618b0a32fa01ec03d04c10fde1fb880e8d23168c66a466d8eee1a62334c6f307e5197e57185cd1771106e38a87190835194628585d102a2310a0dbc1b7279a1aa45db46438b92290231ac9e916691876adf85e31af918563688613239917e60a08b208b7f1ae427c83f92b4916b62e48a528b1b31a45628c371ba6331a220c72b0b2e266422040258b1a00940be86508b430fbc40744f189e227b46874581834e04ea2a4cc6905222fca28ec89b0b6e4d0c43b851c8a7f18643fc83a4896f1c7c3ab8de1118d12be25786a90d562f4a257cbe10d5a3262253c5f912fe25ea24fc5c324862c7a229cc632a562fb2228c6ab2d1d10662dd85c10e9e3c7c9c696ea881b1784665440b8e0a1c1c3aa83dc87e71c348a543df8d5e3a7434b43db8e0a0e9447f43cb93fe28442b88a22876b1c04383820513390eae64a83b4874b11cc94d436398ce0e445f842afa0b216ea155c2ab1f49096e5638585198101fe55e87ef1569010e6c88f4503023b1a004c3950722290a001c07f008626a4004804304b6567c17795990d3e0abc00142efa20e210a001c04304b6567c0a480030e5e0c9434f959900120bbc9d492111e6e0c462ab837085df096c001872f0d3e0c9402180092b62567c0a49599282216a49088f37137e19b2157c02b0495096e021800904b6210c18d84150846073c4a982152b410a26372823d0486113212dc0431352010c0048003055e0bbc12d8339029e3c0c48c828884b7002415787010e0e1f54177825b00050c161c8926329c10bbe02180091bf50abe0218009000652a419f833702921c1c380825b8e82388a127c98d05c507f6192823e8343197c6838b1080872d8402140e59d8240441a28fb48087010c00489190005010e004800300860c6c18f80e52b32567c34f83250e5e06842d48c8722e63a820d0c72f064a14246a4814d214e3cdc12580e30d6e389430684ff238d0396021831f0012039407688f501ca03b450b804281cb010c18d80a901ca002400181a1062e0c7c07890ad077216a4473856a8343000c18d831701520c7c07885a9068d0396021800901ca03b4859880281cb010c00480030a120c7c18d80a9062e03c407283390e0242b44d888e70ad90396021800906360c5c18f80a901e242b400180e503420ee4473856b055e14d4990825a8343010c18d8317063e02a407881fd040a35ea072c043063e544410c80432a220024401407b890a414a021c009076e0ef40fb80030432035403d85a90a12010cacc959f0d3e0c943978d49214e053429a86151286035c30e8843191d01ee00483b7077a07dc10c80d50006010cacc959f0d3e0c9439792c700f6425c0b6836301ca586203dc72f06e2088c321404380120edc11583bc8013010c86f8043135200241d9804300f6114c205875102a22682093ce8d18e236f2004c0431352010c03d84530816000c0d0815124be59541be837710861254151946d28760cf47a98701049e50049cc95a92b8224ac3768883060a049c6a1800916a62d441ad8b4c849f0ebc0ed8c7f273106860a8800310861254902940503b64b5c8e5407b808619a41be80030b521424976404380f60ecc1be83770006010c0d08b4b06220bbc86686bd28221d442d484b707be0cd412283cb26ea16b493b824e85df010c1be82ef074a1b0481b43a5808606841d2805f0f76) (q (ReplayFast.packedGroup 6 0x33435787510b860184335866517de32a465e8ac30d5a162c50593228b271c4c2c98e4300c2196c5c5919f1146197c51589e08cbf2d1c1b48b488cb701845c5815f169a0e444f04593a33e228c43980610e66164c15d89ed0c8d164e8cf88a30b26196c439865f17c631646908a2a8cbf3bd45d68fab1771196e8cf88a31b9e21cc32d8d2117b228ac627465b9dea0ca45db46518722315a2c9c0610a9e02a42c6858f0836467c454887f1416164c1c88bff123e0d8c31ac6af1349164e5d78fab1779163e35089a482eb0cc40ba44a18942394c06186ed0af238d22c6c73300591146b4884512d190d9e0b683668aff4fec592959d18a1159e5d4895f0b120f34672456583ea0daa276c5eb2a4a139c37544539b3e18ca205c2031af50f7635f82dc818b173c24c4061818a27341ee840b00c20312205c0c5067a000c77f8ddf1a4621021eec2672a110316062942284cf1c14307861100d90316acc80c50152000c20183f111fe0cf40a489432a110316acc80a90e6600b46918002805b00b40628266870f1aa43558baa86631aa43558b4684cf0cc420580cd0cd619945e283dd09da0e1c13388a108a513b6066870b2646224445184530c2a572a229c0030ff234d4561440b8e260cc48cf88a10ffe114c27684b30aca102c1ce8a2906461cac9eb88db06921b0c2ee8157049a15b4381865a8acb467c45188730aca33a42b38bb71b9e162c5354567872a26141f08b048acb1d248cf88a310e6000c2cb87f906f642a41ec858889db114c8cf88a310161c4c27690f10f4a1bec38990f10b86467c451880b073a46449eb81972a4113b696486a90d562edc5d5960b1f560a3c7f18bd888a7467c4508713178a0e1c87892c9069a09445d786ad183109461ce825086631c2c5e8845302be033413688b309da19742b28567066218545af43318e161d34408876f26461c4c1ce90ff06624ee22b3c0cd0c2a269a2b2c0030ff2269c4f38b5e89db1c2c3a688110ede22cc991871316d62d7456c839d2c4e43fc4f383318bba0cc2229c0030e8e170c2c98aff1e0a0f643fc84ed19150e1e744826713ce0882128d19f11421ffc451880b24064f5c26d87130cf23eac191960b06920a3c1288fe3070e1f9a1eec61517de0e1e3568ca8869b31343568bbc866315bc361854506460d241a5824d0c7e055c1c385670b162e3a136d04102e9057e389919f21e2228c0ba93cd0d522d1a062c02d018a0cc4136815f0e261cdc451834d07ba102c6e686631f561592205c4b31f560dea1eec84f00063b64a1084bb28460cf41ec813d20950d36389815f0e6e22a443f88a3005a0314198826d0e163b641818b1f112212cc587891f06f50cc6001872b0c16220c36d8ea106790c0e45f95011b2509b62c98bd102be000c389870b0e6e37344518ed90976508ca10833d07b204f472d858b1469057e76c80cc818b000c28483ff138e3c242cb87f907ba102c37e8302805b00b41368331018a068428b904f165e22e442a834d0e0a0c8438381a10a2e413c59788b910aa1d34408876f290226c44cf839d2c1646448bc93b90696163414781970bba1b0caf085bb07a61d3c0af869908a50d365888c5d18c623ac54b433184da00b482781a106621c345628c37198e27a46344331a7ba22cc45c886b0662279c31a8c31036e2a1a198cb11152e318c0dbc57d27f905d65a686ad170500b6062826d02ea00b41988713036e0d34328857f291a4eb4a47457f8afe2c7c6b6457f8cd633a41b4858e869b0cc42c98bd121e2194406643318ca24b22016c321005a06dc19885650b26198c8ca8fab0472197a198c713066233a442884b2866335b4878865d0afd06de5e282670ce64c8a016c7130e921d1c25783d30e72228c01686a920821aac0db897b17b20ca67d58baa805b1ce4455886b2d2200b481e93fd185500b6b48873911421ffc83a8747065200b40a0834c86532dac7e38b9482eb05d444180c482eb03141368003064e2604194817504e2125c19887130a5e1bd43a584b3178a2f441bd919504b2245411c8ead11ea05747d58bba8deb1c4c35c8c0f0df64f6c3d289e70cd650ba35cd0f11ada51ec33588f68a5f1a84695426d818a12ec00140c584da14bc37a8b2f0342006c062833d027a04a435c8003025204bc0958b2f0342006c0188ed92806200c1e984190b46177423287c909d2476a401d1a3213a47848cd80db1cb91bd6297826d00360cf437a89ad100521465e8837b09da46547d583e11be9200e00185a317f51bd676c80cd027a1c4c99094230b860f641e987351146213c2938ce928421bd2297c9c704db14bc19e826d10062cbc0d09617027a05d4a1286b9a09e1ae41e985170e9a21443b789b090a3094c2db8851198d26c655c8cbb183630a2401c26d067a14bc389813d02aa000c36d8651019a200c586859304ce4dc49d68dad15d1200e066873711464b248788ce9178a2f4474f858e8ca3184c7f1951f136109b619e852f0a16174432880030ea21abc6728033079a09b432a86df08c2468c0d482ae8c6b294c31a8b008f4b171c7f246b9980a2c4454b8c6918c62f0c6298b6f02ba08e40558de88a5f0cf4398852f0d7232d40018155009e168c23146b98e620cf429787a5000514be0a98b1901ae1ae21c2c4950a5e039a181c1531286000c1ff83850e12) (ReplayFast.packedGroup 6 0x59c0af85c3092a0cc20b3c24f002a0b5c127869d02ce2334127416784fa187c8cf8003049e0a9c0a5838702ce11041f18c9a8883467c455886b1146213c3df874708520a9c2c1861d07c62ab40a0820f0a4e070c2fe80fb082f46b496143e3915221fc30082650c91059e8cf88ab10d6228c42787bf0e8e29fc5408c150282440c0db820f037a19d429385e5038617f4092816725ce4b0a1c3caf916463eac582427da33e22ac43587af11461efc43987130e8e187c0018429002a093c1538733046e052c5698b8516fe18042c1862704fa0f8c0a0820f038606542fe80fb1dbe4b0a127c61f0296093c32e866b019a276c5c2424f8c3e052c1278015046e187c96483310ca2057a198c015046e40749fd424f8c3e276c0a58331049e0e1c00a82371b9a465430343878ba2164a198c015046e1d248ca8672849f2c7c0a5824f002a08dc8cf8dcd115222ac3558387095e1f7443f886b15ce25d44bc8bd90b06143412c861d0d9a46cc14680ff08a245442f29102849f2b4c6078b4706621d6a0a5c14b002a105c11e8243119a19ac127933b115621ac335865d019a1e1434e84e914ca2e3c2c68ada849f03343998b65117a123c1274417829619ac32e80cd082e276c4ec865a882f000c0a5866b181e197406686a90c9e1c6420b866b0cba033439993230d72110467e4417829619ac607866b019a1aa4399932316ca185445e414b8d3219a40a542d786361aec11e87852abe2ed416b414b8d76005435482370e26467c20b88a31156180c439886b27f618ac1f08d2b165a1e1455b84e9029519a624a85c30d52005411b919f1b9a465445188730c560f842e886690d3b1b44aaf46998d32005435482370e26105c30193fb161e373234cc4950b86005411b86a91b9a46544ed837a8cf72c8cace8c4e8ce72f641ca8b228ca3005411b87130ca2420c1ca860317b519b6184883a8cd32cac1c98c588cc724b47ef88708cbf11a4147869c8aeb1c5c2ba452587c21492328c713164a2b4c9d68ae68c9f2d7c30a8ffd16b50bfe35780eb05fe19b2303c5c91645163610795228aef04f4311450d8cc2372a283c5d11cc1123e192888288e30c946e24251840209421aac24506a90e9630c83a480e31434038444988e244121adc70713150d5e3869130869b1c746ee43278aee193a143c5d106b509461ab95b4827f1124143407783be1f8200ac01500c204fc1288327019a000c64280772abe1b445b2432780c219ac32e80cd2b321c2c607955f0d861b444d38adb170a2d7c354962684db141c652425d8af6164455f4251802a0944aaf8eff1e5e1b0c1809203072e474444b8dc684a3005418d86bb0dd23bfc79782990d861b4c349902d240617741cb91d10216225c44c833d0e0e170209fc01500c204fc0018251190a0aec03bc0770199094600a88cd002a03341fa806106363cbc77f955f2ba60a6c6d886c32a622d946a19079134e0e745ae413fab32467c455886b002a01841288b831832000c12e8c85027e1fe46548fab189909760308c191706467c45090751932160c12e8c4d1f563f1c5138ca919421774280425d80c2153c60c8b83233e228c405870b16423134ace839314523eacb0586c319520a3c33d96251955094612888cd0029094600a8251002a018477f82bb00ee097419e81d11085097677f86bb064e4aa476440778d76411477f8495255201dc70891d084a3018418d8f2f1dfe0a3cae980a71b62094413680610e921a9412e8b3884a33bfc6d880a71e5e574c147831b00c20944136c26d1a862b62136cf2f2ba60c6c030959b1a862daa128c0610e92097456c8afd04a22c2a12ec0610a9e467c451880b0f7e09b4b058c2304ba2a0a136c0610a9e1efc62b858312ae09760a0819d841e070a0afc66921e100b62e583e1295e0da200ad599005a00544ed80cc802b000c1368014827f2aac59081b71941005600a813f17160184389815f0cbe0e444e7413f802a2e2c0308b4d02be0e445b540158152000c016919f1146202c1a68651002a04fc60a8aa70b2206742e18c4904c609742888c96833b467c4518a2b189104fe8cf88a310e619444c286ab0e264eb411c87eb027e1d2c64e848f200a0af209fd19f1146194438993ad1456276c62d40158e2608e48cf88a310e626149d683e107c616342e2866303561c4c35590830c0e181437b919f115621ac451884f085218ec0308a2b0a4626d44dc89570c3a04fc3b1875f002a1ee441a882d033a11b421086730a0e312a339c5011e0216d47c746638e66162c263465181521ccca6b8651175a29c42c68bb9144e098c2ee850117bd194639994d70e260da45d58a6f0b1a2edc51382630bba14045ea434d815200b4030854f0cc60d3425786511b990d3601680a90cc6018415d854f0b1a19cc60c834d1b9a0e4462646738356467c451884f015200b403086ad1b9a0e44339850718bd19ce3958883066e0cf44aa8ba08cc7018415d8baf14ea16345de8a2704c617742808be8869b1d2496482510699197e0308175168e2d248cf88a30e260f841b485cb0c4615bca48813d0e85196e5a6865d169d09b60548c770b1900b61368733000602a463b802c8b271254964426d80c21c2c2c980cd0d5e1d442e1865b04da2d94991933b1146197c32e8b85169e36ac2ea8ada8cbf2d341c889a68cb7))) (q (ReplayFast.packedGroup 6 0x1cbc1d5433b86f21ca400189cb1252194c19d47e78bc2433c6d147c9878612144f193ab015d1ebe381870502751b8610785c90bf91b0604d928e8d07380c08e4663835e38ca0ebc1d7042e03c22d7c20f1bb1160610288e4893f1c7c1a494a121dd12661228060886f1b14351866287670e7439042e9873a1a0a13ac43701c9002e0b4800b1071081e5e186ad18a503965bd808080171adc00586b7040e18cc07282078d6e422c381860d286a1062072c6b7211605a40528fa300be09d4272847d0f5e34ac5e489eb119e126407281690d6e422c4ff81dd08524e6c9ba8ed1014a483424f820702b20ba2103c3b3040e05ac40942e99b0640547f38fad1c5a40441748039099a0a9224fd20d13fe377c214939b0c3e46bc2d1873306fa05646c18e2d0cee405a24ccddf122e43f437040e5814a1adc84581691f460f6402f82750d861ebc4d28d2b09ca11f424f92c10b5e2f244f58ddf119e204c25d88150f0a10a49cd82fb13fe11a490687f901ca48aca3f837d0412484c19c813d0b0212cc3f386c10f92149c4298857107e1f1424c81c30d5a2b823e4cafb1842070c3df933c8d831b0457d80ab17591b06293884f10ce548c24685b68b030e743f487c90b0202ac625848f189116065dd848f1771039690681dd273627fc9ba8ed107b208dc184873102d6081c2c08209076604f43fe8ec5073a0e843f4960f01ca1f843608b1081cb039499d84cd01f6228c3c5884f091a149c67493228ffb12cc3fe8afb18522eb460a870b10751ff6293885710aa1f14455933b16022ecc8df8c1e8ff315bc23247e99bda0d1470d47e7982e123c60a47e19ab22eca3e8c173122e05c23e4cb09091e2c1a13ac6b702d21b9a0d3ca4b091e29220b4c6b70fa24a4c76c80a50fc2069c13a872d0fce251c0b48129066a392c1b541698dfe18344b487c902d216023f3c6b72cd21f4213ad2931db2017c05283cd0c1a09d20d3c0a50d6e1f443068ed925260f3402f81a704eb205c40a41a78fc21adc3e8860d25263b643d782750482192c27e845509ba02944a381a72a3e1f9c90983bb0dc6546a3f3c56b2a7a1cc419a8744834f069c3e44275a226088c4be82748fc31adc3e892930c1a2774b3547d1a44e50149ff47c9aa3e2c5a3d7c5ab26411e962c391d08c1f3e8c307860d244e11823b1c6b71b811d66035809d09a245c23a3c1030fa115e62bc94b48e870fd4016473982a2567c01647198f1e1cb44ed46d5844a0a749ba95070daa1abc374469b8d760c6c16c8f2f20521a6c2518bb489371aa41f08e39046e1e14aaf8f2f1dfe13a4361828f014e5154865849a8df715c42f085c50a06368ca4188c51192213c435944513651bd611c8b628db729e41488a968da71cac6b546b98abe158485340f981f241f2359c7e919251a662158d5089af1e84411855109ae59d46b94183a9fe569c0c18d3f031234420c1d5a7030633e22e6ca3f0b9a297a33ec0db251919ee032806b1b0d19d645783bc865b1bfc19646739f62135c7dc466987ea480a1b3d0f900b609041b389088cb756641c282ee8ca7167487b43678e06183c39788f306ce00d22c3c5870dad194635b84f907f6387c691464f8c1a1ff21f4c6310c66017c1f445658aca0ee2324c3d90d790fb639683ec870b357cae442efab3e0dc417795990d3e092c6478229122d0dc6192872f06e205b4acf80030d3e321c1c285972502159a313c36b256a0ee230ecadf07262dba303c70d1a29109e3968fe31e6a194a19dc325067643e4213823d254d176e48090e7036d147638d871d172d144e2f0871d236a27cc8bc436f8e1a147219dc3250bb6144c19d87d529e2443c9c8836f01d605ca2edc325254e43e40a78149242253c2289ccdf084f109ca76851329e1109e1b7836d084e009a0b7c3a902de0daa2b2c5650a19164e52e83e114bd163e2ab92788b1b29e41078af28aff52243ac450da93a503a1fed50b055d02de1fe80b713f5131e1d489c2865b1c0c383832c8817542c205847289871c342e58952891f2c546d144738ba2142c157400980123b2c52043eda6ce04a4a78416787da059a220d63900450f8e3978325066e08f487c8edd190e19f4887837085af1ddc495426da9ea40641b641a58e06035c0d295ba82cf1acc2ed84c325a611cc144402d829600b431a80cc805b052c016856f2b5600b42b7873302ce005411b83d305ae2a043548719232a420c1f186470bfe08f4121895b1b8a112a0b3c00313fa2a040b38a28805b000c0a5802d143e32143898735114621cc2c785d90a163102016c14b0c6a187c0a590df002a08dc01687131e4e267413683878d762692136d19f114621cc3898f27193a187c9648625125a37344cc85ff070e50cc514402d8c3e052c86f8015046e06ac3898735114621cc4279101133a00b46068cb91baa316a016c02d04d90f8e2b7861f0e6600543ea83d30c8e1cac288948a86bb448c1ae415f8a22057a1c3cc6b07222fd2198d13b07710b5e3998591098d09f635589a0849f17246e641678d864d1a05cc0b907fa27ea0a5cb610295057e3fe93510d86528a0a5c61f0296093c0af865d0cd6033434e8b8482bf059c00a823702be1d2430f814b0e1a1c4c8cf90831146180c2bf4167849e005411b815f0e9246543a5861f02961c348cf88a30d3a19ea0afc015046e) (q (ReplayFast.packedGroup 6 0x386c08b846b1f661a5407c86ec8d2b11ac7d980d901b603740418fb50be23cc446c8e1b012e04446ad8065022e3e9c08d8695054e0acc1568f631f4238047de85e51aad1a5606c80db01ba020c7da85f11e62236470d81111ab6133408d80f3235a2252235c0831f6a17c479881171f4e036406d80dd11b2386c0888d5b099a0f1c24186951be21dfc40c846a8d2b020c7da8483023603cc06d82a705660ab47b18fa1262a19e4b4040f9822e3e9c0888d5b012e01ac0418fb5099a046c07980dd01b2035423f84890d2a35c47d78fa1079a0b8423e867901f21f8c8ba87e5230a470470a803d03d63ab402f8f0702621f4207cc2ad05c201ac14a915b04363d8c4a386b901f207ac0f78f0702623ab235cd1850d011a5623f848921ae0f347d7468b807201cc104811b01063ed406c80d522de46147a3924f1ace061c2bf8fb71cd604a401385450e5e155c82b83bf13064a9a01ecd5b1af200f47b146819efe3cb232dc6811f65163e79884ed8be23ee208ec7531f59046e21480831f6a16947d8842b021f544c7d740838236043c08a8fa71c36356c041811d1efe3fda08ec11509aa0472185c43b1f6104761858fbd021e046479884ed03ca078c0ef81e11f723eb47838ead023a4b52276c58f06163ef408a810f1c360464798811b1f4e03cc276865b0eea1e048c28d5b00ca25dc3498fa120fa363c3398681835e08ca32dc11b022a3d840418a5a89db3ecc7d8858f1f6e1dcc411918506163ef408a8d5b00ca043c70d811b1f4e036426895832bd203e42a285470c763e847dc8e350d1613b22c7c1191e620c2c7de855d01e6043c70d80830b1e39ac3bc87cd01b2084c0d581af0de23c1a2c7c7790f9a06d4109455d83ca078c0f08fb91f5a3ab42ad8f9e846716d47834083822a356c032810f1c3600e404b81191e62046c7d380d901aa06346b381870afe3edc7358027025215142ad8fb10ce63ee40f2855d01061dcc8c288231a2603e493f841f1f5a3e847d783bf0b1e08cc02e80348abb045426acd5b1f6210d621e8fba810703cc7bf8082861704546ad810f1c3600e408c8f3101e615741858fb7086a3ee44b884d50102136e6b381870ab63a8c73544d59f62136421a8fb902363e9c17381151ab601940878e1b012e046479880f30ee6135443681df1e0d10d62ae8faf02363e9c08a8d5b00ca043c70d81191e62136c0f28e21230a4b8c7dd430b8aba3ebc08d8fa705ce04546ad8065021e386c01c809702323cc40798447249e1dcc1858fb909b60794436430b81e6046c08a810f1c360464798855d1f5e356c01c8447249e0c2c3ba8781031a3e9c06d84d51e0e06bc21a8d8f015a27bc7d98fa1054e39ac98a805b0d2a1a343188da489ab1dd43c087730aba3ebc08d8fa705ce04546ad8065021e386c01c809702323cc407984d51a2621b47d681e11d5a04c432d84850ca5196eaf580ae89ab1354329c5b51f650c2e3bd87fb1f4e0b9c185455d82363e9c17381151ab601940878e1b0072025c08c8f3101e63ec426c855d1f6e10ec92787730ef6344c43687fb1f5a07940ef81e11f723c1c756865306173d8c1598d790615194e09880d5253a542c397835f0d72252a2aecfb109b2046c7d382e7022a356c032810f1c3600e404b81191e6203cc06c855d0ca638848c28f7f1afe41546b380271cd5194e08c8f3103ca2f2c7dc455d82323cc42ae81e503c23ee42fdc55b1d5915767d884d902363e9c17381151ab601940878e1b0072025c08c8f3101e6036406a8e2110da46143f985fb1afe41546b3857f0e8e39ac2ab855d02da3d8c8538333129517ee08a8d5b02363dfc7d3457f9e62356c6b381870fae39aa2a7d1b12c150dce32985fb0e660dcc2e193210a9e00b41fa857f114621cc24a8b8b2c3632722fdc5fb16c238a22fdc5c30ca64c841be89291a42272c6048373054e0344501817317160cec2fd898d04b217142e396411d52325a329d0df18110dce1b98f6d142e170c421457fa33e38a2206c2032a490eae7ac8dd713810dce60490df142d096e479837284ab095463642478006091c4cd425584b6095435f83ab13361d421d5c25b06aa095612d8255119a330212ac25b07561ad42e28ccf0e1a095461c8079134a32c459e86a90726589c45986c3101238fc34d43ab8afe0eac6608cd3199e096c35d840d101a231c3298393134a2cf2329c25518720e7438f96652c1515fe1d58cc1199e334c12d840d11120994340440d84b61aec43a90e3134a32c4379849a8757233412dc25b16c232c212dc3ab04b62cf42e48bf7072a1ab40558003158e083c4ee8ccf0e1a181c3a688670f8a06dc0e18ccb027a165c4af43ab99821c3c12d8b3d0b922fdc1ca8ac70282083c5b08cb10d5a4a8a1b8c8b90282083c87a425b97ee095461c80030c6a334c636896d073a097c6608811149e232c206857e820f000c0a88a4f020d09561d58cc10b8a096cacc83712b3e05241bb8255147217543a886a11ba2332c6ca865a875722741b8cb61196256641d58245199e1aa43868377000631b459e83931472108c1c283a9074e2c5c81486c306e2230466543abab3208dcacf813d06ee2d843798cb118da2cf41c98bf72c2e02ac66b80ab0d5a1d3441d87c5061243ec0e143798c1a3674001426da0320c94acf83772b320894160826d29ea) (ReplayFast.packedGroup 6 0x3e9c7bc8e7701621e0c0099578822304447d84113835606c42a68f0682231224022803d1e620f0425f83e7011e206c49a88231f7205942a8854502173d547564083899e13347de89351f7100f6006803d1ab6020c756817b23c239aa084c00d213503662448788810700f46ad800d010639ac0c480d91f6d03e600680d9a52e47147dc80d908b6009a079d1831c3503660068090810700f46ad800d112500f603982091ace42b406c8073041206347db846b0ce600f47dc81e5030e39ac6b3812901fa01942bf81730e5e15142ab94bd01e6386c04f80551286027c7d88337214e3dac92e82cd12963e847d38faf12e2020c83e40f3825205cca5e85570e5e3c1c7dc80fd007206bc19b8021214e260c4a583d51f5e1f247d940d980e608240c68fb708d619cc01e81871cd6359c09480fd03f637cc70d96e12a16155c7a9812900e600e42a2872f01423ec419b90a700b636544a5925d1f5e25c41538d3d24fd00f6192803c810745bc93f406f812e0a7445d82a71f7a02b4179914e807b00f470d8073041206347db846b1f7207940c38e6b1ace03f42bf92491ea656e406f80eb1e0e15147d88673035e01bc214800280df3c1c7d680831f5e017419988ff1ec60efc1e6806f083e3ecc7d088250f4e20ccb7c40839f5a00e404b8fb900ca1f2493f8fb322de5b748b88fa105ca0bcc7d3958b1f7900f6382870100e608240c68fb708d63ee40f281871cd6359c09480fd00ca003402a803d040207ec78383252b72020c05f83331d424d5429b8597214225c41c040838ce63ec42a280991f5a015404f81ab03a2020c1188035077e036420f916f22e20b941798fa725823ef206cc00d085216944b884b12891020e7d880991f420bac7f496dd0f260044007916f0fca0a4c20f82a70b4a48144b8403d864a15fa013c5f11f69003607c8bcb01063ed42a2800d1f5e009c01e8d5b2c661dcc03bc82302ca3ec2013c027007b3ec40068faf0212386c02280831f6a12242a28165104a20cc3c08112804f00347d780831f6a3ec4013855b1f6e1f3c0858e1a804f00347d780831f6a3ec406e80d901b6359c46c8e1b09121a3a006c0831f6a00342658fb0801b151401380831f6a00340798fb70ab63ec475681111c6e356c01e8eed1e6242bc03b41119c6e009c6ad846b02fa39ac096805d0a6e085c0aa40f3801a15bc01387010e0e15a401387010e0e0d7c099948a80ef38647838217217900362a2811b01ba036c06a8fad0216386c03b8f310222239c6ad8fa705ca00347db80f303d23c1c7d882271e8e1dcc41195830ca5089e0c592c71cd503ce6ad803900ca025c013811b01e621b48f387731af23d1c0c583331cd500367d680d501ba036c03b8f3111ce3e9c172810b1c3604446ad803900ca025c2a28027023603cc2ad8fb11d5a07b4006879523ce05f44168d791cd6560c113812d128e3eca03bc0771ab61a0c0d9ce371f6d01de04180771f69045e96a8eac8217020c7da81090216356c7988077807a17cc7db403d89b63ec2013c0771f6e009c70d810b0d063cc2013c0771f6e020c7da80271f5e00f43e78fb0807b009c7d781b301aa037407c80db0d163cc44738fa70ab2356c03b8fb70236020c7da8f4727661dcc3be82a705660ab440c884b1ec63e848f193151f7a19e43498f6f1f65009e0d980d501ba03e406d868b1e62239c7d385591ab601dc7db811b01063ed40138f4727661df415382b3055a212c7b18fa123c64c547de8693022e13247d940278366035406e80f901b61a2c79888e70ab2356c03b8fb701063ed406c8185031639ac01381290ac2157c8f88983007a3ec20d9c0d501ba03e406d868b1e62239c7d385591ab6025c03285dd0236020c7da80f319b611fc241848b091a12247d98faf079a57042da86791e0e1a247de84cf05ce1a547a38773106221b436781e90e3645e415a81b311611a562ac8d5b00ee3edc06a8185031639ac02e86950252035a344c47f01f2020c7da84831f6612247d795c10b561a243a8469581b2035402e81290fa11a2e03b8fb70d07020c32dc5f31f69156603b8fb701063ed408885f31e61044e0848e1b0222196c798407781f23ec434a8e1b0ab21a2c7d7808302261bb40418fb509120f04265806b023601dc78385b51f66414c2a28bca80ef01140418fb50912044479881131f4e046c07981af1e9a01dc3c482e5023e048c28d8fad1cd61a0c02781548d1738dc2acc6951c36020c7da8fb1099603e406e80db01aa356c3458f3111ce3e9c2ac81168d1f03740418fb501e61a64424916f1f1615140b2403d9f4e3d8c01e91b71ced156606a80dd01f2036c7d886950d163cc44738fa71ab6386c08d86b908fe03e434a8e1b01063ed42418fb309123ebc2da8f072b8216cc06a80dd01b63ec43458f3111ce3e9c265806b1f1615642ad87091d5a1a3c0f38e211f791a2e70d8d5b00720824345846b0f061f2c41a80831f6a03cc32d84831f6616d478381af03be084a32dc0f3015e3ddc32d46f38996122427a469581f2046c084810d0216356c7d3846b0d2a3ac47dd469581063ed407c8fb10212356c0858f3109b604347d380dd0ef61fec7b08f71257a3eb226dc5450ab6227c756446b9e62136c6ad41178236020c7da80f323ba1a0207ccfb101b2036c06e80831f6a3ee42f88f3111b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc02e95110cfa13fc4a884e1073e3eec3a28655011e033412a411b881a3ee206fc43b007901ee70c8f0680df10ec2a5803da3d23d1a009cabd15ae2b02003c03d1e6201bc6ad8013030a07d47db818b1cd648d409491d5007a3cc40378d5b00263edc0c58e6b001a06140fa8219038a073491a80071f6a0e9c4a892228027004c70d806f1ab603d40328097000e3ed401e8f31001a01ec10c909303ba07dc0fa8fb91f5a3ab4001842908aa3ec43398faf0aa20f0420f916f22e20bcc1728fbd01171b8c7d3407b80de356c7dd807b087a3ec203dc07b0356022c06f4111a5223e9a06fcfbd1f76008403780071f6a00f47988655011e2de47b083b11f5a1d4c7dc831711a5022e0098e1b00de356c01c80f5000e3ed401e8f310dc613847d391cb0d0211fc94f407b8026386c0378d5b0072001c7da803d1e6200342148455004213dc03d86e300963e9c7b08fad05ca53341538083855a0acc7d086d51ec501ee0038fb509f23ebc7d88fbb085206ac0098e1b00de356c01c80f5007a3cc47de808f09b23794412882b105a1e04431877d015e02b43408f2d090a0a9c7d38d471f660ec436a860f1f5a0bac64786cf0cf2489a037c0071f6a4afc01e8f3100de442c735406f9f6e00f4798817f1d5a427c2ea80071f6a424409e803d1e623edc0bf8ead213e3b4c7d780131c3607647a9950b21ee1514a088511085227447d885b500f63eca009c0071f6a01bc25a803d1e624aa4009406f807a3cc400981cb1cd6073c0038fb5001a022c6ad803b1f6201bc27f84dd09c24a447d98fbd1f763e9c31e8e4480df00f47988013039e072c735808b1ab605f4756818b1f6e001c7da806f1f7207d404f8083026e0ec408e8fbc8107001c7da803d1e62004c0e58e6b0116356c0c58fb71f6211547d783c11f7610a40e7817d1d5a01bc33981c71e0e020c0fa803b0132048c04f8fa71ec203fc6b091e71fc20b7c49e808e8117357ca9d4013807a3cc400682192306356c03280071f6a3b3c7d7803d1e6207740f981f903ee07d47838fb91f5a3ab404c817d1cd64a6444b8fa708fe128c07f82e51f660f0c269878d13c5001e0039183007a3cc40068013043207d475681f7000e356c0be8e6b08464532009cfb1099601ac00384e9007a3cc40d581cb038e073c7358f070246004c6ad85a502fa062c7568fb703ea020c0178faf0782022c06f841f0a8a05dc19685650a82168a06fc82501631ed40cd408b80760ec412885451ec22572037c1f500dd020e01e8f3103ea07ac7dc806fa38a156c09a83fc805f356c080875100b2003416984b91ec64e647f782cb1f4e35e4aed8fa08027460c003ce1b007a3cc400381f303f23ee47d8811109d216940178ead0aa2022c7d980131f5e356c0c2817d1cd614dc02e81f71f5a02c406f808301da03ec037811b039a4b0208dcfad1e0e055466f8edd025e5bac45d86791d7a3e82088c0131f5e04260068ea68117120c8294007805e3ab40588e1b007a3cc40038fb7030a05fc6ad8e6b01163eec214810907623eb2084cfb10a96008403380fb012e07b42f68fb9126a3ef4047957b22de24ba037c7531f79001e058803d1e6200bc756800d00263ebc71b8d5b02fa39ac1d88fad03da019c70d80fb043206ac0e28a371e0e04940378fb9099a001c7f48fb31f421a3417a82c5054101be07d8097001a3ec42658fe91f420bd44c782a91f7a3ecc179914f268900be058802f0212044427485a5007a3cc495a8e6b1c36542c78381b103ea05cc0148083008205dc0068fbb07ea01bc7d9811b011e19543594109807a3cc40fa817300360422088c429007a3cc401792b51cd6386ca858f07036202c40fa81730052020c0208177001a3eec1fa806f1f66046c047865504aa0ec4286406f89060242017ce1b007a3cc40fa81110fae39ac0208f531e0e06c405881710052020c00d854501f613a40068fb100d600bc7d98925085202342d2402f807a3cc40fa87d71cd601047a98f07036205c408f802f07623eb40f48fe91f420bd403741118222567a08dc2fb09ca484a088c0131f5e02c401e8f31004204441e783d129c5044602e83b104b502c600680131f5e3a9c6ad80b1089e3eea058c0b10356386c00680131f5e3a9c6ad80391f4e04447b18d79243a46dcb644111816206ac70d800d00263ebc7538d5b1f4e017c08d8fb3014a0f3434087750f02363c0888fa0823702c40d58e1b001a004c7d78ea71ab600e424184c901210446112844c81633eec00680131f5e3a9c6ad8fa71c3603ec01e8f31279202c4227868115a21dec3be87fb1096424c7dc84cd09ea02ac18940b188523e9c70d809709d200f4798800d1ab64f2401c90930ce608640ee81f7054a0b947d6409181f646b40574013801a004c21484430122356a009ce1b09120f64274803d1e62004c058811b0762044208dc03d1e62020c24480fb02360a9c20b411b807a3cc4041848901f6046c0d591ad1f25046e01e8f310106356c24480fb09ea212442591851e5a00f479883b11f5a356c032809723f607743ca82eb0daa3e1a088cfad0142028c0528f071f4212f41c189ba8163004c6ad8fa71c361ae42448783106a212444a8e771f320a9c1568f631f7a3e841128e0106020a7c7d9867904d5004e70d8489008a042400c801b00a23d8c7dd86210222) (q (ReplayFast.packedGroup 6 0x1546ad8fb11db63edc00688931d5a152c06580f71cea3cc441481c5215e01ea02acf4701ea4a7a009c039007a016c02e8faf023a004c00380551e620734041910b08c5020e9488edb0c1e3d8406f40559f7600e402a8e1b00b606ac02e8faf023a10a40038fb10782046c7db8edb1ab63d1c4588773054e208c8848fbd0dc6020c7d3411b80ba047401e805b001a3ec40d580070ade118c3a288931d5a152c0f0811b0ad616d47838e190f461ed49c9411b80260f4a02ac03900aa3cf47df875080b700f401c800d00b6128c420405b801a046c70d805b023a001c039805d1f5e00e401e801309f2183c06fc59314c5016e08e8429000e3d1c3b98fbb104601cc01c805d1f5e3d843718fbd009f37947d8403d80ba3ebc08e8429002600347d9803d0252224c6ad8fbb009e055402a805b01be386a027c05d1f5e003401e88931ab600fc7d9811d0852001c0d5804f1c363d1c07a8485253d013e01e804f1f6e04a48e280391e7a07242de404f801a00f4449805d0ade118c08e403d9d5a3ecc02e8faf023a10a47dd803d1f6e058402a804f00b6386c6ad80df9ec63e1c3108f66807b01747d78039023a10a40038edb1ab63ec426880df007a560c2188e1b10523d847c390af02d245da06fc039023a3ec476d8d5b00ce01747d784290a8a15447dc84df01be06ac0b88f8b1e6105c601f95f281bf00e408e8fb109a201747d78edb1ab600fc7dd809d0852003406f8773104657a40478f9f1f5a424c7988d130115058675681610a963ec20b0cead1f6601747d7811d0852001c7d89583104a20a43c090af1c323c1c0b081ab038a07247988e1b008a03dc6814161800e04742148fb12b0620a48578e191e0e004c26040df9ab6001c0428f471ec23e1c8bb8e1a80bb00e408e84290026001c02e845508ae3edc6ad8fb102c23ab42a580df1f6600f4ac18e1b10523b3c8578169839201ea06fcd5b1f623edc756854b01be3eeca0283cd09ba104c0b4874502660d1c1e941618072008402e8013001a04a40b09405093a0f3426e80d7082605a417f92a482c3047401c802102c23cc47d884571ab611547db8429000e3ecc0b881fb02f607242f78e1b1f7200f40bfc4df277d05ee0fd80071d9e386c01e85450a8e54947dc4171801a047401c802102c23cc478381df1f623ecc26884571ab603f422a8fb70852001c2f78fb909be080c07882df277e209a0b0c129246a4ad43978325254e47c42888982807300e47db811d1f6a17cc4de8f30825f208c3d0841f00220582092cfb7010f17b47da40379ab6001c0069185006d00e67da800d0072046c0438f31024a3ebc08e8171025e386a0b8c0072c661df4425810508521bcc7d8412f80263ae476e80071f5e58cc3bd87fb020a003402a93f711fe0a9c78783371ed645dc7d095ef1f4d049600380871f5e00340d58f731c3607240e8813e810f3cc409280871d5a04a48e284ec810f047422c8d5b020a10a4003800d025e1de401bcf47010e386c7b08f8705a600da097c1ab0f9a3e72092c11d08b2017479881050852004c00681550982047c09781291e0e39bc09287b9033606bc70d92f509524bda092cd5b000e00343bc8f47010e386c7b08f8727ee0b4401b40399f6a04742148013000e00340928faf00ba11646ad8fb10072424c0aa90971f72047c7568551078a35ca01cc0211f6a356c08080070356072c70d80391e8e1dd43c080af268a11fc7d983cd0d0e37e2092c1252216356a092c007001a019408096330ee61e843d98171212608647dc81dd03ea07cc0fb84cd1d5a3c1c7d68125228a43141cc819e82e3001c0d581cb02e10476009943d023905c67b98e1a827f1f6c3a84135a2723eea08ec11d002616a208ecfb7002650449d48fb700262ac2084c4350079037e00384b1093a386c06f8fb2818317b47dc40138026000a011c165008a122422040138046004c23280230026042422e402380263ed428d800d0a6e3ebc060847f0046046e8f08d5a80470444003803f2c661dd440e80231f6104462158fb0818314dc7d780131f6a146c00380c108523ec41e0811b023a356c01f81112c65047600691e0823714dc7d78429001a122470d889700aa210479881ab03923c1c08d909b1ab5046e0ef8007007e461a060cfb10a6e3ebc29a80131f6a10ac0604111a34a1dd2060c007001a2a642448e1b00aa210c0604013800604442c480130a5614d42cb81351df5004e0888faf0f76146c003800d09ba13fc08d8fb71db6165c2ce8d5b0c1e3eec7d883c1027e3d8c08e92270c96004c02d852b08163ab42a88fb91f164af41b58731082a497208ec11b1f6e3b6c00381110f76003426e84ff1f76183c2ce859708d211ec06689bf155e2b242e38ac10b3a13a42f087e7225a1b0c32a8254823704442b785888223003429b8fb71f620474214845707fe3eec088940509ba1d1408d813301d605c47dc8d7b113205de2f78f3082e307746ad8fb7000e16d478381f9040617a47988ead01fa049455d8ac10cd63a5a099c67900423ec400680f10eee0b7c7de808f09b2591208dc5450a96151c08d8eac822304747dd84571ab610a43dd8fb10a6e3edc29c85311f6604cc7dc81110a8a04d650295248223001cac1882d0efa3ac40884133800e151c2f780df1e62225c70d412d90c2165208ec7bb001a) (ReplayFast.packedGroup 6 0x3fc07e8fb51f4e3cc425189ff1f6210ec01e81cf252100f62a380131cd6001c76780151f5e147c0968f24803f357c0098e6b1f6e008c70d801f09523ebc28f804909463ed421f847f00a63c1c0918007001a00f405e81ab24aa1e7c41083eb0c3e4b1400980231c36007c2548faf001a39ac0298f07024611fc2518fb5007a02f40d580071f6e4954024843f0a3e1e7c41083e5077e0294372403d802639ac7db8007009a017200fc0131cd6014c78381230046386c7db8007001a02347d7801f018654ec0d58d5b24aa27bc3cb80c724dd007e0098e6b011a3ebc02480531e0e048c04c80231c363edc00682a7007a007c0268057286a356c7b1867900ca111c45a8f3105520b7c14c8fa1043e0a543f1875f07823ec201ec08d1f5e008c70d800d017e06ac01e8f310183073c421403d802639ac7db80531e0e048c00392550f3617cc7da803d0406032a046c0230106386a029c18d00a60492043cd5b0202017a029c5b10046386c25180531086394a029c0231c3616d47dc8fb7038e05da011c0231e62024c7dc823300463cc40498fb9002639ac0da80911f6e032c101803d0f36037a01ec7cb028d008e7db80a5000e008c6ad8fb108763d1c029803d1e0d014e2348023010e0632011c01300463ebc08d80c080473ec47db813300a63ab42a580131cd6147c216802301b1014e7db80131cd6001c00681f5011a006c02981731f5e4d7454d41339f6e004c735800708520304274811b1f5e3eec28f80d91d5a427c3a28ed315720fd4066802d25262aca06ccfb10782004c735851f041201040038cdb0242152c06c81331cea033c1a141338a3e0104412881d22660f9492a85c7092206e487240d99e5242c479240c19f6e004c7358fb5012206c478385b50181024e2f78fb6810f356c07a805f9f6e3ecc04385dd1f6e004c7358d5b0076001c00684dd06c213fc21480810ee6208c3d08f291d5a017ca028fb10ce63eec2a38133084a0774100808f104e3eb434982ea80bf3edc7d78f251f61004604880450122004c7358041000e01547a388b108fe1dcc3ba88232266024c008926d1e0d00467d38021002639ac003805f0dc63ef406c8fb1045a0efc0088d4b2d0503667de957d280a3ecc7d883c70459017e7d382a700be004c73580071b4a0b04112862f0c5a050c0098e6b023e048448d8ead0d2e07ec09b4093854e017c0098e6b0082001c1568fa11b4a0894317862d028622b4151811f12361a5a048cfb501f6004c7358041000e024c7db80911f5e10fc28f8f9301b21e0c00881448123024c7db8fb501f6004c7358041014e001c7d884330996024423f84831f6602942f98f3102d216ac2da85b31e0e14f40c48d5b007a09d20c4c3cd2102002c85c41699f6a03047db40939f623ed40098e6b0082132c0498faf091210ac048409382d2003422c809282d33ed40098e6b0082001c6ad8f731f5e16947a380550ee6120c3d98fb3014a01a47d881691f7216d47838f21007a3cc20b4c0070be2135c7988ead1eaa04c40b44083801a12a497a80a5079a0a249cc40698a8a0294003800d012e0624214845908aa3ec46ad867b1f6a3eec0808f4709961dcc411841f084a0044047808309ca3ab42ad8fb90be23cc40349212831306247da84dd0317127408b91cb1e6106260c4818b1ab5062607d81891f62132c0098e6b008215140038eed01021ee43b98823083e00440418ead0ab63ee42f88f3103323c1c0f58e26833315147d8818901f6001c0098e6b0082020426587731046107c00880831d5a07ec2ad8fb900d6025c052800d03321394078806980960b7c0348fac83333ec42658007002639ac02080fb01021dcc03580971f7a06647d682f300d1066600380131cd6010407d8081230a0ec47d385e51c41020e0038eed215e38646b98082831b16d47dc418b801a024a0c4c4e91f6210cc0d985a4807b004c73581b1024600f20bdc0131cd63c1c0d88d5b0246001c4b88f47007b1dcc3ba87b30f02066c0098e6b036200340f581e91f723eb4271862911be00f20b4c4891f5e03ec0098e6b1e0e06c40918041000e00342778ea70f32356a0b0c00d296e559208ec0131cd604840da8041000e4964aa5411789ba003408b81611ab5045e0b48fb1002639ac003807302f61dcc3bc88230f9a04740d581b51c363b3c2da89711f72135c08b411d800e06247d78fbb1bca3ef4371855d0239062626e800d06c905ee07e80131cd600ec7d88007086a02020b4c1691ab6004c7358f0709ba003427f8429116905a626e800d02c3116c27f40df802639ac0d68123000e3edc06f92551ab6046c7d74147801a254426e80131cd61edc0cc81471f4e23a417c8d62828f077c00380ae823b02bc7d3411b879a014c22b87d881bf004c7358fb1087622d2065c1df002639ac0918ead0196356c07e85730f6e066a065c0131d5a39ac091800721223ebc92a87970f4258047d840af8206084a03dcf252882495202ecd5b2c661dd4899814680b711147dd403f807e493a022d0911ab500f67d08d8f1f4d00e68488fae8027001c006811d085200e402e8faf007a016c0d5801308fe128c70d804500aa356c76d88931f6e3ec4756854b00f602bc3c1877f22b2135c70c808384663ee203dc11d0072001c214805b0356004c23f803d0946386c02e8faf008a))) (q (ReplayFast.packedGroup 6 0x3ec2007c01f1f6e003c1858d5b002200dc0298e1a8023007c7db800f0616356c01c801f1f6e016c007c00f1f7a00447d681e3003e3edc7dc801b1f6602740098e6b001a00f46ad803b01fa493c02a877905ca0bac3e68fa7131e01040ff8e1b0be63c1c1618fb5035a27bc9028fae807b003c7de80111f5a007c7db8fb900363ecc0098e6b001a013c01f806905ca0bac7d3898f241a07fc7b18f07024606b401e90911f763ebc31083c31a660d44410879e809f0414081804e80d33ee40078fbd09ce00447d681e3003e3edc00d8fb3013a004c735800d0f2621b43fd87c70082386c04f804d00d206ac0d680bd1e0e0a9c0ff80f105f60c3c7d3406983c6006c7d9809d10da1f1c00380af0be6013e7d386e31f6901060f180131cd6001c0da8037015e022a007c0111f5a078c00f8fb700363ecc04e80131cd60bcc0078faf009e386c02080f7006e01a4022805580ca0152034c01f1f6e01a41858d5a80d310a4007810e809f007c7db804f061601a2027c0111f5a0bcc0f1801f1f6e006c7d9809d002639ac0278d5b00ca00ec07e8055a23a493a027c00f1f5e007c7db8fb9001a17cc7da84df0962115c27f400f801e00fe0358fb0801f006c7d9809d003e3edc0088fad03c60bcc01f8d5b002639ac00780531c3603dc242963f2381003e00f8fb700223eb400780f70206386c7d38fbb00aa206c411804e80ab006c7d983c3002639ac28f804906a20f94310847f13fe3d8a007c01b1f6602740f182f3007e356c1e180131cd6147c024800722e2470497d879b103e45d43e383e508fe121470d804d1b6254ec0d582a7015e49547d3800f2706459c7d0403f80ca111c07e911d007d004600f8fb71f72006c7d980131cd60034102803d09be23947d080111f5e012428f83c300aa356c223803f0ee61dd440c881d07ca121470d809f11a2230c7de4055802639ac00f8fb700223ebc28f8fb900363ecc003800d00aa3ef470188d11c3602842428cf702463c1a02ac0111f720814006803d09be23947d082ed00363ecc33f8faf1f763ec46f2863d2795004601e8045003e3edc18580fd002639ac01d8fb9040a003401e84df11ca007c7db924f0eea1e0402a8e1b036a02b479180111f7501563ba91330ee61f7c0098e6b0076081400684df11ca3e8400d8fb3000e027c9028ecf11a20a9c0d58fbd22ce003c0a1403d803e196c7db401f9f72007c0014037802639ac0da8090804703dc07e8e831c35007e00f842900363ecc7d883c709a201ac0098e6b000e003422a84591f6a356c7dd81050076020401080370ee6208c210808f11a23eb40f196dd1f42263c0ff82031e0e3ab40d695f2803f10a400d8fb31f621344035809d002639ac003800d1f5e007c26f845b1ab63eec07e92df2272008404787730aba21b416f80f103fe080c7838ead035a05c200fcfaf00363ecc7da8481020a3ec434c8847106634ea00dc03d1c36006c79880131cd606d404880231f5e012400f8007022e11fc95f8d5b12e20152034cd5b00a710a46f3403d9f62006c798803d09463ed40098e6b00463ebc00380771e0e026409181df035a020c042806900a6029400682df01e208147d682f305d60b947de8fa70d260b0c3aa829e810b004c00d8077007a12ac0ea4083899601ac08280490f3901de2da8069807a128c7da801b0b1d014e01e84a31f6a006c79884e309d900f601e8d5b1b6201a400d80130b6a17540ea403d807a3ed4029806900363cc40098e6b0b6a22d4783406980363cc401e84ed1f69017e07c8eac80a7008c0888fae807b006c7988117003d006e0098e6b00463ebc024801f000e003402f8e1b0036137425191cb1f6210a422d806b1ab63eec01e80eb05be01a47de8655011e379426c81bb25be031c02940698946137405286df0eee4aa4935847c80a7356c003916f105a45c43be80ff010a3e9c4ff8d46807b006c26e805f1c36128c8e584291f62008c7d780a5002639ac003800d055224dc9098fb90ce63c1c75685510246014c6b9401b9f6a3ec400380231f5e01a46ad96330efa212c8c2810100ca01dc02f8e1b01063ab47aa803d03ea006c7838099010e07ac7dc84e31f15021e26580231f5e0294006917105be03c42728fbd0d820b9c7d086991f4e11fc9c14083899601dc041800700463ebc0348d5b2c661dcc3d09185020201940068d731f7216d41548f0705be02640f391708107004c735811f0242042a03bc0231f5e001c03b87732c6601a46ad40778a8a008c03b8fae80d303cc02fc01f002639ac02f92bf0226024202fc05f014e356c07a8d5b0a8a008c7d7801f002639ac0038fb112e203943b988230f4249fc067867329fa17ea02fc013003e008c735805f1e0e06c404892bf014a05ea02fc0231f5e004c7358007007a3ab409085b51f723ec43398d730aa21eac416927f085e3eea02ecd730aa2014e3d5882d24fd008e00f80131cd6001c0418e1b00d23ec40118fb5012203ec0da81b11e623c1c84c8d5b0b4a03943b9803d1d5a135c0c6403d82623d52011c01f09ba11540c5401f8046386c01e804d003e3ee47db80131cd600347d8854700a602fc23f84a309523ed47d781652c7255fa029c01f1f723edc7d880131cd6014c78381230046386c00381ab00f6020c7d7403d803e3ee40118e1b1f6e11a46ad805f010e) (q (ReplayFast.packedGroup 6 0xe41fa80cd00d201ac0a58a4d15762a0c548839319de2a447f1828f0a9e01ba035c039019a1abc95c403980d601ec2cb803880d715bc39d88a300d61c2c0408b9b149a2a44297959c8103227403dc06b0b2e01ec4ee8aba80f701ac2b789dd0e2e1cd44509075150601be7e38a9080d700b444e806b0ade233439d88a310e601bc03bd101046e5662037ca5114ee1724249406b8d5e15bc39d88a325721c4cb1188cd0c3e114400489c90c0e291a034c3ff03a5017e1ff929280bb3c643318f4480b706046f640598d4e373202ac5cf0d5a1d9a029caaf2bca294a027c6af11ae55f2026d51d12f901260479022808f1bd461b40458722226a020c393113500fe38690ab1172275411b8855016900f61ec81d28077096400340398006567c1bb80892ad100de05b81a502bd00beaa986452aea20aa014c98d000d007e30486c5003d009e1bb801b0d21008e35b90fd0aa9007e353829106460ba200dc01b0812004401083668037008400d860b0022088c4848b8680370044772939101c20d9a008c00d28465424a1286b70806004400d801f1f0e114c0b6822e803f006c00895090c225094a11800d003e350ca59835911f9007e008922b00c2509412a95090e063b6400682f7003e03840718a3d0dba1b143d4401fa84a542438182f70036508c20186fd0e0a250c0b683ad06e9006e00895090c221bf438287032846100c35b9425001a09c46a18ddf063602a400d894301da13dc4328e0f0ad9006e00680112a121844a1282711a861c1418d8ed90152501c18b8ddf28461adc20186fd238e03c47e8816b04690046030922b00222d4ca118af72456348c030800d1db2508c20183f100222d4ca84896712861844232940509fa3f4427b908502d604c418e922512623a4c1ee40119a4601849158b89132e2e4c2e5870f2a123b645d2942504aa17fc0088967072a099c56f40118d8a2e24352932f05222dba006c0112846542420184590e0a45cc0068e0f1285003600886b700520032008c0111bbe3a9a009d00f202d004609c840900a2426c9068115252653a2007cac91986050459f400d8c7218cc2018ea701aa250a003c007001a003c79881f5002648fa006c0132b3d001e7d8800f1e620034756801f000e15442a58fb91f6e424c0d591831c364afc04840078022006c7d98fb1000e1e8c4198f76800f006c7d98fb11d5a0044013958308520f1c268801f002639ac090806b013a001c00681631ae63864b1a83411f723c1c7d687911ec6011c011846d106a1d7c10f93011f41008e00680a111a2006c0114027802639ac090801b1f660f1c2688007001a20944148833215e11b40b18d731c3258d41a08fb91e0e3eb405088d100474c04482401f9d5a3ec400d8fb3002639ac0038d5b0076007c26a80272b05007e6ad80111d5a3ec40078f310a8a15447dc81f9003e54942d2401f802639ac01d801b1f663ec42688007003e3ed408091dd0101007e00782971e6100460098e6b1d5a048400d8fb31f6213440078f31000e11fc0088fb5003e3ebc2428e1b0046356c4b8805d1f7207e40bf804924fe009e414882d215e1df47ab94fc8047004c735812100363ecc268800f1e62001c0268db11a1a42940d58f071f6e079c216854b24aa04bc3cb401f9d5a00447da847f1f62003400f8e1b0046356c22b94b71f7207bc0078f310046356c84c8fb70a96004c735801b1f66001ca7e87ab105a560c21c8fba8047006c7d98007004601bc7db402380363ecc003845502c2042200fcead00223ed40078f311d9e0304902401188fe006c7d9800f1e62120c2408e1b1f5e01647158d0d0356073c78381e7002639ac090801101621e8a008c1e7002639ac00d8fb31f621344035800f1e62001ca7e854b1f6e4264017400f801e009c00781e500363ecc0098e6b000e00447d78049003e00f4011842908b6356c7d880fd010246143ac402380223ebc00d8fb3002639ac0118e1b090a347c3c080371f61008e01e80111f62008c6d989708047007c0098e6b00223ebc024800f03ca006c7d9800700461d648b791850102560c01c8d5a806f007c00d8fb3001e134c0f2809d00d6008c8e0401f803e00dc6ad8fb10073003c2a3855100be3eda01bc0111f5e253c0088faf001e3ec400380131cd6012406480810ee6006c7d984d325be135c75680371f4e1b8c0478fba803f032400f8d5b0072000a01ec093001d00e60098e6b00223ebc024801b1f66003c2698007085202043b9882324fe3ec200fc01f1d5a003c2ee801b002639ac01c811f02463c1c0fd92d5295605ca01cc01f1d5a00dc7d380391f420bb43718fbc8073007c75680371f4e00447d7800f00363ecc0098e6b000e1b8c7de8fb1007201ec7db8db31c3612147dd8d1f25e6379201cc0131cd606ac0da87691c3500de00682e505c20b9c7d68fa11f7a028c91c401f80223ebc0098e6b001e552c00f8d5b023a386c6f380131cd6048400d8fb309a6001c214805d1f61007e8578779019200447d7800702690046008909109a900460088f070142007c0fd804500363ecc00784d3002639ac003800d00ca00ec07e80810ee6208c40c815b05be03c42708fbd1f620f1caf486c708dd007e00780131cd6001c75690911ab600ec07e80810ee6135c7d84011802639ac45a8044801f006c7d9800f09a2) (ReplayFast.packedGroup 6 0xb454b4037952e0fd406680510cca276c5494009952e00245488037019a023c3688a930cca014201bc09f114600dc545800915222a5c38589a9148636ac24c8a6a813f467c54b4037952e00dc00b8a94806f00241bc8a9080132a5c059800901ca467c451888710e61c4c01b8a6b016a027c54a40b5801209dc0594037952e02cc004805101ca467c451887311de586c54a8037000502ce0048051152e03948cf88a310e62a2c05a80b314d6261400183e1149e2a3205aca97233e228c4398713152a4404b239371046e395454640b380122a5c072919f114600b4545832501e62a340a885d90166293c05a8d4881e71aa443985cb07c215dc6f14009952e03948cf88a310e623bc521814b064a002454580150d5214b411b8a6b220224b411e8243152a0b8c5494009952e052c19280e5233e228c43988ef01e6002400183772b321a7c94083e3046e08f488082e3152903ce54b8a4301ca1c4c4e486a300f22a52072c0cd0cba185454940e18072169a042c6590831005e00b86a30d4a2d8472784991555005e04288730cf2033400b9101046e56640164017810a005c0708a750d6e2694042801701c21c2c32180091121038635d89a50932021438580e11556171c0728a4c81c30214385849901c229345cd80e5ab3a2a42070c67900060c6c27c83ab205102163898679019a41a200bc70b0d4e02141c888910b8e349c00b8b61148d005e38586a7010a0e4444885c706e6170c72880e10e66005c3dd8aaa81c319e40668151050d02163858d2710e61a9c3898679019a1ccc4778a430baa02143fb8a8d002e1ce45484085854e19e406680512c364c845d14071847a0b72028c05121be01c2028c0e114d202140288a6314ba181c45180e3812600b2070d11100e202140288a630e1a1c9c39490df14c2295c52e86a90b8e0d3452c407181c2598c07080710b9a02140288a6314d2052c1fa8dcd0d521a8c52e8a6708ea3b5a070c0710b9a297c042805114c629940708a690cba373426186a121c62972070c07100a2037e1be80cb8e8202ee6af81f080e3000c03880bb06fa29a205dc07100a2298c1bb814a80e3014453180bb14d2052c1fa8070817700e43a24071817600e40288a6302960c9403840bb807228fc2e7888f14b901c68cf88a30e2602140288a6311c643c49e686a914aa2974038841c810b014453187490006021452f8039019629a405d919f114621cc06c8a3f0726296206ccc85143e0a0c0a8832f0439032e001808514be00e4b39408580a2146c04280bb14d2032c1be87410e02437c6af823e8197032c0288a630006021405d8a692456298428d85930e961aec28d80d90ae2519a05dc0510e86298a042c51b0e961d240288a63010a29a438980bb14ba164c2ba836914c215bc8cf88a310e6188c09e84711bc502ee05d80cb81be295205dc08514d20144531802d0126228c44388730e26000c3a488e314b20e4c51f837701760a240b38a66810b146c3a4805114c6272c19d966314c2295c532851d0a06180452c839107260c8c52a8a3f06ae597c2c9405180a2021406589cb14c10216042837314be014435b922914c21cfc28185710dfa4cf4318884f1f2902160288449000501464718051010a23dc001807b1e110216534933b11460144534870b11c6018424c82410492005c51f8a5511c636ac6938a5d14ce14fc042405194d20144721837314d22974070849914a9038653486ad2646037e1c88a5880a3037c001805107f613e4530800d08cd037e2d185a907f613e4006846080a329a42a288f711c2237421480df06e6014423f907b07f629940e987170e6a22ac4359033140e17843b886cd0d9651a42fa405194d2037c38b854511ee01441ec934901b10146534806114ba151406f85a30e2e23dc0e987351146213c06c846323060144720909b091213f483140df80720b5206cca5f06e6140c78d40d58d6e1552067d5510005032e35b856f21fa000c224865106e626241be82b1046e02bc122824104921d043a88031089a1bf40588fa306120f6422a86e70d864cf424787eb16fe2d2431b8ad48193172c29240c78bb21002061c76d0185030630b859a817b273405440b7860e0c5205ac60d081d02c63a78940815f092448c40ad8b220982053c1851ab5029606a8c7e814717240de401f8722007a050c39d2c161d5c14786c30d35027e35180ba81270fd48cf409186224972047c04f1db10236772906b1e5d022e3308ef510fa247a043c2fd0cbe0c32042c4050bae1f046c54083ab320ddc87c800304da1a7c5e781491fba24646b792111efd01561ca80548077263401d40818d5e1b44b3c94a70dd101be4908b3480d7318c54b815d1809011e0238bb2807301ac01c8151092d00e601c859d00de020453c86ab0d4e2b1402f8ac8810301bc2ce803910d22b1435486a3155e588c564406f919a00e42ce85ad14a6165c56085e10e3a29a4486890b120e15bc2148a79072a01bc03d8ac50e1a08e48ed84ad22f247dc26781050412082c1cb82f3077619b43c5407b829a054c48c899680df125c035c59d007224341ec83f90a6614dc1ff845513022abc56285c70d5201ac5298785092a0cf453c8ac9046e0e5430186bc80d711543c2859d00720ffc562870d07f22abc35485c714f22a5c1c888b313ce227454340398b2e)))) (q (q (ReplayFast.packedGroup 6 0x1c3c4b686db018a0bf454383090106294a00fc00301c229e45b08aaf013a090436a801f1592017c31a860d07be4a4c55c8a5308d20f64387830c803f037c0048a7907222d8455786ad0db6182400f86c5265e2a1c1bb8cdc813b037c4cb8ed92c860272070cb61000609146ef835528464bd477f409d9572508c00883d915820f4c247409b958a02ec5298a79013a026a06fc5ad06e602ee05d8002818b29e400486db072241fa04cc61f0136000c53c8099155e171c386805114f21ab406488b904aa215405d8ab9069e185456040bb807256aa04ec051155e173c1ca87190192095204dca79012e02661c88008812f014455785c7158a2b2430186a30e1a226c43b80971572026453c823928fa1af455283d90072162204ccac515922abc04b8ab901ea0384ad58566812f171c351870d113621dc028890f0472126c53c40958bc61b2c816405580aa02ec001809716c2025404980bb00aa467c81380cd13b606ea04ac0bb0e16025404d8959129a126403080af127208dc06882fd1221025e02a80e30175015605d80950132025c4518873109e221c02a8b6101be00b499583772b32567c1c2809d0d5e269417780c50c4e03cc16387871bfd027605d802d2b3e04f4acc82370d3e0fd44fa86a9016602744968a09049606ec285832a81bf202c3df80bb0136271406f89a307ea0ddc07c826d1fd503e6acf813d2b320ddc1c280950132025c35784951a5626942e182ef1402249c0e089e51425015605d88a3114a01541fa80030d3e1264acc959f048202541c7812b0daa3c4a02ac0bb0932202c3f580bb0e1603e44b786b7134a247402a8b61137103e605d800300c208dc07c80df12d503e604c809701360e441c682bd05720c8c35683091ef6265206fc09901364c0a04ec0bb07ea025404c809d0d3e0ddc19295992b3e08f411b892d0c4a06ec2ff872d0e12037c1ad8f1681bf1cb4a4f83530069031630f8099012e026c34f83772b32567c6d28e1d1e1637cc0e4911a8177031406f86af134a03e41be91111a5602ea07cc6af134a3b6402680950132025c04d800306fa2d8425d8245015e128419c86d5025637f206fd6730132025c04d80f700060df4b31911116c216746af87010942037c4c483392a0e09242608dfc81ef437c2ea884314064c8419d837d1396444419886ff0e02459415740c5818a24cc2ea849516c227e42e380c51266175404e809b14764c843a88a2f0d763ffc4c3839113ad03165b089f901ee261c07c85c9013a025c35d8751119a091c5078a2f0a2e0f84062883f11360e4c4eb40f996c227e435286a914764dac51740f781ee1ab45b089f881ef0e542e48099012e03dc507870f0e9a1f140e08141121503de00185c90132025c2e8890b041e06fc3e2886f0e9a06dc3868a211eea28ba01bc037241e049a06ed0f92b620e1431383a90f0e11ca017c0f9005a2274017802d0126228c43983f501f203dc35582a70c3e1c2c00a8237232a18ac1ec80032b3e0ddc19295c901f603741f640fb86f655cc591402f805a0fd41a0871301f203dc35582a70c3e03ecacc80032b3e0ddc34f8325046e572412584292502465484183ed000e086c4bf8b330dee181428285e1005e154a07dc02d113a03e601682a70c3e5664acf8377046e572409e832507ea03e41b986ab0e26024c6e69083232a228c1c886f7109e315429183ed18b103e61b986ab054e187c01683f50e5e5664acf869f046e572409e824b045203e48ca839113fa1cec92388a30dee213c291865718b103e61fa83730d56373207bc1ab02961aac1ca83f5049d03d6072800281e71aec18d8587082903963c28a4f01ca3b3c77f8597047a1682072cf05063628540728597066a57b45e786750232117a072c31b1e0a1d3c42c9281142a165c16e8db11e7a117a06dc6bb06361e9206cd59901b20c9406d800301ba1cbc28490a70b2e09bc489816d1cda252a06ec5970b11036e1928487064a352435f824505b6398a06cd59f0a12538c30c861b12b6203a064c6010cc209f205acbed005a2fa2059c5df0dee032204fd18324a20b72040c0db01ba13f418f8578809f013c2b780cd0e6613cc040825d28f6143c24c897f12061a9c3ad408184ba1a8c279856f019a2a74040919f114621cc06c40818d46013c0668dcd12fe0e4c4a4404f86e615bc2c885c70af6000c4478aa8806f076c8c184f0805f0bc40174023975e00b45d940178afa3bf2004c0170046002401b87250e4e1ca439e8a9314f62a3c2f0805104b226347ec8daf1a62587a011d6730011005e00b800900a2000c22480391522198491d8a92802f0204546804f152215c41b98017152a000c3288a8b0d4a008c54985e10d8a44b424784810fcd008e0118008810300244e58a8e809f01443308a9300121c9401bd1110011005e0048017152201443308a930e4a1e3a00bc009002e1ca494983d91db22a34028804d009e1cfc1b98a930d8615bc333848f1a6e2a3a00bd29307b23b64546800900a202040278a9306e61b0c3338d37151e15c4247400980122a3c54b8037013e228483a80b3002e281c8cc8a950d860e5c46a864f001502ce01b809f114621cc0048a910166039453580b515260c941bb95990e5a1f541c294f081cb2a4401b8009151e2a5c00b8a9500f223345458575151902d677a80508167) (q (ReplayFast.packedGroup 6 0xe4449d8b6101410166030849900060dcc90d8059094e028606880ae80b31c4c030824109321c2c4488c0b118a02ca01ec49900060dcc5678ad517a22b2c2c18059007a2b74356860d1b3a2b4a043c02d0356021c5e8839309322daa043c1ab06e600b40438b6b16d2000c24c858326462d0c35680df16cd021e0d58373005a1c2c043858301721c4c99d932311462284405907516c22e0c0ba964d018a2e740508b5c8173021c2c1933b114241d4451884f0f7e1c4c1b981ab0006018424c8c7b0482037c05980cd1bbe49440288141261e286c0de83d90bba065c30785c081675394005839721a20a143ab408783560dcc016870b171a1adc0018061093208dc5a480df00b22dfc5c8860d010e4a4a056c5dd1aa900f64b1803d079100be06f8002805b00b4062802e80ef02e418c402f805e00b430f95992b3e1a7c1bb95c90faa092c6d2802b00ee1abc42e86c305de19a41cb862680ef00b430f800300ee0fd45e080ad17ca22740748af12592566c5ed40ad805a567c09e80770126228c427887307ea02cc5b08bda80cf019c4d78a1d1baa274a031c063198e02b461b8c6906460e744f88ac4815b567c09e959906ee02b41c28627072e0ea407a899080c714440318c370e5e566434f80c524b9018e63480ad16760e4c5cf839d0646030412a872104b220043b7801f1016232c1c4960b032e0a3c87784b70bba1b0c3628d7b19a21a6c03140c198d20c8c1ce871f0a2202b459d80030e56007c3de820f0182177485a85630ada15bc65f8157028220141a540c18e3e1dac4468157148900ee1a0803b04a902b61c380ad020e0302056c387015a31a2060c063158902b665685c717e6413c0568c370182145c0018ac5149e376c66340c1986e1c7c1ce8391060a0d348bc81970baa548466340ad958a2274031cb61209e32b465f85c50a2e2fcc0318b3b01560e541b8406380c6178466385dd209e32fc2e2851717e61754a558c690f5a11a41c8819711662024442849519a2152434287530715018e5f98517197e1714056904f02022cec6568a31145a17546348391112222cc25691db118a2214106821109d213bc2758fc11406125461b8cd10a924ec482382550d861b2406080630dda220415188cf0ce23fcc7f885e70b4504061ca93f881fb08f44c940fb98760e7463740f985ce0bc414540f788be000a05ac0b50b1a1fb48da40f58de211ca079cb99005a2e52074c4f901d2460c2df40e987f21182071caef123e2b8206fc6b71a4613e46ce907b07f6183415f84c4810f0f6404340598cf203341c8805881bb093432a40778cf200b438980cd0e6e228c439807681ab162c0a0930f0922000205bc37700061d4421180b7072e0ea43348b172b4501fe2fc8c9880e30f841b7405d8282176a02dc6010c123342029cdbb21fa0354029805d00e24f44273805b245617aa038c05d21fa0354029952509be48ac02d405d80a608140fc947e80b71d8cb3886b709fe20dca864053a1fa037418f80e10d6e187c0018429089248ac32880d501be58841be809713122c4c88882b1049202bc37f87010dfa00c419c86310d0e04f426083d901c601c42e093d108f2002c361804b072e014c021837d1e861ccc02e8e3d0cee016c705405d8eba34e2029c37d1626025c1b996730ade014403f81a700ba014c71e8e5681c7090419a83f70e8a1154a1e40ddace61adc377800308aa18c437e9110817f1bbc0c882d880e3106484585c0803b1b5c7fd801d017e01c201fc03f01ba2af45cb90fd00a630b41be898d16260a0404b8f611a360d140ac83b11a72083c07b8b32807f318406e800321fa30b4b39859d196e0df401f8cc912da357c5f5403f81ba2af487e8c2d06fa2634589803f198a1ac404b961f00862694115403f81ba59cc001859d007e2ccc0718b611a3900fe06e9673000616741b98cb706fa09dc65186a907c200fc1c889a50d6a2faa06ec0dd198a277406e8cc504aa1c2c65b83730b0612645f5933b114a31841c887670d5a03ca06ec255005a0fd406e8cb701d203ca06ec02d0c3e0ddc06e959881c7038c079cb611945038e65b83e101c60954b3e80e881c72e5c30f8373196e59cc19d8abd0ade014c1078141261e4d9442982790502521206fc9ff021a4e6431c40c586ee357a02ac05510d9030602a8792817701548a8409d8c163e8c1f88021080623cc396860b01824a9c3178b1b293e0ce2048c72f064a4844048409ba8c60cf204cc44b0c16092a04bcbcf131102366398496810708f4134829b1d29014e1be9663005101165af8b9702ba27c42f086f923390106736807b07fe125a00fc05116c22abc00f8ac5008209540228a790136026411c8ab900a6020c564842713b5020e0048a7907221aa436d94531c7101160208255003e2d84004869d0d76025c1c989a514a50106028863b008256640228eff063602348c18d42808b007c56280510cc200245b08aaf14f2026c1c884c31571010600f8ac500a219845b08aaf0d521c340048237125a21dc0208ab90b96020c0228a78810700240418393070e294a041c01f158a2d8455780510cc21aa411b892d10ee010455c85cb10ea3612020cb61155e007c56286a90e1a002405d8a530b9e010200fcb61155e038453c86ad00060024028890d01be007c12a94252aa2013411b8ab91592) (ReplayFast.packedGroup 6 0x2d4a01cc001166900de0008b00806300045c9402da8a2063a007c00118de00c459f8393005a1fbc661870f001e2e94070831b0d762d8403189bf19660f8444d887721520954aaf80bf01fa54c2018c387001d00b6466800f80022fe46378391000600b459f801f0062010466187ef001e1c3c6dd8cb3280602ac1079064806300040168b3f174a000c6378bf900c608e401882551dea21c443d87ff0fe20ecc61d95990d3e567c1bb826d24221f540aa84fb179e001c0748cb3015618dc70e8fc519cd00c6000802d147a00c4acc869f2b3e0ddc192872d24221f544b2961902a900c6000802d0fea000461d871f01f6018c3869043005a2cfc5fc8c6f07220d34b13830522f2333436181970bba1444042402d8002007c4d48001174a000c5fc8c6f0722018c821823916c232cc0048cc3002b321444e80588013171c2c280708003000431a80088003000400486af00d200243578b61002a00041fa873306ee1d442e8802d2c9618344848690805b07f40004027806202bc64740018006002401c87130002018424c8027204e228483a802584820092013c00100c2090424c8009004e1c4c00180df00be191c99d90770165009606f80b2800300044668009000200dc01c866500f200941cb8265240500960048001006e00e48138015047a256c12182c9007a0dcc455886b0e2600b421180db23a20cd47b58209241e0aec2fe85f709d2177481486930b824b54ac789ad009e2a440128c4c809f409c451884f005a3eac3e98c1918460354541403d805a2bf47d58b0a806f00b40138b370002000c2e4803701ca331456185e10b5d00de0168027166e000439995cb267622ac435878509d21b84561400196c200b49ed8027007200043328bef195223c435693230b222b0a000c037005a009c01c870b233e228c0008259166e2fbc6d58ca8800300e401e86a1005a009c8cf88a3109e005497e8237005246cc19a84511a5612bc02786ad056e01fc000404f802a4bf40168bd701aa2bb201ec02d004e467c45487dd114600e400a92fd1dca1f5411b93db006e3734478809504b200a48d9828d066a019407f803d15da29d450d85910bca02ec07c83a120f100f6016870b2c920ad4526800102fa061c6f5922d1c0d00de0138713007200b45d78c3318322bf411086650d5a01d2013c02713b60022013c325004e109c0044027801200dc309872d0e121464b308083004e148201bc0092cc2184c39687090006020c03b402784860052011c2811b19002601380090046000c1bb959f2ad2006c0444027804600248bd80230012000c03080270e660ac41ff8e65011a125c1208333101e1cc470440278046033c004c023093201ec3a48023004e02f401e80870e66000c03082410126013c83d80cd06e61c2c58780a113ee1d3c6cd85a30d220cd43b08037032e002453b83051509028654f88ec80f7008c013803d010e1c4c00180610126013c83d80cd0e6e228c427837318021a84181942113ee0f6403d8f89185d024e5c382230811021e011803d0c16009c1b980cd010e467c6e688a31016000c6ce83031cfe36a2043c087004603348cf88a3007a009c1b9870b0d6e509468483d9134a33a4aae8241170e2c246938bba810f008c01e8027019a0e441c986b700f62694570407ba33e22843ff8713073a28a419186c301ba0d2201ec03d00461264017d21b005d00f601383730046033401c8061046e3b9435b80e12a0e467c45188a91142221c43f9075007a01ec04386a708360e4436292db2b5e247c28284690bba2ff4a5584b2810f0dcc38980cd010e5404601841b04b20aac8d94087819a0e4487886ad1f56307203dc0cd00f62ec47d58bc080f7467c454887f06e6021c19486a500f5021e48f8ba680f7467c454887f11461c2cace89a501c500f6066803d177e2f64337959b134a2bba01ec373019a00f420d89a506f500f633789de804f008c0668733004e000a011c00300f600f40748015191e141c01e807b01d2008c00a87d52a6e01ec77d803d004601ec0748015191e1f5423e80ed035101ee011807b007a0dcc01680cd178a373203dc03d179901a64ad80b6807b1aec011800306363decaaf8acd0039008e1c38bcd0046437c00a4023807a02a40018733005a033401c805906e60aec6e6933b06c62e8c454887f0046437c034833512aa3be4740869080d317546478733000600f402c9683005a0aec99d88ab10d60dcc0529251019a1d847a980690a0217749968460804700b4399807b0722008c7d58bee80f72ffc48f8c6480d3168c0934059815202942ec8151149e287c0748761065e14a406181a30a164f4c748873102f248441d789ab0b3e1b640eb403d913a00f404988a30e6600b401c870b06e60aec4488ba32b3e566434f83770292572412584c7179e475401582ef0b4605cc7fc83b106b900f63509089259100e601c803d093245ec5e8800301d245ec607806907fe12646e684a700f6125a01cc03d005a2dac01c802d15b2000c0748b830b8e1c4c39980510b2234d43e988ab02ea21ac06280e5036e03ca01cc003005a2dacad58a4f00722e54131889d16b900f60168373010e00f456c8b6b171a2d842c1805926460e1c0ba4059805a0e441c38b4c807b0164043803d16c2251424c80610142000a02cc087007a1264030800300b2))) (q (ReplayFast.packedGroup 6 0x214067806500be1d34007876f0c2a0ecc06f401780aa437c02e804d027a00142e2870f06ee187c00b8237008e0cf4190888301be1b14039839b073a025401e4017803e00141bb802500da037c039801701c6007401e407380ea01dc045806080db187c33c8377000a029400f8585009a04f42e28003004a1cac4419461067a2584928840708c213a4913806d002e01e471c88790baa034c2dc406d81c601a438f883d0baa038200bc5c50e1e0e6c004c39100120232000c3772902007c02681410b0a17143878003000a00940008039002e01a403a80b70722140c2f08891236a216ca2c4017800a005c02c80a112da015631a800e802f16142e285030df60574b0685e121a60bcc1d1801710b6217c267884f0f623e240c98055108a036c1f0805d8baa4c840314039806e00e46ed8064809b0174026801f06ee0014012807300da276c00740738b8a01d407a8723014101b62c2806d00b2376c034406d8b8a1c3c1cd839104a602da02ec05d009a007c2c285c50e1e0ddcb2a80050c2a1cac007888316c2144406c94610e12018c30b805f00da08dc723807280bf00dc041839b00c9017600f820f000616142e2870f000a0094061874d0b6e34143d883d909d250240ca404d8b8a1c3c00f8005004a013402f81ab041e01745b0806f00b20e54832405f803e161402680df06ee2d842e2870f000a009402d8037019e01941a68038809b037c00f85850b8a1c3c1bb8005004a01345b0805b006e033c04280650e9a1dbc1d9405b8e36171400280250baa1254990800f00c6016c02f852707c201ce03c808912da023202fc6c50e1e214c426885510ee222c83a88b9013651543ab866106fe0182026c00501be007c0018025005f083c06185850b8a1c3c682874d0b6e12b428887b10f8a0f642ee81950146070c0398197091216ec2e085d30c1e022402f80c900c500960178005018a129c060860d004a1ab403d803d00ee18d40728059009a3b6406f8909011e01a407186c30646025612c84b6804b00bc00280c5135200bc02f80050182031430684a70d42000c76c84bb1f46100c057824107b214643848711004a213c04a8099017e03cc05980df011a52841d9402f800a00bc03186ab015a1a8c007827700b201ec072c0e5010502b600280f7005e018c351800f0c2a037c355807701c601a401e832304b202b424f40f7805e018c351800f000a09dc1928377047d00be002802e81cb017400f4095812a0dcc3268f89010d03762ee8d7a81b314446c040bf8c1a592c1f4409b8bbe189405f80888043000c020802101b2008404d888301ca0cf43ea8c8c80431664072859721da033c2cc859721da027c03180df0e1a03a407280c501ee08dc3a687670f8a21d407c90a90042165c87680e501d2166407d898101ba0cf207dc59721da0394074859926ba037600f813d01b903e62cb850907b2174429d40dd813e037404240f78b32007c2cb90ed013e018c06f860101d2039406286490b32165c876809f00c6037c300870d01d20394062935d027a1d341f987c50cc242ec06ec0dd033903662cb809b0a121b4a04dc9dd0e5e0364284809b02a64974acc409b8e5e036428483250006026c50a40ed9eca3afa055c06901560232073c0b700b2097c05040e18bba16e206dc42909e9035e2e28dd0802b00540014025918a000c0128ed8817f08e402f409f943202fa033c07f073a01c201ac0df0c2a003a00ec661086d001600188cd000a0c6c00e8f7b01ed007600e800f00ce00d414c80d718fa027c07691d1113207e400f878509f201e40468ddb01f6021a04fc0e100c61aa423f801d001e1a7401a93a300ce0a6406b80ed0536256c18d86bb000a03dc8e88423113207e40fa801f013e03ec2d183d30e62036c20889b704860cd438a82c901cd036e042803101b60c9c02740f7803a003c03380350532035c076895b0636038435d8581254a25cc0fb809f01ee03e407dd6530d26557a07cc01f0b460f4c0c1835d114e08ea07bc6eb0d261704b2986ff0e0e168c4b080f6800b00740078067006a0a6406b80ed092a256c18d86bb116e085404f92a5077a03e41638335000903e600f823b03a20cf40c183b50b45035e4ad82d680af017c01886a9001100d607c8c7d06360074007924b047a03e407680eb2442015c033849512b61aec07d84f9074a0f6c25586eb006a49cc38180d723a2108c44c9213066a04ea06bc04b254a465caf680d681f70c6c03386bb070e1b5a06bc7af01ad03e6033801d001e256c3bb83870d35019e35d8acc803b0e1c35d8acd2abe0c6c7bd86790039000600080668077000401d40638002018a05ac0010169016e000805a81eb0004a65401f8002007a023c001008d01be000806e80d7000403540f38002081a071c0010fc1037e000825481bb000449f40db8002187206ac0010b19034600089be819f00040d040cd800223e2062c001209d030e0008d0681830004a0140bf80024f7205ec001144502ee0008a108173000465d40b7800230c2050c00118c502560008c9e811b000460f408980022f72043c001194d02160008ade81070004579407f800230a203dc00117cd01e60008c5280ef00045e1407580023012038c00118b901a60008bb280cb0004588406180022dba02fc001171101660008bec809f00045cc403d8002) (q (ReplayFast.packedGroup 5 0x7c007800d0021005e0008c85018e287c1978528802b00040018041000a23ea005c9db00150046107809f0002008445988b920ea1f0c43581bf036e065c05080b701ba3f02007c001004200e2006c0010006010407480c5004201bc00f857d0002000c074802100de027c0208063003e00342498867036d0036000801f000603a4010806f0156057402080630e1a035405a81b7037200b2005c0050002000c0208015019e027c0548063001e180c07480d1001a125c4c0800a801b000400180e9001e00140208015013e018c38680d1019e22cc010880901ce142c2e888b910d602a447d8603003e054c672896500660fbc1eb854308d215bc9ac80b5052206dc032400b867a125c11b8648801303ac8744001804a0004004800b067e04f40068031117a035c027400d80120f4c00180052b3202a419b84bb00c6002400f8b130b463b0c7c2806b008e08e46ed8058801700040048003000a002c0548ef9004e003400886870976321c00f85a3179e029c7618d8d20620a040664011800200340048373000a009428b8011007a013c289839100c10046000800b1df2001c00680090b462f3c0118690801b00241e9400b80120f4c0048373000a0094006807b006202e400585170a260e44038400dab3e04f411b800906e6001401280d7009e0164005806301420e441b783e116c2021a005c0030012567c09e800b0d6e0904057809d0252392c00f85a3179e1a4401180a68017009405d83cb01ae02f2004c0050016002401580190562092c95340098016000c00280092b32567c34f83252b921cbc86d816f06da08a41d380911d022c5c04091ae8013002419b800d0ade11c2004c00b000a004411f888316c20022008cef921be00244418a0d1d010026002801f0016018c11b8011004a00ec03f8069001201d2008c005007a01841c88056801b002c031801f066e0cfc441813d01be263400680a521be053c84d801100b600c2008c0df0c020cfc09e803b1a8e01fc417808c801b037c0018005004a003401d807f005e00da006c003000a0094018802f0109002e00f8005000600346ef86510022006c04980a92642037c01484bb100e02bc0588339029204ac094800b0772010c5bb863f0c8236fc37180ed0ec9002e115909300161702000c00106ee01fc018800500f659540018373002e01c40338391003a055c02680630a2e03241cd8034809b12ec00880af066a024c28a813b01be065c1d98eef2321007619183910e3e00941a588010ede202c44888cb04ae145c3ab800f0d86023a00bc37700fe007c05c8ddb00e10006387801f06ee001401285c5009a05040008017006e) (ReplayFast.packedGroup 4 0x837d000243f400080090006001402989290e8a1d042ce870101de0ac40408d5f01e208fc8cb81f70baa04fa002c0010012002c139800700060014915800d0016003c0028051007e15f4022400f800600043a280090c7609cc02480090c7609cc0028013000218ec004874101de003c36e84fd0dc6248c025807c801f000400480ef0dba1d0437e8701001e00043a0870100a6167404b89891abe0ce424a8461047e1294968400f8dba15e49399375066d00260008def060e58744e59663001201440248b6d16be376c01f40099bde587417c80091ec1003680b824d04f609fc0ac8f81241a3fd2005c9290001002604b8000800b0014000839707720854004800b05620edc001805321be44444678317162e1c0423b8097144a0ce2004c009000b00040019673000a167406540098baa00041cb83b9001a272c004800f258e0ce438385b8801f000400689cb001216f2006c001000a0e5c1dc821500160ac4001800d21be444458b87011312025c23092d106710036000800d0e021d02006c397076e0ee419b8339059e28ca005d0fd0001001602980018002000c074804100165664acf83772b6200146478ce50ba21252005c00500060004010800b0e62005400b80cf008203a406280630e1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41067 : (runProg 6 (evenMask 217) (s41067,get4 s41067 0) p41067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7708,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4567,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R Z5426 u93 93),Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z163,Z3799,Z163,Z163⟩,⟨Z980,(R Z4803 u76 76),Z980,Z980⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨(R Z2740 u61 61),(R Z7153 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4031 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z4964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7313 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4234,Z551,Z551⟩,⟨Z1455,(R Z5139 u84 84),Z1455,Z1455⟩,⟨(R u48 Z2253 48),(R Z6837 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3373,(R Z7522 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7751 u28 28) u99 99),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z4615,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨Z2576,Z6974,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4844 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1953,Z5719,Z1953,Z1953⟩,⟨Z2772,(R Z7195 u99 99),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),Z4074,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨Z2157,(R Z6757 u99 99),Z2157,Z2157⟩,⟨(R u57 Z3033 57),(R (R Z7381 u99 99) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z626,Z4346,Z626,Z626⟩,⟨(R u63 Z1571 63),(R Z5183 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6859,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3422,(R Z7568 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7798 u99 99),(R u1 Z40 1)⟩,⟨(R u90 Z899 90),(R Z4734 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1830,(R Z5523 u93 93),Z1830,Z1830⟩,⟨Z2623,(R Z7032 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨Z1103,(R Z4874 u76 76),Z1103,Z1103⟩,⟨Z1974,Z5781,Z1974,Z1974⟩,⟨(R u126 Z2818 126),(R Z7252 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z453,(R Z4132 u84 84),Z453,Z453⟩,⟨Z1341,(R Z5058 u84 84),Z1341,Z1341⟩,⟨(R Z2187 u122 122),(R Z6791 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7449 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z677,(R Z4388 u93 93),Z677,Z677⟩,⟨(R u1 Z1663 1),(R Z5231 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6881 u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3454,Z7607,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3725,(R Z7838 u116 116),Z87⟩,⟨Z941,(R (R Z4759 u76 76) u84 84),Z941,Z941⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5554 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2670,Z7073,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3979 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z4922,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6715,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2908 120),Z7278,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z515,(R Z4172 u84 84),Z515,Z515⟩,⟨Z1381,(R Z5098 u84 84),Z1381,Z1381⟩,⟨Z2234,(R Z6811 u99 99),Z2234,Z2234⟩,⟨Z3322,Z7490,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4490,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5271,Z1729,Z1729⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6898,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3519,Z7635,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R Z7716 u99 99) u116 116),(R u1 Z12 1)⟩,⟨Z758,Z4575,Z758,Z758⟩,⟨Z1758,Z5444,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z6934,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3805,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z989,(R (R Z4814 u76 76) u93 93),Z989,Z989⟩,⟨Z1937,Z5678,Z1937,Z1937⟩,⟨Z2748,Z7163,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z361 71),(R Z4042 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z4970 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z6743,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7332,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z559,Z4248,Z559,Z559⟩,⟨(R Z1470 u61 61),(R Z5146 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2257,(R Z6842 u28 28),Z2257,Z2257⟩,⟨Z3380,(R Z7537 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7759 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4676,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨Z2585,Z6988,Z2585,Z2585⟩⟩,⟨⟨Z261,Z3862,Z261,Z261⟩,⟨Z1077,(R Z4850 u76 76),Z1077,Z1077⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R u62 Z2789 62),Z7211,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4100,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5015,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2164,(R Z6762 u116 116),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z7400,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4352,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u96 Z1585 96),Z5210,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6864 u99 99),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7808,(R u1 Z44 1)⟩,⟨(R u90 Z910 90),(R Z4741 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1834,(R Z5532 u93 93),Z1834,Z1834⟩,⟨Z2635,(R Z7046 u99 99),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,(R Z4899 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z5807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2840 63),(R Z7256 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4143 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1363 u28 28),(R Z5063 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,Z6797,Z2196,Z2196⟩,⟨(R u62 Z3192 62),(R Z7454 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z683,(R Z4402 u93 93),Z683,Z683⟩,⟨(R u1 Z1674 1),Z5249,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6886,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3470,(R Z7614 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R Z7852 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z4766 u76 76) u84 84),Z958,Z958⟩,⟨Z1871,(R Z5575 u93 93),Z1871,Z1871⟩,⟨Z2680,(R Z7080 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z329 71),(R Z3990 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z4927,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6723,Z2030,Z2030⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7290 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z531,Z4194,Z531,Z531⟩,⟨Z1387,(R (R Z5105 u84 84) u93 93),Z1387,Z1387⟩,⟨(R Z2239 u99 99),(R Z6816 u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3328,Z7497,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4506,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,Z5279,Z1736,Z1736⟩,⟨(R u109 Z2440 109),Z6903,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3527,(R Z7646 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7736 u28 28),(R u1 Z16 1)⟩,⟨(R u48 Z776 48),Z4584,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1762,Z5450,Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z6942,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3818,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1032,(R (R Z4820 u76 76) u93 93),Z1032,Z1032⟩,⟨Z1943,Z5698,Z1943,Z1943⟩,⟨Z2758,Z7174,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z365 71),(R Z4051 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4977 u93 93),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6749,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3018,Z7338,Z3018,Z3018⟩⟩,⟨⟨(R Z570 u28 28),Z4324,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 Z1509 62),(R Z5153 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 Z2261 48),(R (R Z6846 u28 28) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3386,(R Z7547 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R (R Z7764 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4688,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6996 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1084,(R Z4859 u76 76),Z1084,Z1084⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u126 Z2803 126),Z7223,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1317 90),Z5023,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2171,Z6779,Z2171,Z2171⟩,⟨(R Z3069 u127 127),(R Z7413 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z657,Z4362,Z657,Z657⟩,⟨(R u96 Z1640 96),Z5218,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2330 109),Z6869,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3439,(R (R Z7590 u28 28) u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z7819 u99 99),(R u65 Z64 65)⟩,⟨Z919,(R Z4747 u76 76),Z919,Z919⟩,⟨Z1838,(R Z5538 u93 93),Z1838,Z1838⟩,⟨(R (R Z2660 u99 99) u116 116),Z7056,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R Z4909 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2852 120),Z7266,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4150 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1369,(R Z5069 u84 84),Z1369,Z1369⟩,⟨Z2207,Z6803,Z2207,Z2207⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7466 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z696,(R Z4408 u93 93),Z696,Z696⟩,⟨(R u65 Z1695 65),Z5256,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6890,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3498,Z7624,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R Z4774 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1902 109),Z5653,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2687 u56 56),(R Z7133 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4002 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z4933,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2045 48),Z6727,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2935 57),Z7298,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4200 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,(R Z5127 u84 84),Z1391,Z1391⟩,⟨(R u48 Z2243 48),Z6820,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,Z7501,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),Z4534,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5299,Z1741,Z1741⟩,⟨(R u48 Z2463 48),Z6911,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3534,(R Z7683 u116 116),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7741 u28 28) u99 99),(R u65 Z20 65)⟩,⟨(R (R Z806 u76 76) u112 112),Z4606,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1771,Z5458,Z1771,Z1771⟩,⟨(R u121 Z2550 121),(R Z6957 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z4838 u76 76),Z1053,Z1053⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R Z2767 u125 125),(R Z7186 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4064,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1222 96),Z4997,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6753,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3022 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,Z4330,Z620,Z620⟩,⟨Z1564,(R Z5163 u84 84),Z1564,Z1564⟩,⟨Z2271,(R Z6854 u116 116),Z2271,Z2271⟩,⟨Z3413,(R Z7559 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7772,(R u1 Z36 1)⟩,⟨Z877,Z4704,Z877,Z877⟩,⟨Z1826,Z5501,Z1826,Z1826⟩,⟨(R (R Z2612 u116 116) u122 122),Z7011,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨Z1097,(R Z4866 u76 76),Z1097,Z1097⟩,⟨Z1969,Z5757,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7234,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4123 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5043,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2180,(R Z6783 u28 28),Z2180,Z2180⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7421 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z669,(R Z4379 u93 93),Z669,Z669⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5225 u93 93),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6876 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3446,(R Z7594 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7827 u99 99),(R u65 Z68 65)⟩,⟨Z926,(R (R (R Z4754 u76 76) u84 84) u93 93),Z926,Z926⟩,⟨Z1859,(R Z5546 u93 93),Z1859,Z1859⟩,⟨(R (R Z2664 u99 99) u116 116),Z7064,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3974 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),(R Z4915 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6217,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2858 120),(R Z7273 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z499,(R Z4167 u84 84),Z499,Z499⟩,⟨Z1375,(R Z5091 u84 84),Z1375,Z1375⟩,⟨Z2221,Z6807,Z2221,Z2221⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7477 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4416 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u126 Z2393 126),(R Z6894 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7630 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3782,Z158,Z158⟩,⟨Z973,(R Z4782 u76 76),Z973,Z973⟩,⟨(R u109 Z1911 109),Z5661,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2719,Z7146,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),(R Z4012 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z4955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2068 120),Z6733,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2947 57),Z7307,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨(R u90 Z1424 90),(R Z5133 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2247 48),(R Z6829 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3355,(R Z7512 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),Z4547,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,Z5308,Z1749,Z1749⟩,⟨(R (R u48 Z2478 48) u64 64),Z6918,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3548,(R Z7693 u28 28),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7710 u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4568,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5427 u93 93),Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z6925 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z164,Z3800,Z164,Z164⟩,⟨Z982,(R Z4807 u76 76),Z982,Z982⟩,⟨Z1928,Z5670,Z1928,Z1928⟩,⟨(R Z2741 u61 61),(R Z7154 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4034 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z4967 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6740,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7318 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,Z4235,Z553,Z553⟩,⟨Z1461,(R Z5142 u84 84),Z1461,Z1461⟩,⟨(R u48 Z2254 48),(R Z6839 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7523 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5467,Z1789,Z1789⟩,⟨Z2581,Z6978,Z2581,Z2581⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z4845 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u62 Z2777 62),Z7198,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4080,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5007,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z6759,Z2159,Z2159⟩,⟨(R u57 Z3034 57),(R Z7393 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u109 Z629 109),Z4347,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1572 63),(R Z5185 u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6861 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3424,Z7569,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R Z7799 u99 99),(R u1 Z41 1)⟩,⟨(R u90 Z907 90),(R (R Z4737 u76 76) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1831,(R Z5526 u93 93),Z1831,Z1831⟩,⟨Z2629,Z7038,Z2629,Z2629⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨Z1105,(R Z4889 u76 76),Z1105,Z1105⟩,⟨Z1975,Z5784,Z1975,Z1975⟩,⟨Z2825,(R Z7253 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4134 u84 84) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1355,(R (R Z5059 u84 84) u93 93),Z1355,Z1355⟩,⟨(R Z2188 u122 122),Z6793,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7450 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z678,(R Z4398 u93 93),Z678,Z678⟩,⟨(R u1 Z1666 1),(R Z5233 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2348,(R Z6883 u116 116),Z2348,Z2348⟩,⟨Z3456,Z7608,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7844 u116 116),Z88⟩,⟨Z942,(R (R Z4762 u76 76) u84 84),Z942,Z942⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5557 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2674,(R Z7075 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3980 u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z4923 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6716,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2914 120),Z7283,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z517,(R Z4176 u84 84),Z517,Z517⟩,⟨Z1384,(R Z5100 u84 84),Z1384,Z1384⟩,⟨(R Z2236 u99 99),Z6813,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4494,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,Z5272,Z1732,Z1732⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6899 u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7723,(R u1 Z13 1)⟩,⟨(R u48 Z762 48),Z4576,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1759,Z5445,Z1759,Z1759⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3806,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z992 u28 28),(R (R Z4815 u76 76) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,⟨Z2749,(R Z7165 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z362 71),(R Z4043 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u32 32),(R Z4973 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6744,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z561,(R Z4314 u93 93),Z561,Z561⟩,⟨(R Z1471 u61 61),(R Z5148 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2258,(R Z6843 u28 28),Z2258,Z2258⟩,⟨Z3382,Z7541,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7760 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4680,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5475,Z1819,Z1819⟩,⟨Z2586,(R Z6990 u116 116),Z2586,Z2586⟩⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,⟨Z1078,(R Z4853 u76 76),Z1078,Z1078⟩,⟨Z1959,Z5739,Z1959,Z1959⟩,⟨(R u62 Z2790 62),(R Z7213 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4102,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5016,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6764,Z2166,Z2166⟩,⟨(R u121 Z3058 121),Z7407,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,Z4354,Z652,Z652⟩,⟨(R (R Z1605 u93 93) u127 127),Z5211,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 Z2323 109),(R Z6865 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3430,(R Z7586 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7810 u116 116),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R Z4742 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R Z5533 u93 93),Z1835,Z1835⟩,⟨Z2637,Z7049,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R Z4904 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z5809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2842 63),(R Z7258 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z473,(R Z4146 u84 84),Z473,Z473⟩,⟨(R Z1364 u28 28),(R Z5064 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R Z6799 u99 99),Z2198,Z2198⟩,⟨(R u62 Z3193 62),(R Z7461 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z689,(R Z4403 u93 93),Z689,Z689⟩,⟨(R u1 Z1675 1),Z5252,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2365 62),Z6887,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3471,(R Z7615 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R (R Z4770 u76 76) u93 93),Z961,Z961⟩,⟨(R Z1893 u45 45),(R Z5577 u93 93),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2681,(R Z7097 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z330 71),(R Z3992 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z4928,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2032 48),(R Z6724 u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7294,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z532,Z4195,Z532,Z532⟩,⟨Z1388,(R (R Z5109 u84 84) u93 93),Z1388,Z1388⟩,⟨(R Z2240 u99 99),Z6817,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3333,Z7498,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z4508,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,Z5280,Z1738,Z1738⟩,⟨(R (R Z2452 u112 112) u127 127),Z6904,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3528,(R (R Z7650 u28 28) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨(R Z779 u32 32),Z4599,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1763,Z5452,Z1763,Z1763⟩,⟨(R u121 Z2544 121),(R Z6944 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3823,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1044,(R (R Z4821 u76 76) u93 93),Z1044,Z1044⟩,⟨Z1945,Z5700,Z1945,Z1945⟩,⟨Z2761,Z7175,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z366 71),(R Z4052 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4991,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z6750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7341 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z571 u28 28),Z4326,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u62 Z1510 62),(R Z5155 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2262,(R Z6847 u28 28),Z2262,Z2262⟩,⟨Z3388,(R Z7548 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R (R Z7766 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4695,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6999 u28 28) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,⟨Z1088,(R Z4862 u76 76),Z1088,Z1088⟩,⟨Z1965,Z5748,Z1965,Z1965⟩,⟨(R u126 Z2806 126),Z7224,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4115,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1322 90),Z5024,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2173,Z6780,Z2173,Z2173⟩,⟨Z3071,Z7414,Z3071,Z3071⟩⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨(R u96 Z1649 96),Z5220,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u109 Z2332 109),Z6870,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3441,(R Z7591 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7823 u99 99),(R u65 Z65 65)⟩,⟨Z921,(R Z4749 u76 76),Z921,Z921⟩,⟨Z1844,(R Z5540 u93 93),Z1844,Z1844⟩,⟨(R Z2661 u116 116),(R Z7058 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3919 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z4910 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2854 120),Z7267,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4152 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1370,(R Z5071 u84 84),Z1370,Z1370⟩,⟨Z2210,(R Z6804 u116 116),Z2210,Z2210⟩,⟨(R u63 Z3231 63),(R Z7469 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4413 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),Z5258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6891 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3500,(R Z7625 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R Z968 u84 84),(R Z4775 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,Z5654,Z1903,Z1903⟩,⟨(R Z2689 u56 56),(R Z7134 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z334,(R Z4006 u76 76),Z334,Z334⟩,⟨(R u7 Z1149 7),Z4935,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2048 48),(R Z6729 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z2939 57),(R Z7300 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4206,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1392,(R Z5128 u84 84),Z1392,Z1392⟩,⟨Z2244,(R Z6822 u99 99),Z2244,Z2244⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),Z4535,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5301,Z1743,Z1743⟩,⟨(R u48 Z2472 48),Z6912,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3545,(R Z7685 u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7746 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z811,Z4608,Z811,Z811⟩,⟨Z1773,Z5459,Z1773,Z1773⟩,⟨(R u121 Z2551 121),(R Z6961 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z4839 u76 76),Z1056,Z1056⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R Z2769 u125 125),Z7189,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4066 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4998,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7370 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z621 u45 45),Z4332,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1565,(R Z5178 u84 84),Z1565,Z1565⟩,⟨Z2276,(R Z6856 u99 99),Z2276,Z2276⟩,⟨Z3415,(R Z7562 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R Z7777 u99 99),(R u1 Z37 1)⟩,⟨Z887,Z4715,Z887,Z887⟩,⟨Z1827,Z5504,Z1827,Z1827⟩,⟨Z2613,Z7012,Z2613,Z2613⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨Z1098,(R Z4870 u76 76),Z1098,Z1098⟩,⟨Z1971,Z5759,Z1971,Z1971⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7244,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z436,(R Z4124 u84 84),Z436,Z436⟩,⟨(R (R u90 Z1338 90) u122 122),Z5045,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2183 u122 122),Z6785,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7425,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z674,(R Z4380 u93 93),Z674,Z674⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5226 u93 93),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6878,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3447,(R (R Z7595 u28 28) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R (R Z7828 u99 99) u116 116),(R u65 Z69 65)⟩,⟨Z928,(R (R Z4756 u76 76) u84 84),Z928,Z928⟩,⟨Z1862,(R Z5547 u93 93),Z1862,Z1862⟩,⟨(R Z2665 u99 99),Z7069,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3976 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),(R Z4916 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6409 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,(R Z7274 u99 99),Z2863,Z2863⟩⟩,⟨⟨Z500,(R Z4168 u84 84),Z500,Z500⟩,⟨Z1376,(R Z5093 u84 84),Z1376,Z1376⟩,⟨Z2222,(R Z6808 u28 28),Z2222,Z2222⟩,⟨Z3318,(R Z7484 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z704 u94 94),Z4470,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨(R u126 Z2394 126),Z6895,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z7632 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3783,Z160,Z160⟩,⟨Z974,(R (R Z4799 u76 76) u93 93),Z974,Z974⟩,⟨(R u109 Z1914 109),Z5663,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2723,Z7147,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z338 7),(R Z4014 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z4956,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),Z6735,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7308,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z547,Z4212,Z547,Z547⟩,⟨(R u96 Z1427 96),(R Z5134 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2248 48),Z6831,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),Z4548,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z5419 u93 93),Z1750,Z1750⟩,⟨(R (R u48 Z2479 48) u64 64),Z6919,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3550,(R (R Z7695 u28 28) u116 116),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R Z7713 u99 99),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4570,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R Z5429 u93 93),Z1755,Z1755⟩,⟨(R u57 Z2515 57),Z6928,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z165,Z3801,Z165,Z165⟩,⟨Z983,(R Z4809 u76 76),Z983,Z983⟩,⟨Z1931,Z5674,Z1931,Z1931⟩,⟨(R Z2743 u61 61),(R (R Z7156 u99 99) u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4036 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z4968 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z6741 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),Z7320,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,Z4240,Z555,Z555⟩,⟨Z1464,(R Z5143 u84 84),Z1464,Z1464⟩,⟨(R u48 Z2255 48),(R Z6840 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3376,(R Z7527 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z7753 u28 28) u99 99),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5468,Z1790,Z1790⟩,⟨Z2582,(R Z6980 u116 116),Z2582,Z2582⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),(R Z4847 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1955,Z5721,Z1955,Z1955⟩,⟨(R u62 Z2780 62),(R Z7200 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5008,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,Z6760,Z2161,Z2161⟩,⟨(R u121 Z3046 121),Z7398,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4348,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1574 u32 32),(R Z5188 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2292 u76 76),Z6862,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3425,(R Z7576 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R (R Z7801 u99 99) u116 116),(R u1 Z42 1)⟩,⟨(R u90 Z908 90),(R Z4739 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1832,(R Z5528 u93 93),Z1832,Z1832⟩,⟨Z2632,Z7042,Z2632,Z2632⟩⟩,⟨⟨Z298,Z3882,Z298,Z298⟩,⟨Z1106,(R Z4892 u76 76),Z1106,Z1106⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨(R u63 Z2836 63),(R Z7254 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z462,(R (R Z4136 u84 84) u93 93),Z462,Z462⟩,⟨Z1358,(R Z5061 u84 84),Z1358,Z1358⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7451 u28 28) u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z679,(R Z4399 u93 93),Z679,Z679⟩,⟨(R u1 Z1668 1),Z5247,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6884,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3458,(R Z7610 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R Z7846 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R Z4763 u76 76) u84 84),Z943,Z943⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5572 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2675,Z7078,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z327 71),(R Z3982 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z4925,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2920 120),(R Z7285 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z518,(R Z4182 u84 84),Z518,Z518⟩,⟨Z1385,(R (R Z5103 u84 84) u93 93),Z1385,Z1385⟩,⟨(R Z2237 u99 99),Z6814,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z4495,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z5273,Z1734,Z1734⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6900,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3524,(R Z7641 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7728 u116 116),(R u1 Z14 1)⟩,⟨(R u48 Z765 48),Z4582,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1760,Z5448,Z1760,Z1760⟩,⟨(R u121 Z2538 121),Z6937,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3808,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z994 u28 28),(R (R Z4816 u76 76) u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2755,(R Z7168 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z363 71),(R Z4044 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R Z4974 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7334,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z564,(R Z4316 u93 93),Z564,Z564⟩,⟨(R Z1472 u61 61),(R Z5151 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u48 Z2259 48),(R Z6844 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,Z7542,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7761 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4685,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z5476,Z1820,Z1820⟩,⟨Z2596,(R Z6992 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z268,Z3864,Z268,Z268⟩,⟨Z1079,(R Z4854 u76 76),Z1079,Z1079⟩,⟨Z1960,Z5741,Z1960,Z1960⟩,⟨(R u62 Z2792 62),(R Z7217 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4103,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5017,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,(R Z6772 u99 99),Z2167,Z2167⟩,⟨(R u121 Z3059 121),(R Z7409 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z653,Z4356,Z653,Z653⟩,⟨(R u96 Z1637 96),Z5212,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2325 109),(R Z6866 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R Z7588 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z7813 u116 116),(R u65 Z62 65)⟩,⟨Z917,(R Z4745 u76 76),Z917,Z917⟩,⟨Z1836,(R Z5536 u93 93),Z1836,Z1836⟩,⟨Z2652,(R Z7051 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),(R Z3895 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z4906 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2843 63),Z7264,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4147 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1365 u28 28),(R Z5067 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,Z6801,Z2200,Z2200⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7463,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z691,(R Z4404 u93 93),Z691,Z691⟩,⟨(R u65 Z1692 65),Z5253,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),Z6888,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3472,(R (R Z7616 u99 99) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z4772 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5579 u93 93),Z1894,Z1894⟩,⟨Z2682,Z7103,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3994 u76 76) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z4931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2035 48),Z6725,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7295,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z535,Z4196,Z535,Z535⟩,⟨Z1389,(R (R Z5110 u84 84) u93 93),Z1389,Z1389⟩,⟨(R Z2241 u99 99),Z6818,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,(R Z7499 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),Z4516,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5283,Z1739,Z1739⟩,⟨(R u48 Z2459 48),(R Z6907 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3531,Z7652,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R Z7738 u28 28),(R u1 Z18 1)⟩,⟨(R u96 Z787 96),Z4602,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1764,Z5454,Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z6947,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨Z1046,(R (R Z4822 u76 76) u93 93),Z1046,Z1046⟩,⟨Z1946,Z5703,Z1946,Z1946⟩,⟨Z2764,Z7176,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1212 120),Z4992,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),Z6751,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R (R Z7355 u28 28) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4327,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 Z1520 62),(R Z5159 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2266,(R Z6849 u99 99),Z2266,Z2266⟩,⟨Z3390,Z7553,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R (R Z7768 u28 28) u116 116),(R u65 Z34 65)⟩,⟨Z859,Z4702,Z859,Z859⟩,⟨Z1824,Z5495,Z1824,Z1824⟩,⟨(R (R Z2610 u116 116) u122 122),Z7001,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨Z1090,(R Z4863 u76 76),Z1090,Z1090⟩,⟨Z1966,Z5755,Z1966,Z1966⟩,⟨(R u126 Z2807 126),(R Z7225 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4116,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1328 90),Z5027,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2175,Z6781,Z2175,Z2175⟩,⟨(R Z3092 u64 64),(R Z7416 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z663,(R Z4377 u93 93),Z663,Z663⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5223 u93 93),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u109 Z2336 109),Z6874,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3443,(R Z7592 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R Z7824 u99 99),(R u65 Z66 65)⟩,⟨Z922,(R (R Z4751 u76 76) u84 84),Z922,Z922⟩,⟨Z1855,(R Z5542 u93 93),Z1855,Z1855⟩,⟨(R (R Z2662 u99 99) u116 116),Z7059,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3955,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z4911 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6029,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2855 120),Z7268,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4154 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1372,(R (R Z5088 u84 84) u93 93),Z1372,Z1372⟩,⟨Z2212,Z6805,Z2212,Z2212⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7470 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4414 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),Z5259,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6892,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3501,Z7627,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,⟨Z969,(R Z4778 u76 76),Z969,Z969⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2690,Z7141,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z335 7),(R Z4008 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z4952 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u56 56),Z6731,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2940 57),Z7303,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4209,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1393,(R Z5129 u84 84),Z1393,Z1393⟩,⟨Z2245,Z6825,Z2245,Z2245⟩,⟨Z3352,Z7508,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),Z4539,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5303,Z1744,Z1744⟩,⟨(R (R u48 Z2475 48) u64 64),Z6913,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3546,(R Z7688 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7749 u28 28) u99 99),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4613,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5460,Z1782,Z1782⟩,⟨Z2556,(R Z6972 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4840 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1951,Z5713,Z1951,Z1951⟩,⟨(R Z2770 u125 125),(R Z7192 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z386,(R Z4067 u93 93),Z386,Z386⟩,⟨(R u120 Z1224 120),Z5000,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2145,Z6755,Z2145,Z2145⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7373,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z624 u45 45),Z4334,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R u63 Z1566 63),(R Z5179 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2282,Z6857,Z2282,Z2282⟩,⟨Z3417,(R Z7564 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R (R Z7780 u99 99) u116 116),(R u1 Z38 1)⟩,⟨(R u90 Z895 90),Z4716,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1828,(R Z5521 u93 93),Z1828,Z1828⟩,⟨Z2619,(R Z7018 u99 99),Z2619,Z2619⟩⟩,⟨⟨Z294,Z3878,Z294,Z294⟩,⟨Z1101,(R Z4871 u76 76),Z1101,Z1101⟩,⟨Z1972,Z5774,Z1972,Z1972⟩,⟨(R u126 Z2815 126),(R Z7249 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,(R Z4130 u84 84),Z440,Z440⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5049,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),(R Z6786 u99 99),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3107,(R Z7437 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z675,(R Z4382 u93 93),Z675,Z675⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5229 u93 93),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6879 u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3449,(R Z7596 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R (R Z7830 u99 99) u116 116),(R u65 Z70 65)⟩,⟨Z938,(R (R Z4757 u76 76) u84 84),Z938,Z938⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5549 u93 93),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2668,Z7070,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3977 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),(R Z4917 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6453 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2877 u127 127),(R Z7275 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z503,(R Z4170 u84 84),Z503,Z503⟩,⟨Z1378,(R Z5096 u84 84),Z1378,Z1378⟩,⟨Z2225,Z6809,Z2225,Z2225⟩,⟨Z3319,(R Z7488 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4474,Z705,Z705⟩,⟨Z1724,Z5266,Z1724,Z1724⟩,⟨Z2401,Z6896,Z2401,Z2401⟩,⟨Z3512,(R Z7633 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,⟨Z976,(R Z4801 u76 76),Z976,Z976⟩,⟨Z1920,Z5666,Z1920,Z1920⟩,⟨Z2729,Z7148,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z339 7),(R Z4026 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z4960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),Z6737,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2955 121),Z7309,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4216,Z548,Z548⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5136 u84 84),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u48 Z2249 48),(R Z6832 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4554,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R Z5422 u93 93),Z1751,Z1751⟩,⟨(R (R u48 Z2480 48) u64 64),Z6920,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3551,Z7697,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R Z7714 u99 99),(R u1 Z7 1)⟩,⟨Z754,Z4571,Z754,Z754⟩,⟨Z1756,Z5443,Z1756,Z1756⟩,⟨(R u57 Z2516 57),Z6933,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z166,Z3803,Z166,Z166⟩,⟨Z986,(R Z4811 u76 76),Z986,Z986⟩,⟨Z1936,Z5676,Z1936,Z1936⟩,⟨(R Z2744 u61 61),Z7158,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4041 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z4969 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z6742,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),(R Z7322 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨(R Z1469 u61 61),(R Z5144 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2256,(R (R Z6841 u28 28) u99 99),Z2256,Z2256⟩,⟨Z3378,(R (R Z7529 u28 28) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R (R Z7757 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4675,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5469,Z1791,Z1791⟩,⟨Z2584,Z6983,Z2584,Z2584⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1076,(R Z4849 u76 76),Z1076,Z1076⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨(R u62 Z2781 62),Z7203,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4099,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5010,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,Z6761,Z2162,Z2162⟩,⟨(R u121 Z3047 121),Z7399,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4350,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1584 96),(R Z5208 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6863 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3427,(R Z7578 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,Z7804,(R u1 Z43 1)⟩,⟨Z909,(R Z4740 u76 76),Z909,Z909⟩,⟨Z1833,(R Z5530 u93 93),Z1833,Z1833⟩,⟨Z2633,(R Z7043 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z4896 u76 76),Z1108,Z1108⟩,⟨Z1977,Z5805,Z1977,Z1977⟩,⟨Z2838,(R (R Z7255 u28 28) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z464 u26 26),(R Z4142 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1361,(R Z5062 u84 84),Z1361,Z1361⟩,⟨Z2194,(R Z6796 u28 28),Z2194,Z2194⟩,⟨(R u62 Z3191 62),(R Z7452 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,(R Z4400 u93 93),Z680,Z680⟩,⟨(R u1 Z1672 1),Z5248,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6885,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3469,(R Z7613 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R Z7849 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,(R (R Z4764 u76 76) u84 84),Z956,Z956⟩,⟨(R Z1870 u116 116),(R Z5573 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2676,Z7079,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z328 71),(R Z3984 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z4926,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z6721 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7288 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z519,(R Z4184 u84 84),Z519,Z519⟩,⟨Z1386,(R (R Z5104 u84 84) u93 93),Z1386,Z1386⟩,⟨Z2238,Z6815,Z2238,Z2238⟩,⟨Z3327,Z7496,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z4498,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨(R u109 Z2438 109),Z6901,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3525,(R Z7643 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R (R Z7734 u28 28) u99 99),(R u1 Z15 1)⟩,⟨(R u48 Z771 48),Z4583,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1761,Z5449,Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z6939 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3809,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1023,(R (R Z4817 u76 76) u93 93),Z1023,Z1023⟩,⟨Z1942,Z5696,Z1942,Z1942⟩,⟨Z2757,Z7173,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),(R Z4050 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z4975 u93 93),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2119 121),(R Z6746 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7337,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4322,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1473 u61 61),(R Z5152 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u48 Z2260 48),(R Z6845 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R Z7546 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7763 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4687,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z5477,Z1821,Z1821⟩,⟨Z2605,(R (R Z6994 u28 28) u99 99),Z2605,Z2605⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨Z1082,(R Z4857 u76 76),Z1082,Z1082⟩,⟨Z1961,Z5743,Z1961,Z1961⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7218,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4108,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1316 90),Z5019,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2169,(R Z6777 u116 116),Z2169,Z2169⟩,⟨(R u121 Z3060 121),Z7412,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z654,Z4361,Z654,Z654⟩,⟨(R u96 Z1638 96),Z5216,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2326 109),(R (R Z6867 u99 99) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3437,(R Z7589 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R Z7817 u116 116),(R u65 Z63 65)⟩,⟨Z918,(R Z4746 u76 76),Z918,Z918⟩,⟨Z1837,(R Z5537 u93 93),Z1837,Z1837⟩,⟨Z2657,Z7055,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,(R (R Z4907 u84 84) u93 93),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),(R Z7265 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4148 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1368,(R Z5068 u84 84),Z1368,Z1368⟩,⟨Z2202,Z6802,Z2202,Z2202⟩,⟨(R u126 Z3207 126),Z7464,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,(R Z4406 u93 93),Z693,Z693⟩,⟨(R u65 Z1694 65),Z5254,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),Z6889,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3491,Z7623,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z4773 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u45 45),(R Z5582 u93 93),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2686,(R (R Z7130 u28 28) u99 99),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3996 u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z4932,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2041 48),Z6726,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7297 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z538,(R Z4199 u93 93),Z538,Z538⟩,⟨Z1390,(R (R Z5113 u84 84) u93 93),Z1390,Z1390⟩,⟨Z2242,(R Z6819 u28 28),Z2242,Z2242⟩,⟨Z3339,Z7500,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4532,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5298,Z1740,Z1740⟩,⟨(R u48 Z2461 48),Z6909,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3533,Z7663,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R (R Z7739 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u96 Z798 96),Z4603,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1770,Z5455,Z1770,Z1770⟩,⟨(R u121 Z2548 121),Z6955,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z4824 u76 76) u93 93),Z1049,Z1049⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R Z2766 u125 125),Z7179,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4062,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4996,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6752,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3021 57),(R Z7356 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨Z1553,(R Z5160 u84 84),Z1553,Z1553⟩,⟨Z2270,Z6852,Z2270,Z2270⟩,⟨Z3412,Z7557,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7769 u99 99),Z35⟩,⟨Z864,Z4703,Z864,Z864⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨(R Z2611 u122 122),(R Z7007 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1092,(R Z4864 u76 76),Z1092,Z1092⟩,⟨Z1968,Z5756,Z1968,Z1968⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7228 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4122 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5042,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2177,Z6782,Z2177,Z2177⟩,⟨(R (R Z3093 u28 28) u64 64),Z7419,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z664,(R Z4378 u93 93),Z664,Z664⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5224 u93 93),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u109 Z2339 109),Z6875,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3445,(R Z7593 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R (R Z7825 u99 99) u116 116),(R u65 Z67 65)⟩,⟨Z924,(R (R Z4753 u76 76) u84 84),Z924,Z924⟩,⟨Z1857,(R Z5545 u93 93),Z1857,Z1857⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7061 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R Z4912 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z6061 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2857 120),(R Z7270 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z493,(R Z4166 u84 84),Z493,Z493⟩,⟨Z1373,(R Z5090 u84 84),Z1373,Z1373⟩,⟨Z2219,Z6806,Z2219,Z2219⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7472 u99 99) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4415 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1706 u99 99),Z5262,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2391 126),Z6893,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z7628 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,⟨Z971,(R Z4780 u76 76),Z971,Z971⟩,⟨(R u109 Z1908 109),Z5659,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2692 u56 56),(R Z7145 u99 99),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4010 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z4954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2062 120),Z6732,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2945 57),(R Z7305 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4210,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5132 u84 84),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2246,(R Z6827 u116 116),Z2246,Z2246⟩,⟨Z3353,(R Z7510 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),Z4540,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5305,Z1746,Z1746⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6915 u116 116),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3547,(R (R Z7690 u28 28) u99 99),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z7750 u28 28) u99 99),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨Z2560,Z6973,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z4843 u76 76),Z1072,Z1072⟩,⟨Z1952,Z5715,Z1952,Z1952⟩,⟨(R Z2771 u125 125),Z7193,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z387,(R Z4068 u93 93),Z387,Z387⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5002,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2151,Z6756,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7378 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z625 u45 45),Z4336,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u63 Z1569 63),(R Z5181 u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2289 u112 112),Z6858,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3420,(R Z7566 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R Z7792 u116 116),(R u1 Z39 1)⟩,⟨Z897,(R (R Z4733 u76 76) u84 84),Z897,Z897⟩,⟨Z1829,(R Z5522 u93 93),Z1829,Z1829⟩,⟨Z2620,Z7023,Z2620,Z2620⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨Z1102,(R Z4872 u76 76),Z1102,Z1102⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨(R u126 Z2816 126),(R (R Z7250 u28 28) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z444,(R Z4131 u84 84),Z444,Z444⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5052,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z6789,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7446 u28 28) u99 99),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z676,(R Z4384 u93 93),Z676,Z676⟩,⟨Z1659,(R Z5230 u93 93),Z1659,Z1659⟩,⟨(R (R u109 Z2346 109) u125 125),Z6880,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3452,(R Z7605 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R Z7831 u99 99),(R u65 Z71 65)⟩,⟨Z940,(R (R Z4758 u76 76) u84 84),Z940,Z940⟩,⟨(R Z1866 u99 99),(R Z5553 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2669,(R Z7072 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3978 u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z4919 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2907 120),(R (R Z7276 u99 99) u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z514,(R Z4171 u84 84),Z514,Z514⟩,⟨Z1379,(R Z5097 u84 84),Z1379,Z1379⟩,⟨Z2228,Z6810,Z2228,Z2228⟩,⟨Z3321,Z7489,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4478,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z5268,Z1726,Z1726⟩,⟨(R u48 Z2406 48),Z6897,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3517,Z7634,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3789,Z162,Z162⟩,⟨Z977,(R Z4802 u76 76),Z977,Z977⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2735,(R Z7150 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R Z4030 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z4961,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),(R Z6738 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2956 121),Z7311,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,Z4232,Z550,Z550⟩,⟨Z1449,(R Z5138 u84 84),Z1449,Z1449⟩,⟨Z2252,Z6835,Z2252,Z2252⟩,⟨Z3372,(R Z7520 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4556,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z5425 u93 93),Z1752,Z1752⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,⟨Z3572,Z7707,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41067 ok41067)
